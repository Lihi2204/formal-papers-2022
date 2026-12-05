module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.SystemEquivalences

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.ODE.Gronwall

/-!
# Characteristic-Cone Time-Periodicity and Uniqueness Engines

Characteristic-cone uniqueness (`perturbation_eq_on_characteristic_cone`), Section 3
time-periodicity (`section3_timePeriodic_of_small_C1`), domain-of-dependence vanishing
(`eq_zero_on_nonpos_time_of_zero_boundary`), overlap agreement (`eq_on_overlap_of_same_boundary`),
two-sided periodic uniqueness (`periodic_perturbation_unique_on_Icc`), perturbation IBVP uniqueness
(`ibvp_perturbation_unique_on_rect`), and unconditional global Euler IBVP uniqueness
(`global_eulerIBVP_unique_of_supersonic_solution`) for `arXiv:2207.09116v1`.

## Source correspondence
Section 3, `(3.1)`–`(3.13)` (`\label{b3}`–`\label{inl1}`), and the uniqueness
arguments for Theorems 4.1, 4.2, and 1.1 in
`Manuscript1.tex` (`arXiv:2207.09116v1`).

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

/-! ### 1. Rectangle Calculus, Grönwall, and Linear Symmetric-Hyperbolic Energy Engine -/

section EnergyEngine

private def IsLinHypDiff (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
    (μ₁ μ₂ : ℝ × ℝ → ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ p ∈ Ω,
    |partialX Ω W p 0 + μ₁ p * partialT Ω W p 0| ≤ C₀ * (|W p 0| + |W p 1|) ∧
    |partialX Ω W p 1 + μ₂ p * partialT Ω W p 1| ≤ C₀ * (|W p 0| + |W p 1|)

private abbrev invLam1 (a γ ρBar uBar : ℝ) (α : ℝ → ℝ)
    (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℝ :=
  1 / lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
    (bgRiemannS a γ ρBar uBar α p.1 + m p 1)

private abbrev invLam2 (a γ ρBar uBar : ℝ) (α : ℝ → ℝ)
    (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℝ :=
  1 / lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
    (bgRiemannS a γ ρBar uBar α p.1 + m p 1)

private lemma norm_sq_euclidean2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma exists_bound_on_rect {A B C D : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc A B ×ˢ Icc C D)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc A B ×ˢ Icc C D, |f p| ≤ M := by
  by_cases hne : (Icc A B ×ˢ Icc C D).Nonempty
  · obtain ⟨p₀, -, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hf.abs
    exact ⟨|f p₀|, abs_nonneg _, fun p hp ↦ hp₀ hp⟩
  · exact ⟨0, le_rfl, fun p hp ↦ absurd ⟨p, hp⟩ hne⟩

private lemma partial_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hsub : Ω₁ ⊆ Ω₂)
    (hΩ₁ : UniqueDiffOn ℝ Ω₁) (hp : p ∈ Ω₁) (hf : DifferentiableWithinAt ℝ f Ω₂ p) :
    partialT Ω₁ f p = partialT Ω₂ f p ∧ partialX Ω₁ f p = partialX Ω₂ f p :=
  ⟨partialT_eq_of_hasFDerivWithinAt hΩ₁ hp (hf.hasFDerivWithinAt.mono hsub),
    partialX_eq_of_hasFDerivWithinAt hΩ₁ hp (hf.hasFDerivWithinAt.mono hsub)⟩

private lemma continuousOn_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → E} (hΩ : UniqueDiffOn ℝ Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (partialT Ω f) Ω ∧ ContinuousOn (partialX Ω f) Ω :=
  ⟨(ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin hΩ le_rfl),
    (ContinuousLinearMap.apply ℝ E (0, 1)).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin hΩ le_rfl)⟩

private lemma hasDerivWithinAt_slice_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D t x : ℝ} {f : ℝ × ℝ → E} (ht : t ∈ Icc A B) (hx : x ∈ Icc C D)
    (hf : DifferentiableWithinAt ℝ f (Icc A B ×ˢ Icc C D) (t, x)) :
    HasDerivWithinAt (fun τ ↦ f (τ, x)) (partialT (Icc A B ×ˢ Icc C D) f (t, x)) (Icc A B) t ∧
    HasDerivWithinAt (fun ξ ↦ f (t, ξ)) (partialX (Icc A B ×ˢ Icc C D) f (t, x)) (Icc C D) x :=
  ⟨hf.hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivAt_const t x).hasDerivWithinAt)
      (show MapsTo (fun τ : ℝ ↦ (τ, x)) (Icc A B) (Icc A B ×ˢ Icc C D) from fun _ hτ ↦ ⟨hτ, hx⟩),
    hf.hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivAt_const x t).hasDerivWithinAt.prodMk (hasDerivAt_id x).hasDerivWithinAt)
      (show MapsTo (fun ξ : ℝ ↦ (t, ξ)) (Icc C D) (Icc A B ×ˢ Icc C D) from fun _ hξ ↦ ⟨ht, hξ⟩)⟩

private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    |(projIcc a b hab u : ℝ) - (projIcc a b hab v : ℝ)| ≤ |u - v| := by
  simp only [coe_projIcc]
  exact (show |max a (min b u) - max a (min b v)| ≤ |min b u - min b v| by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min b u - min b v))] using
      abs_max_sub_max_le_max a (min b u) a (min b v)).trans
    (by simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (u - v))] using
      abs_min_sub_min_le_max b u b v)

private lemma abs_lambda_diff_le (γ r₁ s₁ r₂ s₂ : ℝ) :
    |lambda1OfRiemann γ r₂ s₂ - lambda1OfRiemann γ r₁ s₁| ≤
      (|(γ + 1) / 2| + |(γ - 3) / 2| + |(3 - γ) / 2|) * (|r₁ - r₂| + |s₁ - s₂|) ∧
    |lambda2OfRiemann γ r₂ s₂ - lambda2OfRiemann γ r₁ s₁| ≤
      (|(γ + 1) / 2| + |(γ - 3) / 2| + |(3 - γ) / 2|) * (|r₁ - r₂| + |s₁ - s₂|) := by
  refine ⟨?_, ?_⟩
  · rw [show lambda1OfRiemann γ r₂ s₂ - lambda1OfRiemann γ r₁ s₁ =
      -((γ + 1) / 2) * (r₁ - r₂) + ((γ - 3) / 2) * (s₁ - s₂) by simp [lambda1OfRiemann_def]; ring]
    have h : |-((γ + 1) / 2) * (r₁ - r₂) + ((γ - 3) / 2) * (s₁ - s₂)| ≤
        |(γ + 1) / 2| * |r₁ - r₂| + |(γ - 3) / 2| * |s₁ - s₂| := by
      simpa only [abs_mul, abs_neg] using
        abs_add_le (-((γ + 1) / 2) * (r₁ - r₂)) (((γ - 3) / 2) * (s₁ - s₂))
    nlinarith [abs_nonneg (r₁ - r₂), abs_nonneg (s₁ - s₂), abs_nonneg ((γ + 1) / 2),
      abs_nonneg ((γ - 3) / 2), abs_nonneg ((3 - γ) / 2)]
  · rw [show lambda2OfRiemann γ r₂ s₂ - lambda2OfRiemann γ r₁ s₁ =
      -((3 - γ) / 2) * (r₁ - r₂) - ((γ + 1) / 2) * (s₁ - s₂) by simp [lambda2OfRiemann_def]; ring]
    have h : |-((3 - γ) / 2) * (r₁ - r₂) - ((γ + 1) / 2) * (s₁ - s₂)| ≤
        |(3 - γ) / 2| * |r₁ - r₂| + |(γ + 1) / 2| * |s₁ - s₂| := by
      simpa only [abs_mul, abs_neg] using
        abs_sub (-((3 - γ) / 2) * (r₁ - r₂)) (((γ + 1) / 2) * (s₁ - s₂))
    nlinarith [abs_nonneg (r₁ - r₂), abs_nonneg (s₁ - s₂), abs_nonneg ((γ + 1) / 2),
      abs_nonneg ((γ - 3) / 2), abs_nonneg ((3 - γ) / 2)]

private lemma eq_zero_of_hasDerivWithinAt_le_mul {E E' : ℝ → ℝ} {a b K : ℝ}
    (hE_nn : ∀ x ∈ Icc a b, 0 ≤ E x) (hE_a : E a = 0)
    (hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt E (E' x) (Icc a b) x)
    (hle : ∀ x ∈ Icc a b, E' x ≤ K * E x) : ∀ x ∈ Icc a b, E x = 0 := by
  let g : ℝ → ℝ := fun x ↦ E x * Real.exp (-K * x)
  have hg : ∀ x ∈ Icc a b, HasDerivWithinAt g ((E' x - K * E x) * Real.exp (-K * x)) (Icc a b) x :=
    fun x hx ↦ by
      have hexp : HasDerivAt (fun y ↦ Real.exp (-K * y)) (-K * Real.exp (-K * x)) x :=
        (((hasDerivAt_id x).const_mul (-K)).exp).congr_deriv (by simp; ring)
      exact ((hderiv x hx).mul hexp.hasDerivWithinAt).congr_deriv (by ring)
  have hanti : AntitoneOn g (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx ↦ (hg x hx).continuousWithinAt) (fun x hx ↦ (hg x (interior_subset hx)).mono
      interior_subset) (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hle x (interior_subset hx))) (Real.exp_pos _).le)
  intro x hx
  have hga : E x * Real.exp (-K * x) ≤ 0 := by
    simpa [g, hE_a] using hanti ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  exact le_antisymm (nonpos_of_mul_nonpos_left hga (Real.exp_pos _)) (hE_nn x hx)

private lemma eq_zero_on_Icc_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := fun t ht ↦ by
  by_contra hne
  linarith [intervalIntegral.integral_pos hab hf (fun s hs ↦ hnn s (Ioc_subset_Icc_self hs))
    ⟨t, ht, lt_of_le_of_ne (hnn t ht) (Ne.symm hne)⟩]

/-- Master moving-boundary energy-derivative bound for `W_x + diag(μ₁, μ₂) W_t = G`. -/
private theorem linearHyperbolic_energy_hasDerivWithinAt {A B C D : ℝ}
    (hAB : A < B) (hCD : C < D) {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W (Icc A B ×ˢ Icc C D)) (hμ₁ : ContDiffOn ℝ 1 μ₁ (Icc A B ×ˢ Icc C D))
    (hμ₂ : ContDiffOn ℝ 1 μ₂ (Icc A B ×ˢ Icc C D)) (hG : IsLinHypDiff (Icc A B ×ˢ Icc C D) W μ₁ μ₂)
    {r s r' s' : ℝ → ℝ} (hr_mem : ∀ x ∈ Icc C D, r x ∈ Icc A B)
    (hs_mem : ∀ x ∈ Icc C D, s x ∈ Icc A B)
    (hr_deriv : ∀ x ∈ Icc C D, HasDerivWithinAt r (r' x) (Icc C D) x)
    (hs_deriv : ∀ x ∈ Icc C D, HasDerivWithinAt s (s' x) (Icc C D) x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ E' : ℝ → ℝ,
      (∀ x ∈ Icc C D, HasDerivWithinAt
        (fun ξ ↦ (1 / 2 : ℝ) * ∫ t in r ξ..s ξ, ‖W (t, ξ)‖ ^ 2) (E' x) (Icc C D) x) ∧
      (∀ x ∈ Icc C D, r x ≤ s x →
        |E' x - ((1 / 2 : ℝ) * ((s' x - μ₁ (s x, x)) * W (s x, x) 0 ^ 2 +
            (s' x - μ₂ (s x, x)) * W (s x, x) 1 ^ 2) -
          (1 / 2 : ℝ) * ((r' x - μ₁ (r x, x)) * W (r x, x) 0 ^ 2 +
            (r' x - μ₂ (r x, x)) * W (r x, x) 1 ^ 2))| ≤
          K * ((1 / 2 : ℝ) * ∫ t in r x..s x, ‖W (t, x)‖ ^ 2)) := by
  let Ω := Icc A B ×ˢ Icc C D
  have hΩ : UniqueDiffOn ℝ Ω := UniqueDiffOn.prod (uniqueDiffOn_Icc hAB) (uniqueDiffOn_Icc hCD)
  let w0 : ℝ × ℝ → ℝ := fun p ↦ W p 0; let w1 : ℝ × ℝ → ℝ := fun p ↦ W p 1
  have hw0 := contDiffOn_coord_of_euclidean2 hW 0; have hw1 := contDiffOn_coord_of_euclidean2 hW 1
  have ⟨hdt0, hdx0⟩ := continuousOn_partials hΩ hw0
  have ⟨hdt1, hdx1⟩ := continuousOn_partials hΩ hw1
  have hdμ1 := (continuousOn_partials hΩ hμ₁).1; have hdμ2 := (continuousOn_partials hΩ hμ₂).1
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hG
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_on_rect (ContinuousOn.sup hdμ1.abs hdμ2.abs)
  let K := M + 4 * C₀
  let F : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * (w0 (t, x) ^ 2 + w1 (t, x) ^ 2)
  let Fx : ℝ → ℝ → ℝ := fun t x ↦
    w0 (t, x) * partialX Ω w0 (t, x) + w1 (t, x) * partialX Ω w1 (t, x)
  let R : ℝ × ℝ → ℝ := fun p ↦ w0 p * (partialX Ω w0 p + μ₁ p * partialT Ω w0 p) +
    w1 p * (partialX Ω w1 p + μ₂ p * partialT Ω w1 p) +
    (1 / 2 : ℝ) * (partialT Ω μ₁ p * w0 p ^ 2 + partialT Ω μ₂ p * w1 p ^ 2)
  let E' : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ((s' x - μ₁ (s x, x)) * w0 (s x, x) ^ 2 +
      (s' x - μ₂ (s x, x)) * w1 (s x, x) ^ 2) - (1 / 2 : ℝ) * ((r' x - μ₁ (r x, x)) *
      w0 (r x, x) ^ 2 + (r' x - μ₂ (r x, x)) * w1 (r x, x) ^ 2) + ∫ t in r x..s x, R (t, x)
  have hF_c : ContinuousOn (Function.uncurry F) Ω :=
    continuousOn_const.mul ((hw0.continuousOn.pow 2).add (hw1.continuousOn.pow 2))
  have hFx_c : ContinuousOn (Function.uncurry Fx) Ω :=
    (hw0.continuousOn.mul hdx0).add (hw1.continuousOn.mul hdx1)
  have hR_c : ContinuousOn R Ω := ((hw0.continuousOn.mul (hdx0.add (hμ₁.continuousOn.mul hdt0))).add
      (hw1.continuousOn.mul (hdx1.add (hμ₂.continuousOn.mul hdt1)))).add
    (continuousOn_const.mul ((hdμ1.mul (hw0.continuousOn.pow 2)).add
      (hdμ2.mul (hw1.continuousOn.pow 2))))
  have hF_d : ∀ t ∈ Icc A B, ∀ x ∈ Icc C D, HasDerivWithinAt (fun ξ ↦ F t ξ) (Fx t x) (Icc C D) x :=
    fun t ht x hx ↦ by
      have d0 :=
        (hasDerivWithinAt_slice_rect ht hx (hw0.differentiableOn one_ne_zero _ ⟨ht, hx⟩)).2.pow 2
      have d1 :=
        (hasDerivWithinAt_slice_rect ht hx (hw1.differentiableOn one_ne_zero _ ⟨ht, hx⟩)).2.pow 2
      exact ((d0.add d1).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [Fx]; ring)
  refine ⟨K, by positivity, E', fun x hx ↦ ?_, fun x hx hrs ↦ ?_⟩
  · have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF_c hFx_c hF_d hx
      (eventually_mem_nhdsWithin.mono hr_mem) (eventually_mem_nhdsWithin.mono hs_mem)
      (hr_deriv x hx) (hs_deriv x hx)
    have hcongr : (fun ξ ↦ (1 / 2 : ℝ) * ∫ t in r ξ..s ξ, ‖W (t, ξ)‖ ^ 2) =
        fun ξ ↦ ∫ t in r ξ..s ξ, F t ξ := by
      ext ξ; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [F, w0, w1]; rw [norm_sq_euclidean2]
    rw [hcongr]; refine hleib.congr_deriv ?_
    let Φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (μ₁ (t, x) * w0 (t, x) ^ 2 + μ₂ (t, x) * w1 (t, x) ^ 2)
    let Φ' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (partialT Ω μ₁ (t, x) * w0 (t, x) ^ 2 +
      partialT Ω μ₂ (t, x) * w1 (t, x) ^ 2) + μ₁ (t, x) * w0 (t, x) * partialT Ω w0 (t, x) +
      μ₂ (t, x) * w1 (t, x) * partialT Ω w1 (t, x)
    have hsub_u : MapsTo (fun t ↦ (t, x)) (uIcc (r x) (s x)) Ω :=
      fun t ht ↦ ⟨uIcc_subset_Icc (hr_mem x hx) (hs_mem x hx) ht, hx⟩
    have hΦ_d : ∀ t ∈ uIcc (r x) (s x), HasDerivWithinAt Φ (Φ' t) (Icc A B) t := fun t ht ↦ by
      have hp := hsub_u ht
      have h1 := (hasDerivWithinAt_slice_rect hp.1 hx (hμ₁.differentiableOn one_ne_zero _ hp)).1.mul
        ((hasDerivWithinAt_slice_rect hp.1 hx (hw0.differentiableOn one_ne_zero _ hp)).1.pow 2)
      have h2 := (hasDerivWithinAt_slice_rect hp.1 hx (hμ₂.differentiableOn one_ne_zero _ hp)).1.mul
        ((hasDerivWithinAt_slice_rect hp.1 hx (hw1.differentiableOn one_ne_zero _ hp)).1.pow 2)
      exact ((h1.add h2).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [Φ']; ring)
    have hΦ'_c : ContinuousOn Φ' (uIcc (r x) (s x)) :=
      (((continuousOn_const.mul ((hdμ1.mul (hw0.continuousOn.pow 2)).add
        (hdμ2.mul (hw1.continuousOn.pow 2)))).add ((hμ₁.continuousOn.mul hw0.continuousOn).mul
        hdt0)).add ((hμ₂.continuousOn.mul hw1.continuousOn).mul hdt1)).comp
        (continuousOn_id.prodMk continuousOn_const) hsub_u
    have hftc : (∫ t in r x..s x, Φ' t) = Φ (s x) - Φ (r x) :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (fun t ht ↦ (hΦ_d t ht).continuousWithinAt.mono
          (uIcc_subset_Icc (hr_mem x hx) (hs_mem x hx)))
        (fun t ht ↦ (hΦ_d t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem
          ⟨(uIcc_subset_Icc (hr_mem x hx) (hs_mem x hx) (Ioo_subset_Icc_self ht)).1,
            lt_of_lt_of_le ht.2 (max_le (hr_mem x hx).2 (hs_mem x hx).2)⟩)) hΦ'_c.intervalIntegrable
    have hR_int : IntervalIntegrable (fun t ↦ R (t, x)) volume (r x) (s x) :=
      (hR_c.comp (continuousOn_id.prodMk continuousOn_const) hsub_u).intervalIntegrable
    have hFx_eq : (∫ t in r x..s x, Fx t x) =
        (∫ t in r x..s x, R (t, x)) - (Φ (s x) - Φ (r x)) := by
      rw [← hftc, ← intervalIntegral.integral_sub hR_int hΦ'_c.intervalIntegrable]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [Fx, R, Φ']; ring
    rw [hFx_eq]; dsimp [E', F, Φ]; ring
  · rw [show E' x - _ = ∫ t in r x..s x, R (t, x) by dsimp [E']; ring]
    have hsub_u : MapsTo (fun t ↦ (t, x)) (uIcc (r x) (s x)) Ω :=
      fun t ht ↦ ⟨uIcc_subset_Icc (hr_mem x hx) (hs_mem x hx) ht, hx⟩
    have hR_pt : ∀ t ∈ Icc (r x) (s x), |R (t, x)| ≤ K * ((1 / 2 : ℝ) * ‖W (t, x)‖ ^ 2) := by
      intro t ht
      have hp : (t, x) ∈ Ω := ⟨⟨(hr_mem x hx).1.trans ht.1, ht.2.trans (hs_mem x hx).2⟩, hx⟩
      have hWd := hW.differentiableOn one_ne_zero _ hp
      have ⟨hG0, hG1⟩ := hC₀ _ hp
      rw [partialX_euclidean2_apply hΩ hp hWd 0, partialT_euclidean2_apply hΩ hp hWd 0] at hG0
      rw [partialX_euclidean2_apply hΩ hp hWd 1, partialT_euclidean2_apply hΩ hp hWd 1] at hG1
      have hMp := (le_abs_self _).trans (hM _ hp)
      have hm1 : |partialT Ω μ₁ (t, x)| ≤ M := (le_max_left _ _).trans hMp
      have hm2 : |partialT Ω μ₂ (t, x)| ≤ M := (le_max_right _ _).trans hMp
      have htri : |R (t, x)| ≤
          |w0 (t, x)| * |partialX Ω w0 (t, x) + μ₁ (t, x) * partialT Ω w0 (t, x)| +
          |w1 (t, x)| * |partialX Ω w1 (t, x) + μ₂ (t, x) * partialT Ω w1 (t, x)| +
          (1 / 2 : ℝ) * (|partialT Ω μ₁ (t, x)| * w0 (t, x) ^ 2 +
            |partialT Ω μ₂ (t, x)| * w1 (t, x) ^ 2) := by
        dsimp [R]
        refine (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans_eq (by simp [abs_mul])) ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans_eq (by simp [abs_mul, sq_abs])) (by positivity)
      rw [norm_sq_euclidean2]; dsimp only [K, w0, w1] at htri ⊢
      nlinarith [sq_nonneg (|W (t, x) 0| - |W (t, x) 1|), sq_abs (W (t, x) 0), sq_abs (W (t, x) 1),
        mul_le_mul_of_nonneg_left hG0 (abs_nonneg (W (t, x) 0)),
        mul_le_mul_of_nonneg_left hG1 (abs_nonneg (W (t, x) 1)),
        sq_nonneg (W (t, x) 0), sq_nonneg (W (t, x) 1)]
    calc |∫ t in r x..s x, R (t, x)|
        ≤ ∫ t in r x..s x, |R (t, x)| := intervalIntegral.abs_integral_le_integral_abs hrs
      _ ≤ ∫ t in r x..s x, K * ((1 / 2 : ℝ) * ‖W (t, x)‖ ^ 2) :=
          intervalIntegral.integral_mono_on hrs
            (hR_c.abs.comp (continuousOn_id.prodMk continuousOn_const) hsub_u).intervalIntegrable
            (((hF_c.const_mul K).comp (continuousOn_id.prodMk continuousOn_const) hsub_u).congr
              fun t _ ↦ by dsimp [F, w0, w1]; rw [norm_sq_euclidean2]).intervalIntegrable hR_pt
      _ = K * ((1 / 2 : ℝ) * ∫ t in r x..s x, ‖W (t, x)‖ ^ 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Fixed-limit IBVP vanishing for a linear symmetric-hyperbolic system on `[A, B] × [C, D]`. -/
private lemma linearHyperbolic_zero_on_rect {A B C D : ℝ} (hAB : A < B) (hCD : C < D)
    {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W (Icc A B ×ˢ Icc C D)) (hμ₁ : ContDiffOn ℝ 1 μ₁ (Icc A B ×ˢ Icc C D))
    (hμ₂ : ContDiffOn ℝ 1 μ₂ (Icc A B ×ˢ Icc C D)) (hG : IsLinHypDiff (Icc A B ×ˢ Icc C D) W μ₁ μ₂)
    (hμ_nn : ∀ x ∈ Icc C D, 0 ≤ μ₁ (B, x) ∧ 0 ≤ μ₂ (B, x))
    (hW_C : ∀ t ∈ Icc A B, W (t, C) = 0) (hW_A : ∀ x ∈ Icc C D, W (A, x) = 0) :
    ∀ p ∈ Icc A B ×ˢ Icc C D, W p = 0 := by
  obtain ⟨K, -, E', hE'_d, hE'_b⟩ := linearHyperbolic_energy_hasDerivWithinAt hAB hCD hW hμ₁ hμ₂ hG
    (r := fun _ ↦ A) (s := fun _ ↦ B) (r' := fun _ ↦ 0) (s' := fun _ ↦ 0)
    (fun _ _ ↦ ⟨le_rfl, hAB.le⟩) (fun _ _ ↦ ⟨hAB.le, le_rfl⟩)
    (fun x _ ↦ hasDerivWithinAt_const x _ _) (fun x _ ↦ hasDerivWithinAt_const x _ _)
  have hE_C : (1 / 2 : ℝ) * ∫ t in A..B, ‖W (t, C)‖ ^ 2 = 0 := by
    rw [(intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hAB.le] at ht; simp [hW_C t ht]).trans intervalIntegral.integral_zero,
      mul_zero]
  have hE_z := eq_zero_of_hasDerivWithinAt_le_mul (K := K) (fun _ _ ↦ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hAB.le fun _ _ ↦ sq_nonneg _)) hE_C hE'_d fun x hx ↦ by
      have hb := (abs_le.mp (hE'_b x hx hAB.le)).2; rw [hW_A x hx] at hb
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, sub_zero, zero_sub] at hb
      linarith [mul_nonneg (hμ_nn x hx).1 (sq_nonneg (W (B, x) 0)),
        mul_nonneg (hμ_nn x hx).2 (sq_nonneg (W (B, x) 1))]
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hc : ContinuousOn (fun τ ↦ ‖W (τ, x)‖ ^ 2) (Icc A B) :=
    (hW.continuousOn.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hτ ↦ ⟨hτ, hx⟩
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_Icc_of_integral_eq_zero hAB hc
    (fun _ _ ↦ sq_nonneg _) (by linarith [hE_z x hx]) t ht))

/-- Backward ODE strict comparison: `g(x') = 0` and `g = 0 → g' < 0` on `[0, x']` imply `g > 0`
on `[0, x')`. -/
private lemma pos_on_Ico_of_deriv_neg_at_zero {g g' : ℝ → ℝ} {x' : ℝ} (hx' : 0 < x')
    (hderiv : ∀ x ∈ Icc 0 x', HasDerivWithinAt g (g' x) (Icc 0 x') x)
    (hg_end : g x' = 0) (hneg : ∀ x ∈ Icc 0 x', g x = 0 → g' x < 0) :
    ∀ x ∈ Ico 0 x', 0 < g x := by
  have hright_neg : ∀ x₀ ∈ Ico 0 x', g x₀ = 0 → ∀ᶠ x in 𝓝[>] x₀, g x < 0 := fun x₀ hx₀ hgx₀ ↦ by
    have hsl : ∀ᶠ x in 𝓝[>] x₀, slope g x₀ x < 0 := by
      simpa [sdiff_singleton_eq_self] using (hasDerivWithinAt_iff_tendsto_slope.mp
        ((hderiv x₀ (Ico_subset_Icc_self hx₀)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem hx₀))).eventually
        (Iio_mem_nhds (hneg x₀ (Ico_subset_Icc_self hx₀) hgx₀))
    filter_upwards [hsl, self_mem_nhdsWithin] with x hx_sl hx_gt
    rwa [slope_def_field, hgx₀, sub_zero, div_lt_iff₀ (sub_pos.mpr hx_gt), zero_mul] at hx_sl
  have hleft_pos : ∀ᶠ x in 𝓝[<] x', 0 < g x := by
    have hsl : ∀ᶠ x in 𝓝[<] x', slope g x' x < 0 := by
      simpa [sdiff_singleton_eq_self] using (hasDerivWithinAt_iff_tendsto_slope.mp
        ((hderiv x' ⟨hx'.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLT_of_mem ⟨hx', le_rfl⟩))).eventually
        (Iio_mem_nhds (hneg x' ⟨hx'.le, le_rfl⟩ hg_end))
    filter_upwards [hsl, self_mem_nhdsWithin] with x hx_sl hx_lt
    have hdx : x - x' < 0 := sub_neg.mpr hx_lt; rw [slope_def_field, hg_end, sub_zero] at hx_sl
    nlinarith [mul_pos_of_neg_of_neg hx_sl hdx, div_mul_cancel₀ (g x) hdx.ne]
  obtain ⟨a₀, ha₀_lt, ha₀_pos⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hleft_pos
  rw [mem_Iio] at ha₀_lt
  let c := max 0 ((a₀ + x') / 2); have hcx' : c < x' := max_lt hx' (by linarith)
  have hc_pos : ∀ x ∈ Ico c x', 0 < g x := fun x hx ↦
    ha₀_pos ⟨lt_of_lt_of_le (by linarith [le_max_right 0 ((a₀ + x') / 2)]) hx.1, hx.2⟩
  intro y hy; by_contra hy_le; push Not at hy_le
  let S := Icc 0 c ∩ g ⁻¹' Iic 0
  have hy_mem : y ∈ S := ⟨⟨hy.1, by
    by_contra hgt; push Not at hgt; exact absurd (hc_pos y ⟨hgt.le, hy.2⟩) (not_lt.mpr hy_le)⟩,
    hy_le⟩
  have hcont_c : ContinuousOn g (Icc 0 c) := fun x hx ↦
    (hderiv x ⟨hx.1, hx.2.trans hcx'.le⟩).continuousWithinAt.mono (Icc_subset_Icc_right hcx'.le)
  have hS_bdd : BddAbove S := ⟨c, fun _ hx ↦ hx.1.2⟩
  let x₀ := sSup S
  have hx₀_mem : x₀ ∈ S :=
    (hcont_c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨y, hy_mem⟩ hS_bdd
  have hx₀_lt : x₀ < c := lt_of_le_of_ne hx₀_mem.1.2 fun heq ↦
    absurd (hc_pos c ⟨le_rfl, hcx'⟩) (not_lt.mpr (heq ▸ hx₀_mem.2))
  have hpos_r : ∀ x ∈ Ioo x₀ c, 0 < g x := fun x hx ↦ by
    by_contra hx_le; push Not at hx_le
    exact absurd (le_csSup hS_bdd ⟨⟨hx₀_mem.1.1.trans hx.1.le, hx.2.le⟩, hx_le⟩) (not_le.mpr hx.1)
  have hgx₀_ge : 0 ≤ g x₀ := ge_of_tendsto
    ((hderiv x₀ ⟨hx₀_mem.1.1, hx₀_mem.1.2.trans hcx'.le⟩).continuousWithinAt.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem ⟨hx₀_mem.1.1, hx₀_lt.trans hcx'⟩))
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hx₀_lt) fun x hx ↦ (hpos_r x hx).le)
  obtain ⟨x, hx_lt, hx_oo⟩ := ((hright_neg x₀ ⟨hx₀_mem.1.1, hx₀_lt.trans hcx'⟩
    (le_antisymm hx₀_mem.2 hgx₀_ge)).and (Ioo_mem_nhdsGT hx₀_lt)).exists
  exact absurd (hpos_r x hx_oo) (not_lt.mpr hx_lt.le)

/-- Characteristic-cone vanishing for `W_x + diag(μ₁, μ₂) W_t = G` on `rectStripDomain ta tb L`. -/
private theorem cone_zero_of_linear_pde {ta tb L lam₀ t' x' : ℝ}
    (htab : ta < tb) (hlam₀ : 0 < lam₀) {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {μ₁ μ₂ : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W (rectStripDomain ta tb L))
    (hμ₁ : ContDiffOn ℝ 1 μ₁ (rectStripDomain ta tb L))
    (hμ₂ : ContDiffOn ℝ 1 μ₂ (rectStripDomain ta tb L))
    (hμ_bnd : ∀ p ∈ rectStripDomain ta tb L, 0 < μ₂ p ∧ μ₂ p < μ₁ p ∧ μ₁ p ≤ 1 / lam₀)
    (hG : IsLinHypDiff (rectStripDomain ta tb L) W μ₁ μ₂)
    (hp' : (t', x') ∈ rectStripDomain ta tb L) (hta_cone : ta ≤ t' - x' / lam₀)
    (hbd : ∀ t ∈ Icc (t' - x' / lam₀) t', W (t, 0) = 0) : W (t', x') = 0 := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x' from hp'.2.1) with hx'0 | hx'_pos
  · rw [← hx'0]; exact hbd t' ⟨by rw [← hx'0, zero_div, sub_zero], le_rfl⟩
  let Ω := rectStripDomain ta tb L; let Ω' := Icc ta tb ×ˢ Icc 0 x'
  have hΩ := uniqueDiffOn_rectStripDomain htab (lt_of_lt_of_le hx'_pos hp'.2.2)
  have hΩ' : UniqueDiffOn ℝ Ω' :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc htab) (uniqueDiffOn_Icc hx'_pos)
  have hsub : Ω' ⊆ Ω := prod_mono_right (Icc_subset_Icc_right hp'.2.2)
  have hx'_mem : x' ∈ Icc 0 x' := ⟨hx'_pos.le, le_rfl⟩
  have mk_char : ∀ {μ : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 μ Ω → (∀ p ∈ Ω, 0 ≤ μ p ∧ μ p ≤ 1 / lam₀) →
      ∃ t : ℝ → ℝ, t x' = t' ∧ ContinuousOn t (Icc 0 x') ∧
        (∀ x ∈ Icc 0 x', t x ∈ Icc (t' - x' / lam₀) t') ∧ (∀ x ∈ Icc 0 x', t x ∈ Icc ta tb) ∧
        (∀ x ∈ Icc 0 x', HasDerivWithinAt t (μ (t x, x)) (Icc 0 x') x) := fun {μ} hμ hμb ↦ by
    let F : ℝ → ℝ → ℝ := fun x u ↦ μ ((projIcc ta tb htab.le u : ℝ), x)
    have hFc : ContinuousOn (Function.uncurry F) (Icc 0 x' ×ˢ univ) :=
      hμ.continuousOn.comp (((continuous_subtype_val.comp (continuous_projIcc (h := htab.le))).comp
        continuous_snd).prodMk continuous_fst).continuousOn
      fun p hp ↦ ⟨(projIcc ta tb htab.le p.2).2, hp.1.1, hp.1.2.trans hp'.2.2⟩
    obtain ⟨K, hK_nn, hK⟩ := exists_bound_on_rect (A := ta) (B := tb) (C := 0) (D := L)
      (continuousOn_partials hΩ hμ).1
    have hFl : ∀ x ∈ Icc 0 x', ∀ u v : ℝ, ‖F x u - F x v‖ ≤ K * ‖u - v‖ := fun x hx u v ↦ by
      have hxL : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hp'.2.2⟩
      exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ ↦ μ (τ, x))
        (f' := fun τ ↦ partialT Ω μ (τ, x)) (s := Icc ta tb) (C := K)
        (fun τ hτ ↦ (hasDerivWithinAt_slice_rect hτ hxL
          (hμ.differentiableOn one_ne_zero _ ⟨hτ, hxL⟩)).1)
        (fun τ hτ ↦ by simpa [Real.norm_eq_abs, Ω, rectStripDomain_def] using hK (τ, x) ⟨hτ, hxL⟩)
        (convex_Icc ta tb) (projIcc ta tb htab.le v).2 (projIcc ta tb htab.le u).2).trans
        (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using abs_projIcc_sub_le htab.le u v) hK_nn)
    let t := ODE.nonautFlow F 0 x' x' t'
    have htc : ∀ x ∈ Icc 0 x', t x ∈ Icc (t' - x' / lam₀) t' := fun x hx ↦ by
      rw [show t x = t' - ∫ s in x..x', F s (t s) by
        dsimp only [t]
        rw [ODE.nonautFlow_eq_integral hx'_mem hFc hFl t' hx, intervalIntegral.integral_symm]; ring]
      have hcomp : ContinuousOn (fun s ↦ F s (t s)) (Icc x x') :=
        (hFc.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hx'_mem hFc hFl t'))
          fun s hs ↦ ⟨hs, mem_univ _⟩).mono (Icc_subset_Icc_left hx.1)
      have hnn : 0 ≤ ∫ s in x..x', F s (t s) := intervalIntegral.integral_nonneg hx.2 fun s hs ↦
        (hμb _ ⟨(projIcc ta tb htab.le _).2, hx.1.trans hs.1, hs.2.trans hp'.2.2⟩).1
      have hup : ∫ s in x..x', F s (t s) ≤ (1 / lam₀) * (x' - x) := by
        have hm := intervalIntegral.integral_mono_on hx.2 (hcomp.intervalIntegrable_of_Icc hx.2)
          (intervalIntegrable_const (μ := volume)) fun s hs ↦
            (hμb _ ⟨(projIcc ta tb htab.le _).2, hx.1.trans hs.1, hs.2.trans hp'.2.2⟩).2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
      have hdiv : (1 / lam₀) * (x' - x) ≤ x' / lam₀ :=
        (mul_le_mul_of_nonneg_left (show x' - x ≤ x' by linarith [hx.1]) (by positivity)).trans_eq
          (by ring)
      exact ⟨by linarith, by linarith⟩
    have htm : ∀ x ∈ Icc 0 x', t x ∈ Icc ta tb := fun x hx ↦
      ⟨hta_cone.trans (htc x hx).1, (htc x hx).2.trans hp'.1.2⟩
    refine ⟨t, ODE.nonautFlow_init F hx'_mem t', ODE.continuousOn_nonautFlow hx'_mem hFc hFl t',
      htc, htm, fun x hx ↦ ?_⟩
    convert ODE.hasDerivWithinAt_nonautFlow hx'_mem hFc hFl t' hx using 1
    simp [F, t, projIcc_of_mem htab.le (htm x hx)]
  obtain ⟨t₁, ht₁_end, ht₁_cont, ht₁_c, ht₁_m, ht₁_d⟩ := mk_char hμ₁ fun p hp ↦
    ⟨((hμ_bnd p hp).1.trans (hμ_bnd p hp).2.1).le, (hμ_bnd p hp).2.2⟩
  obtain ⟨t₂, ht₂_end, -, ht₂_c, ht₂_m, ht₂_d⟩ := mk_char hμ₂ fun p hp ↦
    ⟨(hμ_bnd p hp).1.le, (hμ_bnd p hp).2.1.le.trans (hμ_bnd p hp).2.2⟩
  have ht₁_lt : ∀ x ∈ Ico 0 x', t₁ x < t₂ x := fun x hx ↦ by
    have hpos := pos_on_Ico_of_deriv_neg_at_zero hx'_pos
      (fun ξ hξ ↦ (ht₂_d ξ hξ).sub (ht₁_d ξ hξ)) (by simp [ht₂_end, ht₁_end])
      (fun ξ hξ hz ↦ by
        rw [Pi.sub_apply, sub_eq_zero] at hz; rw [hz]
        exact sub_neg.mpr (hμ_bnd (t₁ ξ, ξ) ⟨ht₁_m ξ hξ, hξ.1, hξ.2.trans hp'.2.2⟩).2.1) x hx
    rw [Pi.sub_apply] at hpos; linarith
  have ht₁_le : ∀ x ∈ Icc 0 x', t₁ x ≤ t₂ x := fun x hx ↦
    (eq_or_lt_of_le hx.2).elim (fun h ↦ by rw [h, ht₁_end, ht₂_end]) fun h ↦ (ht₁_lt x ⟨hx.1, h⟩).le
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hG
  have hG' : IsLinHypDiff Ω' W μ₁ μ₂ := ⟨C₀, hC₀_nn, fun p hp ↦ by
    have hpm := partial_mono hsub hΩ' hp (hW.differentiableOn one_ne_zero p (hsub hp))
    rw [hpm.1, hpm.2]; exact hC₀ p (hsub hp)⟩
  obtain ⟨K, -, E', hE'_d, hE'_b⟩ := linearHyperbolic_energy_hasDerivWithinAt htab hx'_pos
    (hW.mono hsub) (hμ₁.mono hsub) (hμ₂.mono hsub) hG' ht₁_m ht₂_m ht₁_d ht₂_d
  have hE_0 : (1 / 2 : ℝ) * ∫ t in t₁ 0..t₂ 0, ‖W (t, 0)‖ ^ 2 = 0 := by
    rw [(intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (ht₁_le 0 ⟨le_rfl, hx'_pos.le⟩)] at ht
      simp [hbd t ⟨(ht₁_c 0 ⟨le_rfl, hx'_pos.le⟩).1.trans ht.1,
        ht.2.trans (ht₂_c 0 ⟨le_rfl, hx'_pos.le⟩).2⟩]).trans intervalIntegral.integral_zero,
      mul_zero]
  have hE_zero := eq_zero_of_hasDerivWithinAt_le_mul (K := K) (fun x hx ↦ mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (ht₁_le x hx) fun _ _ ↦ sq_nonneg _)) hE_0 hE'_d fun x hx ↦ by
      have hb := (abs_le.mp (hE'_b x hx (ht₁_le x hx))).2
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hμ_bnd (t₂ x, x) ⟨ht₂_m x hx, hx.1, hx.2.trans hp'.2.2⟩).2.1.le)
          (sq_nonneg (W (t₂ x, x) 0)),
        mul_nonneg (sub_nonneg.mpr
          (hμ_bnd (t₁ x, x) ⟨ht₁_m x hx, hx.1, hx.2.trans hp'.2.2⟩).2.1.le)
          (sq_nonneg (W (t₁ x, x) 1))]
  have hW_curve : ∀ x ∈ Ico 0 x', W (t₁ x, x) = 0 := fun x hx ↦ by
    have hc : ContinuousOn (fun t ↦ ‖W (t, x)‖ ^ 2) (Icc (t₁ x) (t₂ x)) :=
      (hW.continuousOn.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨⟨(ht₁_m x (Ico_subset_Icc_self hx)).1.trans ht.1,
          ht.2.trans (ht₂_m x (Ico_subset_Icc_self hx)).2⟩, hx.1, hx.2.le.trans hp'.2.2⟩
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_Icc_of_integral_eq_zero (ht₁_lt x hx) hc
      (fun _ _ ↦ sq_nonneg _) (by linarith [hE_zero x (Ico_subset_Icc_self hx)])
      (t₁ x) ⟨le_rfl, (ht₁_lt x hx).le⟩))
  have hc_curve : ContinuousOn (fun x ↦ W (t₁ x, x)) (Icc 0 x') :=
    hW.continuousOn.comp (ht₁_cont.prodMk continuousOn_id)
      fun x hx ↦ ⟨ht₁_m x hx, hx.1, hx.2.trans hp'.2.2⟩
  have ht1 : Tendsto (fun x ↦ W (t₁ x, x)) (𝓝[<] x') (𝓝 (W (t', x'))) := by
    rw [← ht₁_end]
    exact (hc_curve x' hx'_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem ⟨hx'_pos, le_rfl⟩)
  exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr'
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hx'_pos) fun x hx ↦ (hW_curve x ⟨hx.1.le, hx.2⟩).symm))

private lemma contDiffOn_inv_lambda_of_perturbation {a γ ρBar uBar : ℝ} {α : ℝ → ℝ}
    (hα : Continuous α) {Ω : Set (ℝ × ℝ)} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω m) :
    ContDiffOn ℝ 1 (invLam1 a γ ρBar uBar α m) Ω ∧
    ContDiffOn ℝ 1 (invLam2 a γ ρBar uBar α m) Ω := by
  have hr := ((contDiff_one_bgRiemannR hα a γ ρBar uBar).comp_contDiffOn (s := Ω)
    contDiff_fst.contDiffOn).add (contDiffOn_coord_of_euclidean2 hm.1 0)
  have hs := ((contDiff_one_bgRiemannS hα a γ ρBar uBar).comp_contDiffOn (s := Ω)
    contDiff_fst.contDiffOn).add (contDiffOn_coord_of_euclidean2 hm.1 1)
  exact ⟨contDiffOn_const.div ((contDiffOn_const.mul hr).sub (contDiffOn_const.mul hs))
      fun p hp ↦ (hm.2.1 p hp).1.ne',
    contDiffOn_const.div ((contDiffOn_const.mul hr).add (contDiffOn_const.mul hs))
      fun p hp ↦ (hm.2.1 p hp).2.ne'⟩

/-- Linear difference system for two solutions `m₁, m₂` of `SatisfiesPerturbationPDEOn`. -/
private lemma perturbation_linear_pde_diff {a γ ρBar uBar A B C D : ℝ}
    (hAB : A < B) (hCD : C < D) {α : ℝ → ℝ} (hα : Continuous α)
    {m₁ m₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm₁ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (Icc A B ×ˢ Icc C D) m₁)
    (hm₂ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (Icc A B ×ˢ Icc C D) m₂) :
    let Ω := Icc A B ×ˢ Icc C D
    ContDiffOn ℝ 1 (fun p ↦ m₁ p - m₂ p) Ω ∧ ContDiffOn ℝ 1 (invLam1 a γ ρBar uBar α m₁) Ω ∧
    ContDiffOn ℝ 1 (invLam2 a γ ρBar uBar α m₁) Ω ∧
    IsLinHypDiff Ω (fun p ↦ m₁ p - m₂ p) (invLam1 a γ ρBar uBar α m₁)
      (invLam2 a γ ρBar uBar α m₁) := by
  let Ω := Icc A B ×ˢ Icc C D
  have hΩ : UniqueDiffOn ℝ Ω := UniqueDiffOn.prod (uniqueDiffOn_Icc hAB) (uniqueDiffOn_Icc hCD)
  obtain ⟨hμ₁, hμ₂⟩ := contDiffOn_inv_lambda_of_perturbation hα hm₁
  obtain ⟨hν₁, hν₂⟩ := contDiffOn_inv_lambda_of_perturbation hα hm₂
  let W := fun p ↦ m₁ p - m₂ p
  refine ⟨hm₁.1.sub hm₂.1, hμ₁, hμ₂, ?_⟩
  obtain ⟨Bμ, hBμ_nn, hBμ⟩ := exists_bound_on_rect
    (ContinuousOn.sup (ContinuousOn.sup hμ₁.continuousOn.abs hμ₂.continuousOn.abs)
      (ContinuousOn.sup hν₁.continuousOn.abs hν₂.continuousOn.abs))
  obtain ⟨Bα, hBα_nn, hBα⟩ := exists_bound_on_rect (hα.comp continuous_fst).continuousOn
  obtain ⟨Bm, hBm_nn, hBm⟩ := exists_bound_on_rect
    ((contDiffOn_coord_of_euclidean2 hm₂.1 0).continuousOn.abs.add
      (contDiffOn_coord_of_euclidean2 hm₂.1 1).continuousOn.abs)
  obtain ⟨Bdt, hBdt_nn, hBdt⟩ := exists_bound_on_rect
    (ContinuousOn.sup (continuousOn_partials hΩ (contDiffOn_coord_of_euclidean2 hm₂.1 0)).1.abs
      (continuousOn_partials hΩ (contDiffOn_coord_of_euclidean2 hm₂.1 1)).1.abs)
  let cγ := |(γ + 1) / 2| + |(γ - 3) / 2| + |(3 - γ) / 2|
  have hcγ_nn : 0 ≤ cγ := by positivity
  let C₀ := cγ * Bμ ^ 2 * Bdt + (Bα / 2) * cγ * Bμ ^ 2 * Bm + (Bα / 2) * Bμ
  refine ⟨C₀, by positivity, fun p hp ↦ ?_⟩
  have hm₁d := hm₁.1.differentiableOn one_ne_zero p hp
  have hm₂d := hm₂.1.differentiableOn one_ne_zero p hp
  have hBμp := (le_abs_self _).trans (hBμ p hp)
  have hBdtp := (le_abs_self _).trans (hBdt p hp); have hBmp := (le_abs_self _).trans (hBm p hp)
  have hld := abs_lambda_diff_le γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
    (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1) (bgRiemannR a γ ρBar uBar α p.1 + m₂ p 0)
    (bgRiemannS a γ ρBar uBar α p.1 + m₂ p 1)
  rw [show (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0) -
        (bgRiemannR a γ ρBar uBar α p.1 + m₂ p 0) = W p 0 by simp [W],
      show (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1) -
        (bgRiemannS a γ ρBar uBar α p.1 + m₂ p 1) = W p 1 by simp [W]] at hld
  have hinv_diff : ∀ {l1 l2 : ℝ}, l1 ≠ 0 → l2 ≠ 0 → |1 / l1| ≤ Bμ → |1 / l2| ≤ Bμ →
      |l2 - l1| ≤ cγ * (|W p 0| + |W p 1|) →
      |1 / l1 - 1 / l2| ≤ cγ * Bμ ^ 2 * (|W p 0| + |W p 1|) :=
    fun {l1 l2} hl1 hl2 hb1 hb2 hdl ↦ by
      rw [show 1 / l1 - 1 / l2 = (l2 - l1) * ((1 / l1) * (1 / l2)) by field_simp [hl1, hl2],
        abs_mul, abs_mul]
      exact (mul_le_mul hdl (mul_le_mul hb1 hb2 (abs_nonneg _) hBμ_nn) (by positivity)
        (by positivity)).trans_eq (by ring)
  have hXsub := partialX_sub hΩ hp hm₁d hm₂d; have hTsub := partialT_sub hΩ hp hm₁d hm₂d
  have hstep : ∀ {i : Fin 2} {μ ν : ℝ},
      partialX Ω m₁ p i + μ * partialT Ω m₁ p i = (α p.1 / 2) * μ * (m₁ p 0 + m₁ p 1) →
      partialX Ω m₂ p i + ν * partialT Ω m₂ p i = (α p.1 / 2) * ν * (m₂ p 0 + m₂ p 1) →
      |μ| ≤ Bμ → |partialT Ω m₂ p i| ≤ Bdt → |μ - ν| ≤ cγ * Bμ ^ 2 * (|W p 0| + |W p 1|) →
      |partialX Ω W p i + μ * partialT Ω W p i| ≤ C₀ * (|W p 0| + |W p 1|) := by
    intro i μ ν he1 he2 hμb hdtb hmn
    rw [show partialX Ω W p i + μ * partialT Ω W p i = (ν - μ) * partialT Ω m₂ p i +
        (α p.1 / 2) * (μ - ν) * (m₂ p 0 + m₂ p 1) + (α p.1 / 2) * μ * (W p 0 + W p 1) by
      rw [hXsub, hTsub]; simp only [PiLp.sub_apply, W]; linear_combination he1 - he2]
    have h1 : |(ν - μ) * partialT Ω m₂ p i| ≤ cγ * Bμ ^ 2 * Bdt * (|W p 0| + |W p 1|) := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_mul hmn hdtb (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |(α p.1 / 2) * (μ - ν) * (m₂ p 0 + m₂ p 1)| ≤
        (Bα / 2) * cγ * Bμ ^ 2 * Bm * (|W p 0| + |W p 1|) := by
      simp only [abs_mul, abs_div, abs_two]
      exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (hBα p hp) zero_le_two) hmn
        (abs_nonneg _) (by positivity)) ((abs_add_le _ _).trans hBmp) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have h3 : |(α p.1 / 2) * μ * (W p 0 + W p 1)| ≤ (Bα / 2) * Bμ * (|W p 0| + |W p 1|) := by
      simp only [abs_mul, abs_div, abs_two]
      exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (hBα p hp) zero_le_two) hμb
        (abs_nonneg _) (by positivity)) (abs_add_le _ _) (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      (by dsimp only [C₀]; linarith))
  have he₁ := hm₁.2.2 p hp; have he₂ := hm₂.2.2 p hp
  refine ⟨hstep (i := 0) (by linear_combination he₁.1) (by linear_combination he₂.1)
      ((le_max_left _ _).trans ((le_max_left _ _).trans hBμp))
      (by rw [partialT_euclidean2_apply hΩ hp hm₂d 0]; exact (le_max_left _ _).trans hBdtp)
      (hinv_diff (hm₁.2.1 p hp).1.ne' (hm₂.2.1 p hp).1.ne'
        ((le_max_left _ _).trans ((le_max_left _ _).trans hBμp))
        ((le_max_left _ _).trans ((le_max_right _ _).trans hBμp)) hld.1),
    hstep (i := 1) (by linear_combination he₁.2) (by linear_combination he₂.2)
      ((le_max_right _ _).trans ((le_max_left _ _).trans hBμp))
      (by rw [partialT_euclidean2_apply hΩ hp hm₂d 1]; exact (le_max_right _ _).trans hBdtp)
      (hinv_diff (hm₁.2.1 p hp).2.ne' (hm₂.2.1 p hp).2.ne'
        ((le_max_right _ _).trans ((le_max_left _ _).trans hBμp))
        ((le_max_right _ _).trans ((le_max_right _ _).trans hBμp)) hld.2)⟩

end EnergyEngine

/-! ### 2. Characteristic-Cone Uniqueness and Section 3 Time-Periodicity -/

section CharacteristicConeAndSection3

/-- Backward characteristic-cone uniqueness on `rectStripDomain ta tb L`: if two supersonic $C^1$
perturbation solutions `m₁, m₂` agree on `[t' - x' / lam₀, t'] × {0}`, then
`m₁ (t', x') = m₂ (t', x')`. -/
theorem perturbation_eq_on_characteristic_cone {a γ L ρBar uBar ta tb lam₀ t' x' : ℝ}
    (htab : ta < tb) (hlam₀ : 0 < lam₀) {α : ℝ → ℝ} (hα : Continuous α)
    {m₁ m₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm₁ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain ta tb L) m₁)
    (hm₂ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain ta tb L) m₂)
    (hsup₁ : ∀ p ∈ rectStripDomain ta tb L,
      lam₀ ≤ lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1) ∧
      lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1) <
      lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1))
    (hp' : (t', x') ∈ rectStripDomain ta tb L) (hta_cone : ta ≤ t' - x' / lam₀)
    (hbd : ∀ t ∈ Set.Icc (t' - x' / lam₀) t', m₁ (t, 0) = m₂ (t, 0)) :
    m₁ (t', x') = m₂ (t', x') := by
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x' from hp'.2.1) with hx'0 | hx'_pos
  · rw [← hx'0]; exact hbd t' ⟨by rw [← hx'0, zero_div, sub_zero], le_rfl⟩
  obtain ⟨hW, hμ₁, hμ₂, hG⟩ :=
    perturbation_linear_pde_diff htab (hx'_pos.trans_le hp'.2.2) hα hm₁ hm₂
  exact sub_eq_zero.mp (cone_zero_of_linear_pde htab hlam₀ hW hμ₁ hμ₂ (fun p hp ↦ by
    obtain ⟨h1, h12⟩ := hsup₁ p hp
    exact ⟨one_div_pos.mpr ((hlam₀.trans_le h1).trans h12),
      one_div_lt_one_div_of_lt (hlam₀.trans_le h1) h12, one_div_le_one_div_of_le hlam₀ h1⟩)
    hG hp' hta_cone fun t ht ↦ sub_eq_zero.mpr (hbd t ht))

private lemma satisfiesPerturbationPDEOn_mono {a γ ρBar uBar : ℝ} {α : ℝ → ℝ}
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsub : Ω₁ ⊆ Ω₂) (hΩ₁ : UniqueDiffOn ℝ Ω₁)
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω₂ m) :
    SatisfiesPerturbationPDEOn a γ ρBar uBar α Ω₁ m :=
  ⟨hm.1.mono hsub, fun p hp ↦ hm.2.1 p (hsub hp), fun p hp ↦ by
    have hpm := partial_mono hsub hΩ₁ hp (hm.1.differentiableOn one_ne_zero p (hsub hp))
    rw [hpm.1, hpm.2]; exact hm.2.2 p (hsub hp)⟩

private lemma satisfiesPerturbationPDEOn_shift_time {a γ L ρBar uBar P : ℝ} (hL : 0 < L)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) m) :
    SatisfiesPerturbationPDEOn a γ ρBar uBar α (fullStripDomain L) (fun q ↦ m (q.1 + P, q.2)) := by
  let Ω := fullStripDomain L; have hΩ := uniqueDiffOn_fullStripDomain hL
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + P, q.2)
  have hφ_maps : MapsTo φ Ω Ω := fun _ hq ↦ ⟨trivial, hq.2⟩
  refine ⟨hm.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn hφ_maps,
    fun p hp ↦ by simpa only [φ, bgRiemannR_periodic hα a γ ρBar uBar p.1,
      bgRiemannS_periodic hα a γ ρBar uBar p.1] using hm.2.1 (φ p) (hφ_maps hp), fun p hp ↦ ?_⟩
  have hφ_fd : HasFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).add (hasFDerivAt_const P p)).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp)
  have hcomp : HasFDerivWithinAt (m ∘ φ) (fderivWithin ℝ m Ω (φ p)) Ω p := by
    simpa only [ContinuousLinearMap.comp_id] using
      (hm.1.differentiableOn one_ne_zero (φ p) (hφ_maps hp)).hasFDerivWithinAt.comp p
        hφ_fd.hasFDerivWithinAt hφ_maps
  have hT := partialT_eq_of_hasFDerivWithinAt hΩ hp hcomp
  have hX := partialX_eq_of_hasFDerivWithinAt hΩ hp hcomp
  change partialT Ω (fun q ↦ m (q.1 + P, q.2)) p = partialT Ω m (φ p) at hT
  change partialX Ω (fun q ↦ m (q.1 + P, q.2)) p = partialX Ω m (φ p) at hX
  rw [hT, hX]
  simpa only [φ, hα.periodic p.1, bgRiemannR_periodic hα a γ ρBar uBar p.1,
    bgRiemannS_periodic hα a γ ρBar uBar p.1] using hm.2.2 (φ p) (hφ_maps hp)

/-- Eventual time-periodicity of small $BC^1$ supersonic solutions: any small $BC^1$ solution
$(r, s)$ of `SatisfiesSwappedRiemannCauchy` satisfies
$\lambda_0 = \inf_{[0,\infty)\times[0,L]} \lambda_1(r, s) > 0$ and is $P$-periodic in time for all
$t \ge L / \lambda_0$ and $x \in [0, L]$. -/
theorem section3_timePeriodic_of_small_C1 {a γ L P ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α ρL uL : ℝ → ℝ}
    (hα : IsAdmissibleForcing P α) (hρL : Function.Periodic ρL P) (huL : Function.Periodic uL P) :
    ∃ ε₀ > 0, ∀ r s : ℝ × ℝ → ℝ,
      SatisfiesSwappedRiemannCauchy a γ L ρBar uBar α ρL uL r s →
      MemBC1On (fullStripDomain L) (fun q ↦ r q - bgRiemannR a γ ρBar uBar α q.1) →
      MemBC1On (fullStripDomain L) (fun q ↦ s q - bgRiemannS a γ ρBar uBar α q.1) →
      c1NormOn (fullStripDomain L) (fun q ↦ r q - bgRiemannR a γ ρBar uBar α q.1) +
        c1NormOn (fullStripDomain L) (fun q ↦ s q - bgRiemannS a γ ρBar uBar α q.1) ≤ ε₀ →
      let lam₀ := sInf ((fun p ↦ lambda1OfRiemann γ (r p) (s p)) '' halfStripDomain L)
      0 < lam₀ ∧
        ∀ t : ℝ, L / lam₀ ≤ t → ∀ x ∈ Set.Icc 0 L,
          r (t + P, x) = r (t, x) ∧ s (t + P, x) = s (t, x) := by
  let cBar := isenSoundSpeed a γ ρBar
  have hcBar : 0 < cBar := isenSoundSpeed_pos ha (by linarith) hρBar
  let ε₀ := min ((uBar - cBar) / (2 * (γ + 2))) (cBar / (γ - 1))
  refine ⟨ε₀, lt_min (div_pos (sub_pos.mpr hsnc) (by linarith))
    (div_pos hcBar (sub_pos.mpr hγ)), fun r s hsol hmr hms hsmall ↦ ?_⟩
  let m0 : ℝ × ℝ → ℝ := fun q ↦ r q - bgRiemannR a γ ρBar uBar α q.1
  let m1 : ℝ × ℝ → ℝ := fun q ↦ s q - bgRiemannS a γ ρBar uBar α q.1
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ vec2OfComponents (m0 q) (m1 q)
  have hm_eq_r : (fun q ↦ bgRiemannR a γ ρBar uBar α q.1 + m q 0) = r := by ext q; simp [m, m0]
  have hm_eq_s : (fun q ↦ bgRiemannS a γ ρBar uBar α q.1 + m q 1) = s := by ext q; simp [m, m1]
  obtain ⟨hm_pde, hm_bd⟩ := (satisfiesPerturbationPDEOn_iff_satisfiesSwappedRiemannCauchy hL
    hα.continuous m).mpr (by rwa [hm_eq_r, hm_eq_s])
  have hpt : ∀ p ∈ fullStripDomain L, |m0 p| + |m1 p| ≤ ε₀ := fun p hp ↦ by
    have h0 := norm_add_partials_le_c1NormOn hmr hp; have h1 := norm_add_partials_le_c1NormOn hms hp
    rw [Real.norm_eq_abs] at h0 h1
    linarith [norm_nonneg (partialT (fullStripDomain L) m0 p),
      norm_nonneg (partialX (fullStripDomain L) m0 p),
      norm_nonneg (partialT (fullStripDomain L) m1 p),
      norm_nonneg (partialX (fullStripDomain L) m1 p)]
  have hlam1_low : ∀ p ∈ fullStripDomain L, (uBar - cBar) / 2 ≤ lambda1OfRiemann γ (r p) (s p) :=
    fun p hp ↦ by
      have hd : lambda1OfRiemann γ (r p) (s p) =
          bgVelocity uBar α p.1 - cBar + lambda1OfRiemann γ (m0 p) (m1 p) := by
        rw [show r p = bgRiemannR a γ ρBar uBar α p.1 + m0 p by dsimp [m0]; ring,
          show s p = bgRiemannS a γ ρBar uBar α p.1 + m1 p by dsimp [m1]; ring,
          lambda1OfRiemann_add, lambda1OfRiemann_bg_eq hγ.ne']
      have hpert : |lambda1OfRiemann γ (m0 p) (m1 p)| ≤ (γ + 2) * ε₀ := by
        rw [lambda1OfRiemann_def]
        have h1 : |(γ + 1) / 2| ≤ γ + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |(γ - 3) / 2| ≤ γ + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc _ ≤ |(γ + 1) / 2| * |m0 p| + |(γ - 3) / 2| * |m1 p| :=
              (abs_sub _ _).trans_eq (by simp [abs_mul])
          _ ≤ (γ + 2) * |m0 p| + (γ + 2) * |m1 p| := by gcongr
          _ ≤ (γ + 2) * ε₀ := by nlinarith [hpt p hp]
      have hε1 : (γ + 2) * ε₀ ≤ (uBar - cBar) / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans_eq
          (by field_simp [show γ + 2 ≠ 0 by linarith])
      linarith [(abs_le.mp hpert).1, uBar_le_bgVelocity hP huBar.le hα p.1]
  have hrs_lt : ∀ p ∈ fullStripDomain L, r p < s p := fun p hp ↦ by
    have hbg := bgRiemannS_sub_bgRiemannR a γ ρBar uBar α p.1
    have hmd : |m1 p - m0 p| ≤ ε₀ := (abs_sub _ _).trans (by linarith [hpt p hp])
    have hε2 : ε₀ ≤ cBar / (γ - 1) := min_le_right _ _
    have hpos : 0 < cBar / (γ - 1) := div_pos hcBar (sub_pos.mpr hγ)
    dsimp only [m0, m1, cBar] at hmd hε2 hpos ⊢
    linarith [(abs_le.mp hmd).1, show (2 / (γ - 1)) * isenSoundSpeed a γ ρBar =
      2 * (isenSoundSpeed a γ ρBar / (γ - 1)) by ring]
  let S := (fun p ↦ lambda1OfRiemann γ (r p) (s p)) '' halfStripDomain L
  let lam₀ := sInf S
  have hS_low : ∀ y ∈ S, (uBar - cBar) / 2 ≤ y := by
    rintro y ⟨p, hp, rfl⟩; exact hlam1_low p ⟨trivial, hp.2⟩
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le (half_pos (sub_pos.mpr hsnc))
    (le_csInf ⟨_, ⟨(0, 0), ⟨le_rfl, le_rfl, hL.le⟩, rfl⟩⟩ hS_low)
  have hlam₀_le : ∀ p ∈ halfStripDomain L, lam₀ ≤ lambda1OfRiemann γ (r p) (s p) := fun p hp ↦
    csInf_le ⟨(uBar - cBar) / 2, hS_low⟩ ⟨p, hp, rfl⟩
  let mP : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ m (q.1 + P, q.2)
  have hmP_pde := satisfiesPerturbationPDEOn_shift_time hL hα hm_pde
  have hbd_pos : ∀ t : ℝ, 0 < t → m (t, 0) = mP (t, 0) := fun t ht ↦ by
    dsimp [mP]
    rw [hm_bd t, hm_bd (t + P), perturbationStarBoundary_def, perturbationStarBoundary_def]
    simp only [ht, show 0 < t + P by linarith, ↓reduceIte, riemannBoundaryR_def,
      riemannBoundaryS_def, hρL t, huL t, bgRiemannR_periodic hα a γ ρBar uBar t,
      bgRiemannS_periodic hα a γ ρBar uBar t]
  have hbd_nn : ∀ t : ℝ, 0 ≤ t → m (t, 0) = mP (t, 0) := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ by
      subst h
      have ht2 : Tendsto (fun τ ↦ mP (τ, 0)) (𝓝[>] 0) (𝓝 (mP (0, 0))) :=
        (hmP_pde.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, le_rfl, hL.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique
        ((hm_pde.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, le_rfl, hL.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (ht2.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun τ hτ ↦ (hbd_pos τ hτ).symm)))
      (hbd_pos t)
  refine ⟨hlam₀_pos, fun t' ht' x' hx' ↦ ?_⟩
  have h0tb : (0 : ℝ) < t' + 1 := by linarith [div_pos hL hlam₀_pos]
  have hsub : rectStripDomain 0 (t' + 1) L ⊆ fullStripDomain L := fun _ hp ↦ ⟨trivial, hp.2⟩
  have hcone := perturbation_eq_on_characteristic_cone h0tb hlam₀_pos hα.continuous
    (satisfiesPerturbationPDEOn_mono hsub (uniqueDiffOn_rectStripDomain h0tb hL) hm_pde)
    (satisfiesPerturbationPDEOn_mono hsub (uniqueDiffOn_rectStripDomain h0tb hL) hmP_pde)
    (fun p hp ↦ by rw [congrFun hm_eq_r p, congrFun hm_eq_s p]
                   exact ⟨hlam₀_le p ⟨hp.1.1, hp.2⟩,
                     lambda1OfRiemann_lt_lambda2OfRiemann hγ (hrs_lt p (hsub hp))⟩)
    ⟨⟨(div_pos hL hlam₀_pos).le.trans ht', by linarith⟩, hx'⟩
    (by linarith [div_le_div_of_nonneg_right hx'.2 hlam₀_pos.le])
    (fun τ hτ ↦ hbd_nn τ (by linarith [div_le_div_of_nonneg_right hx'.2 hlam₀_pos.le, hτ.1]))
  have h0 := (congrArg (fun v ↦ v 0) hcone).symm; have h1 := (congrArg (fun v ↦ v 1) hcone).symm
  simp only [m, m0, m1, vec2OfComponents_zero_apply, vec2OfComponents_one_apply] at h0 h1
  exact ⟨by linarith [bgRiemannR_periodic hα a γ ρBar uBar t'],
    by linarith [bgRiemannS_periodic hα a γ ρBar uBar t']⟩

end CharacteristicConeAndSection3

/-! ### 3. Downstream Uniqueness Corollaries -/

section UniquenessCorollaries

/-- Domain-of-dependence vanishing on `{0} × [0, L]` from vanishing boundary data on `[ta, 0]`. -/
theorem eq_zero_on_nonpos_time_of_zero_boundary {a γ L ρBar uBar ta tb lam₀ : ℝ}
    (hta : ta < 0) (htb : 0 < tb) (hlam₀ : 0 < lam₀) (hta_cone : ta ≤ -L / lam₀)
    {α : ℝ → ℝ} (hα : Continuous α) {m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain ta tb L) m)
    (hsup : ∀ p ∈ rectStripDomain ta tb L,
      lam₀ ≤ lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1) ∧
      lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1) <
      lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m p 1))
    (hbd : ∀ t ∈ Set.Icc ta 0, m (t, 0) = 0) : ∀ x ∈ Set.Icc 0 L, m (0, x) = 0 := by
  intro x hx; rcases eq_or_lt_of_le hx.1 with hx0 | _
  · rw [← hx0]; exact hbd 0 ⟨hta.le, le_rfl⟩
  obtain ⟨hμ₁, hμ₂⟩ := contDiffOn_inv_lambda_of_perturbation hα hm
  obtain ⟨Bα, hBα_nn, hBα⟩ := exists_bound_on_rect (A := ta) (B := tb) (C := 0) (D := L)
    (hα.comp continuous_fst).continuousOn
  have hG : IsLinHypDiff (rectStripDomain ta tb L) m
      (invLam1 a γ ρBar uBar α m) (invLam2 a γ ρBar uBar α m) := by
    refine ⟨Bα / (2 * lam₀), by positivity, fun p hp ↦ ?_⟩
    have hcalc : ∀ {μ v : ℝ}, v = (α p.1 / 2) * μ * (m p 0 + m p 1) → 0 < μ → μ ≤ 1 / lam₀ →
        |v| ≤ (Bα / (2 * lam₀)) * (|m p 0| + |m p 1|) := fun hv hμp hμb ↦ by
      rw [hv]; simp only [abs_mul, abs_div, abs_two, abs_of_pos hμp]
      exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (hBα p hp) zero_le_two) hμb hμp.le
        (by positivity)) (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact ⟨hcalc (by linear_combination (hm.2.2 p hp).1) (one_div_pos.mpr (hm.2.1 p hp).1)
        (one_div_le_one_div_of_le hlam₀ (hsup p hp).1),
      hcalc (by linear_combination (hm.2.2 p hp).2) (one_div_pos.mpr (hm.2.1 p hp).2)
        (one_div_le_one_div_of_le hlam₀ ((hsup p hp).1.trans (hsup p hp).2.le))⟩
  have hcone_x : ta ≤ 0 - x / lam₀ := by
    linarith [div_le_div_of_nonneg_right hx.2 hlam₀.le, show -L / lam₀ = -(L / lam₀) by ring]
  exact cone_zero_of_linear_pde (hta.trans htb) hlam₀ hm.1 hμ₁ hμ₂
    (fun p hp ↦ ⟨one_div_pos.mpr (hm.2.1 p hp).2,
      one_div_lt_one_div_of_lt (hm.2.1 p hp).1 (hsup p hp).2,
      one_div_le_one_div_of_le hlam₀ (hsup p hp).1⟩)
    hG ⟨⟨hta.le, htb.le⟩, hx⟩ hcone_x fun t ht ↦ hbd t ⟨hcone_x.trans ht.1, ht.2⟩

/-- Overlap agreement on `[L / lam₀, T₁] × [0, L]` from matching boundary data on `[0, T₁]`. -/
theorem eq_on_overlap_of_same_boundary {a γ L ρBar uBar T₁ lam₀ : ℝ}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hT₁ : L / lam₀ < T₁)
    {α : ℝ → ℝ} (hα : Continuous α) {m₁ m₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm₁ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m₁)
    (hm₂ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m₂)
    (hsup₁ : ∀ p ∈ rectStripDomain 0 T₁ L,
      lam₀ ≤ lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1) ∧
      lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1) <
      lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α p.1 + m₁ p 0)
        (bgRiemannS a γ ρBar uBar α p.1 + m₁ p 1))
    (hbd : ∀ t ∈ Set.Icc 0 T₁, m₁ (t, 0) = m₂ (t, 0)) :
    ∀ t ∈ Set.Icc (L / lam₀) T₁, ∀ x ∈ Set.Icc 0 L, m₁ (t, x) = m₂ (t, x) := by
  intro t ht x hx
  have hcone : 0 ≤ t - x / lam₀ := by linarith [div_le_div_of_nonneg_right hx.2 hlam₀.le, ht.1]
  exact perturbation_eq_on_characteristic_cone ((div_pos hL hlam₀).trans hT₁) hlam₀ hα hm₁ hm₂
    hsup₁ ⟨⟨(div_pos hL hlam₀).le.trans ht.1, ht.2⟩, hx⟩ hcone
    fun τ hτ ↦ hbd τ ⟨hcone.trans hτ.1, hτ.2.trans ht.2⟩

/-- Two-sided $P$-periodic uniqueness on `ℝ × [xa, xb]` from agreement on a slice `x = x₀`. -/
theorem periodic_perturbation_unique_on_Icc {a γ ρBar uBar P xa xb x₀ : ℝ}
    (hP : 0 < P) (hxab : xa < xb) (hxa : xa ≤ x₀) (hxb : x₀ ≤ xb)
    {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    {m₁ m₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm₁ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (Set.univ ×ˢ Set.Icc xa xb) m₁)
    (hm₂ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (Set.univ ×ˢ Set.Icc xa xb) m₂)
    (hm₁_per : ∀ x ∈ Set.Icc xa xb, Function.Periodic (fun t ↦ m₁ (t, x)) P)
    (hm₂_per : ∀ x ∈ Set.Icc xa xb, Function.Periodic (fun t ↦ m₂ (t, x)) P)
    (hinit : ∀ t : ℝ, m₁ (t, x₀) = m₂ (t, x₀)) :
    ∀ t : ℝ, ∀ x ∈ Set.Icc xa xb, m₁ (t, x) = m₂ (t, x) := by
  let Ω := Icc 0 P ×ˢ Icc xa xb
  have hΩ : UniqueDiffOn ℝ Ω := UniqueDiffOn.prod (uniqueDiffOn_Icc hP) (uniqueDiffOn_Icc hxab)
  have hsub : Ω ⊆ Set.univ ×ˢ Icc xa xb := fun _ hp ↦ ⟨trivial, hp.2⟩
  obtain ⟨hW, hμ₁, hμ₂, hG⟩ := perturbation_linear_pde_diff hP hxab hα.continuous
    (satisfiesPerturbationPDEOn_mono hsub hΩ hm₁) (satisfiesPerturbationPDEOn_mono hsub hΩ hm₂)
  obtain ⟨K, -, E', hE'_d, hE'_b⟩ := linearHyperbolic_energy_hasDerivWithinAt hP hxab hW hμ₁ hμ₂ hG
    (r := fun _ ↦ 0) (s := fun _ ↦ P) (r' := fun _ ↦ 0) (s' := fun _ ↦ 0)
    (fun _ _ ↦ ⟨le_rfl, hP.le⟩) (fun _ _ ↦ ⟨hP.le, le_rfl⟩)
    (fun x _ ↦ hasDerivWithinAt_const x _ _) (fun x _ ↦ hasDerivWithinAt_const x _ _)
  have hE_z := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hE'_d (fun x hx ↦ by
    have hb := hE'_b x hx hP.le; dsimp only [invLam1, invLam2] at hb
    rw [show m₁ (P, x) = m₁ (0, x) by simpa using hm₁_per x hx 0,
      show m₂ (P, x) = m₂ (0, x) by simpa using hm₂_per x hx 0,
      show bgRiemannR a γ ρBar uBar α P = bgRiemannR a γ ρBar uBar α 0 by
        simpa using bgRiemannR_periodic hα a γ ρBar uBar 0,
      show bgRiemannS a γ ρBar uBar α P = bgRiemannS a γ ρBar uBar α 0 by
        simpa using bgRiemannS_periodic hα a γ ρBar uBar 0, sub_self, sub_zero] at hb
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hP.le fun _ _ ↦ sq_nonneg _))]) ⟨hxa, hxb⟩ (by
    rw [(intervalIntegral.integral_congr fun t _ ↦ by simp [hinit t]).trans
      intervalIntegral.integral_zero, mul_zero])
  intro t x hx
  let k : ℤ := Int.floor (t / P); let τ : ℝ := t - (k : ℝ) * P
  have hτ : τ ∈ Icc 0 P := ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))],
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]⟩
  have h1 := (hm₁_per x hx).zsmul k τ; have h2 := (hm₂_per x hx).zsmul k τ
  rw [show t = τ + k • P by simp [τ, zsmul_eq_mul], h1, h2]
  have hc : ContinuousOn (fun u ↦ ‖m₁ (u, x) - m₂ (u, x)‖ ^ 2) (Icc 0 P) :=
    (hW.continuousOn.norm.pow 2).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, hx⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_on_Icc_of_integral_eq_zero hP hc
    (fun _ _ ↦ sq_nonneg _) (by linarith [hE_z x hx]) τ hτ)))

/-- Uniqueness for the perturbation IBVP on `[0, T₁] × [0, L]`. -/
theorem ibvp_perturbation_unique_on_rect {a γ L ρBar uBar T₁ : ℝ}
    (hT₁ : 0 < T₁) (hL : 0 < L) {α : ℝ → ℝ} (hα : Continuous α)
    {m₁ m₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hm₁ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m₁)
    (hm₂ : SatisfiesPerturbationPDEOn a γ ρBar uBar α (rectStripDomain 0 T₁ L) m₂)
    (hbd : ∀ t ∈ Set.Icc 0 T₁, m₁ (t, 0) = m₂ (t, 0))
    (hinit : ∀ x ∈ Set.Icc 0 L, m₁ (0, x) = m₂ (0, x)) :
    ∀ p ∈ rectStripDomain 0 T₁ L, m₁ p = m₂ p := by
  obtain ⟨hW, hμ₁, hμ₂, hG⟩ := perturbation_linear_pde_diff hT₁ hL hα hm₁ hm₂
  exact fun p hp ↦ sub_eq_zero.mp (linearHyperbolic_zero_on_rect hT₁ hL hW hμ₁ hμ₂ hG
    (fun x hx ↦ ⟨(one_div_pos.mpr (hm₁.2.1 (T₁, x) ⟨⟨hT₁.le, le_rfl⟩, hx⟩).1).le,
      (one_div_pos.mpr (hm₁.2.1 (T₁, x) ⟨⟨hT₁.le, le_rfl⟩, hx⟩).2).le⟩)
    (fun t ht ↦ sub_eq_zero.mpr (hbd t ht)) (fun x hx ↦ sub_eq_zero.mpr (hinit x hx)) p hp)

/-- Local Euler-to-Riemann PDE conversion on `[ta, tb] × [0, L] ⊆ [0, ∞) × [0, L]` where `ρ > 0`. -/
private lemma riemann_pde_on_rect_of_euler {a γ L ρBar uBar ta tb : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hta : 0 ≤ ta) (htab : ta < tb)
    {α ρL uL : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (hsol : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ u)
    (hρ_pos : ∀ p ∈ rectStripDomain ta tb L, 0 < ρ p) :
    let R := rectStripDomain ta tb L
    let r := fun q ↦ riemannInvariantR a γ (ρ q) (u q)
    let s := fun q ↦ riemannInvariantS a γ (ρ q) (u q)
    ContDiffOn ℝ 1 r R ∧ ContDiffOn ℝ 1 s R ∧ ∀ p ∈ R,
      (partialT R r p + lambda1OfRiemann γ (r p) (s p) * partialX R r p =
        α p.1 * (r p + s p) / 2) ∧
      (partialT R s p + lambda2OfRiemann γ (r p) (s p) * partialX R s p =
        α p.1 * (r p + s p) / 2) := by
  let R := rectStripDomain ta tb L; let Ω := halfStripDomain L
  have hR := uniqueDiffOn_rectStripDomain htab hL
  have hsub : R ⊆ Ω := fun _ hp ↦ ⟨hta.trans hp.1.1, hp.2⟩
  obtain ⟨hρ0, hu0, -, hmass, hmom, -, -⟩ := hsol
  have hρ_cd := hρ0.mono hsub; have hu_cd := hu0.mono hsub
  have hc_cd : ContDiffOn ℝ 1 (fun q ↦ isenSoundSpeed a γ (ρ q)) R := by
    rw [show (fun q ↦ isenSoundSpeed a γ (ρ q)) = fun q ↦ Real.sqrt (a * γ) * (ρ q) ^ ((γ - 1) / 2)
      from funext fun q ↦ isenSoundSpeed_def a γ (ρ q)]
    exact contDiffOn_const.mul (hρ_cd.rpow_const_of_ne fun p hp ↦ (hρ_pos p hp).ne')
  have hr_eq : (fun q ↦ riemannInvariantR a γ (ρ q) (u q)) =
      fun q ↦ (1 / 2) * u q + (-(1 / (γ - 1))) * isenSoundSpeed a γ (ρ q) :=
    funext fun q ↦ by rw [riemannInvariantR_eq_half_sub]; ring
  have hs_eq : (fun q ↦ riemannInvariantS a γ (ρ q) (u q)) =
      fun q ↦ (1 / 2) * u q + (1 / (γ - 1)) * isenSoundSpeed a γ (ρ q) :=
    funext fun q ↦ riemannInvariantS_eq_half_add a γ (ρ q) (u q)
  refine ⟨by rw [hr_eq]; exact (contDiffOn_const.mul hu_cd).add (contDiffOn_const.mul hc_cd),
    by rw [hs_eq]; exact (contDiffOn_const.mul hu_cd).add (contDiffOn_const.mul hc_cd),
    fun p hp ↦ ?_⟩
  have hρd := hρ_cd.differentiableOn one_ne_zero p hp
  have hud := hu_cd.differentiableOn one_ne_zero p hp
  have hcd := hc_cd.differentiableOn one_ne_zero p hp
  have hρd0 := hρ0.differentiableOn one_ne_zero p (hsub hp)
  have hud0 := hu0.differentiableOn one_ne_zero p (hsub hp)
  have hρu0 : DifferentiableWithinAt ℝ (fun q ↦ ρ q * u q) Ω p := hρd0.mul hud0
  have hpd0 : DifferentiableWithinAt ℝ (fun q ↦ isenPressure a γ (ρ q)) Ω p :=
    (hasDerivAt_isenPressure (hρ_pos p hp)).differentiableAt.comp_differentiableWithinAt p hρd0
  have hu2d0 : DifferentiableWithinAt ℝ (fun q ↦ ρ q * u q ^ 2) Ω p :=
    hρd0.mul (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) Ω p from hud0.pow 2)
  have hm1 : partialT R ρ p + partialX R (fun q ↦ ρ q * u q) p = 0 := by
    rw [(partial_mono hsub hR hp hρd0).1, (partial_mono hsub hR hp hρu0).2]; exact hmass p (hsub hp)
  have hm2 : partialT R (fun q ↦ ρ q * u q) p +
      partialX R (fun q ↦ ρ q * u q ^ 2 + isenPressure a γ (ρ q)) p = α p.1 * ρ p * u p := by
    rw [(partial_mono hsub hR hp hρu0).1, (partial_mono hsub hR hp (show DifferentiableWithinAt ℝ
      (fun q ↦ ρ q * u q ^ 2 + isenPressure a γ (ρ q)) Ω p from hu2d0.add hpd0)).2]
    exact hmom p (hsub hp)
  rw [partialX_mul hR hp hρd hud] at hm1
  rw [partialT_mul hR hp hρd hud, partialX_add hR hp (hu2d0.mono hsub) (hpd0.mono hsub),
    partialX_mul hR hp hρd (show DifferentiableWithinAt ℝ (fun q ↦ u q ^ 2) R p from hud.pow 2),
    show (fun q ↦ u q ^ 2) = fun q ↦ u q * u q from funext fun q ↦ sq (u q),
    partialX_mul hR hp hud hud, partialX_comp_scalar hR hp (hasDerivAt_isenPressure (hρ_pos p hp))
      hρd, ← isenSoundSpeed_sq (mul_pos ha (by linarith)).le (hρ_pos p hp).le] at hm2
  have hcT := partialT_comp_scalar hR hp
    (hasDerivAt_isenSoundSpeed (C := a) (γ := γ) (hρ_pos p hp)) hρd
  have hcX := partialX_comp_scalar hR hp
    (hasDerivAt_isenSoundSpeed (C := a) (γ := γ) (hρ_pos p hp)) hρd
  have hlin : ∀ c : ℝ,
      partialT R (fun q ↦ (1 / 2) * u q + c * isenSoundSpeed a γ (ρ q)) p =
        (1 / 2) * partialT R u p + c * partialT R (fun q ↦ isenSoundSpeed a γ (ρ q)) p ∧
      partialX R (fun q ↦ (1 / 2) * u q + c * isenSoundSpeed a γ (ρ q)) p =
        (1 / 2) * partialX R u p + c * partialX R (fun q ↦ isenSoundSpeed a γ (ρ q)) p := fun c ↦
    ⟨by rw [partialT_add hR hp (hud.const_mul _) (hcd.const_mul _)]
        simpa only [smul_eq_mul] using congrArg₂ (· + ·)
          (partialT_const_smul hR hp (1 / 2 : ℝ) hud) (partialT_const_smul hR hp c hcd),
      by rw [partialX_add hR hp (hud.const_mul _) (hcd.const_mul _)]
         simpa only [smul_eq_mul] using congrArg₂ (· + ·)
          (partialX_const_smul hR hp (1 / 2 : ℝ) hud) (partialX_const_smul hR hp c hcd)⟩
  have hρne := (hρ_pos p hp).ne'; have hγne := (sub_pos.mpr hγ).ne'
  dsimp only
  rw [lambda1OfRiemann_riemannInvariant hγ.ne', eulerLambda1_def,
    lambda2OfRiemann_riemannInvariant hγ.ne', eulerLambda2_def,
    riemannInvariantR_add_riemannInvariantS]
  refine ⟨?_, ?_⟩
  · rw [hr_eq, (hlin _).1, (hlin _).2, hcT, hcX]; field_simp [hρne, hγne]
    linear_combination hm2 - (u p + isenSoundSpeed a γ (ρ p)) * hm1
  · rw [hs_eq, (hlin _).1, (hlin _).2, hcT, hcX]; field_simp [hρne, hγne]
    linear_combination hm2 - (u p - isenSoundSpeed a γ (ρ p)) * hm1

/-- Local uniqueness on `[T₀, T₀ + η] × [0, L]` when both solutions have positive density there
and `(ρ₁, u₁)` is supersonic. -/
private lemma euler_eq_on_local_rect {a γ L ρBar uBar T₀ η : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) (hT₀ : 0 ≤ T₀) (hη : 0 < η)
    {α ρL uL : ℝ → ℝ} (hα : Continuous α) {ρ₁ u₁ ρ₂ u₂ : ℝ × ℝ → ℝ}
    (hsol₁ : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ₁ u₁)
    (hsup₁ : ∀ p ∈ halfStripDomain L, 0 < ρ₁ p ∧ 0 < eulerLambda1 a γ (ρ₁ p) (u₁ p))
    (hsol₂ : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ₂ u₂)
    (hρ₂_pos : ∀ p ∈ rectStripDomain T₀ (T₀ + η) L, 0 < ρ₂ p)
    (hinit : ∀ x ∈ Icc 0 L, ρ₂ (T₀, x) = ρ₁ (T₀, x) ∧ u₂ (T₀, x) = u₁ (T₀, x)) :
    ∀ t ∈ Icc T₀ (T₀ + η), ∀ x ∈ Icc 0 L, ρ₂ (t, x) = ρ₁ (t, x) ∧ u₂ (t, x) = u₁ (t, x) := by
  let R := rectStripDomain T₀ (T₀ + η) L; have hT_lt : T₀ < T₀ + η := by linarith
  have hρ₁_pos : ∀ p ∈ R, 0 < ρ₁ p := fun p hp ↦ (hsup₁ p ⟨hT₀.trans hp.1.1, hp.2⟩).1
  obtain ⟨hr₁, hs₁, hpde₁⟩ := riemann_pde_on_rect_of_euler ha hγ hL hT₀ hT_lt hsol₁ hρ₁_pos
  obtain ⟨hr₂, hs₂, hpde₂⟩ := riemann_pde_on_rect_of_euler ha hγ hL hT₀ hT_lt hsol₂ hρ₂_pos
  let Ωs := Icc 0 L ×ˢ Icc T₀ (T₀ + η); let sw : ℝ × ℝ → ℝ × ℝ := Prod.swap
  have hR_ud := uniqueDiffOn_rectStripDomain hT_lt hL
  have hΩs_ud : UniqueDiffOn ℝ Ωs :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hL) (uniqueDiffOn_Icc hT_lt)
  have hsw_cd : ContDiff ℝ 1 sw := contDiff_snd.prodMk contDiff_fst
  have hsw_m : MapsTo sw Ωs R := fun _ hp ↦ ⟨hp.2, hp.1⟩
  let r₁ := fun q ↦ riemannInvariantR a γ (ρ₁ q) (u₁ q)
  let s₁ := fun q ↦ riemannInvariantS a γ (ρ₁ q) (u₁ q)
  let r₂ := fun q ↦ riemannInvariantR a γ (ρ₂ q) (u₂ q)
  let s₂ := fun q ↦ riemannInvariantS a γ (ρ₂ q) (u₂ q)
  let W : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ vec2OfComponents ((r₁ ∘ sw) q - (r₂ ∘ sw) q) ((s₁ ∘ sw) q - (s₂ ∘ sw) q)
  let μ₁ := fun q ↦ lambda1OfRiemann γ (r₁ (sw q)) (s₁ (sw q))
  let μ₂ := fun q ↦ lambda2OfRiemann γ (r₁ (sw q)) (s₁ (sw q))
  have hr₁s := hr₁.comp hsw_cd.contDiffOn hsw_m; have hs₁s := hs₁.comp hsw_cd.contDiffOn hsw_m
  have hW_cd : ContDiffOn ℝ 1 W Ωs := contDiffOn_vec2OfComponents
    (hr₁s.sub (hr₂.comp hsw_cd.contDiffOn hsw_m)) (hs₁s.sub (hs₂.comp hsw_cd.contDiffOn hsw_m))
  have hμ₁_cd : ContDiffOn ℝ 1 μ₁ Ωs := (contDiffOn_const.mul hr₁s).sub (contDiffOn_const.mul hs₁s)
  have hμ₂_cd : ContDiffOn ℝ 1 μ₂ Ωs := (contDiffOn_const.mul hr₁s).add (contDiffOn_const.mul hs₁s)
  have hsw_p : ∀ {g₁ g₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}, q ∈ Ωs →
      DifferentiableWithinAt ℝ g₁ R (sw q) → DifferentiableWithinAt ℝ g₂ R (sw q) →
      partialX Ωs (fun z ↦ (g₁ ∘ sw) z - (g₂ ∘ sw) z) q =
        partialT R g₁ (sw q) - partialT R g₂ (sw q) ∧
      partialT Ωs (fun z ↦ (g₁ ∘ sw) z - (g₂ ∘ sw) z) q =
        partialX R g₁ (sw q) - partialX R g₂ (sw q) := fun {g₁ g₂ q} hq hg₁ hg₂ ↦ by
    have hswd := (hsw_cd.differentiable one_ne_zero q).differentiableWithinAt (s := Ωs)
    have h1 : ∀ {g : ℝ × ℝ → ℝ}, DifferentiableWithinAt ℝ g R (sw q) →
        partialX Ωs (g ∘ sw) q = partialT R g (sw q) ∧
        partialT Ωs (g ∘ sw) q = partialX R g (sw q) := fun hg ↦ by
      have hcomp := hg.hasFDerivWithinAt.comp q
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).prodMk
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)).hasFDerivWithinAt hsw_m
      exact ⟨by simpa [partialT_def] using partialX_eq_of_hasFDerivWithinAt hΩs_ud hq hcomp,
        by simpa [partialX_def] using partialT_eq_of_hasFDerivWithinAt hΩs_ud hq hcomp⟩
    rw [partialX_sub hΩs_ud hq (hg₁.comp q hswd hsw_m) (hg₂.comp q hswd hsw_m),
      partialT_sub hΩs_ud hq (hg₁.comp q hswd hsw_m) (hg₂.comp q hswd hsw_m)]
    exact ⟨by rw [(h1 hg₁).1, (h1 hg₂).1], by rw [(h1 hg₁).2, (h1 hg₂).2]⟩
  obtain ⟨Bα, hBα_nn, hBα⟩ := exists_bound_on_rect (A := T₀) (B := T₀ + η) (C := 0) (D := L)
    (hα.comp continuous_fst).continuousOn
  obtain ⟨M_dx, hMdx_nn, hMdx⟩ := exists_bound_on_rect
    (ContinuousOn.sup (continuousOn_partials hR_ud hr₂).2.abs
      (continuousOn_partials hR_ud hs₂).2.abs)
  let cγ := |(γ + 1) / 2| + |(γ - 3) / 2| + |(3 - γ) / 2|; let C₀ := Bα / 2 + cγ * M_dx
  have hG : IsLinHypDiff Ωs W μ₁ μ₂ := by
    refine ⟨C₀, by positivity, fun q hq ↦ ?_⟩
    have hsq := hsw_m hq; have hWd := hW_cd.differentiableOn one_ne_zero q hq
    have hpr := hsw_p hq (hr₁.differentiableOn one_ne_zero _ hsq)
      (hr₂.differentiableOn one_ne_zero _ hsq)
    have hps := hsw_p hq (hs₁.differentiableOn one_ne_zero _ hsq)
      (hs₂.differentiableOn one_ne_zero _ hsq)
    have hW0 : W q 0 = r₁ (sw q) - r₂ (sw q) := vec2OfComponents_zero_apply _ _
    have hW1 : W q 1 = s₁ (sw q) - s₂ (sw q) := vec2OfComponents_one_apply _ _
    have hα_t : |α (sw q).1 * (W q 0 + W q 1) / 2| ≤ (Bα / 2) * (|W q 0| + |W q 1|) := by
      simp only [abs_div, abs_mul, abs_two]
      exact (div_le_div_of_nonneg_right (mul_le_mul (hBα _ hsq) (abs_add_le _ _) (abs_nonneg _)
        hBα_nn) zero_le_two).trans_eq (by ring)
    have hld := abs_lambda_diff_le γ (r₁ (sw q)) (s₁ (sw q)) (r₂ (sw q)) (s₂ (sw q))
    rw [← hW0, ← hW1] at hld
    have hcomb : ∀ {u dl dx : ℝ}, u = α (sw q).1 * (W q 0 + W q 1) / 2 + dl * dx →
        |dl| ≤ cγ * (|W q 0| + |W q 1|) → |dx| ≤ M_dx → |u| ≤ C₀ * (|W q 0| + |W q 1|) :=
      fun {u dl dx} hu hdl hdx ↦ by
        rw [hu]
        have h2 : |dl * dx| ≤ cγ * M_dx * (|W q 0| + |W q 1|) := by
          rw [abs_mul]; exact (mul_le_mul hdl hdx (abs_nonneg _) (by positivity)).trans_eq (by ring)
        exact (abs_add_le _ _).trans (by dsimp [C₀]; linarith)
    have hMp := (le_abs_self _).trans (hMdx _ hsq)
    refine ⟨hcomb (dl := lambda1OfRiemann γ (r₂ (sw q)) (s₂ (sw q)) - μ₁ q)
        (dx := partialX R r₂ (sw q)) (by
          rw [partialX_euclidean2_apply hΩs_ud hq hWd 0, partialT_euclidean2_apply hΩs_ud hq hWd 0,
            show (fun z ↦ W z 0) = fun z ↦ (r₁ ∘ sw) z - (r₂ ∘ sw) z by ext z; simp [W],
            hpr.1, hpr.2, hW0, hW1]
          have e1 := (hpde₁ (sw q) hsq).1; have e2 := (hpde₂ (sw q) hsq).1
          dsimp only [r₁, s₁, r₂, s₂, μ₁] at e1 e2 ⊢; linear_combination e1 - e2)
        hld.1 ((le_max_left _ _).trans hMp),
      hcomb (dl := lambda2OfRiemann γ (r₂ (sw q)) (s₂ (sw q)) - μ₂ q)
        (dx := partialX R s₂ (sw q)) (by
          rw [partialX_euclidean2_apply hΩs_ud hq hWd 1, partialT_euclidean2_apply hΩs_ud hq hWd 1,
            show (fun z ↦ W z 1) = fun z ↦ (s₁ ∘ sw) z - (s₂ ∘ sw) z by ext z; simp [W],
            hps.1, hps.2, hW0, hW1]
          have e1 := (hpde₁ (sw q) hsq).2; have e2 := (hpde₂ (sw q) hsq).2
          dsimp only [r₁, s₁, r₂, s₂, μ₂] at e1 e2 ⊢; linear_combination e1 - e2)
        hld.2 ((le_max_right _ _).trans hMp)⟩
  have hW_z := linearHyperbolic_zero_on_rect hL hT_lt hW_cd hμ₁_cd hμ₂_cd hG
    (fun t ht ↦ by
      have hsupL := hsup₁ (t, L) ⟨hT₀.trans ht.1, hL.le, le_rfl⟩
      exact ⟨(by dsimp [μ₁, sw, r₁, s₁]; rw [lambda1OfRiemann_riemannInvariant hγ.ne']
                 exact hsupL.2.le),
        (by dsimp [μ₂, sw, r₁, s₁]; rw [lambda2OfRiemann_riemannInvariant hγ.ne']
            exact (hsupL.2.trans (eulerLambda1_lt_eulerLambda2 ha (by linarith) hsupL.1 _)).le)⟩)
    (fun x hx ↦ by have heq := hinit x hx; simp [W, sw, r₁, s₁, r₂, s₂, heq.1, heq.2])
    (fun t ht ↦ by
      have b1 := hsol₁.2.2.2.2.2.2 t (hT₀.trans ht.1)
      have b2 := hsol₂.2.2.2.2.2.2 t (hT₀.trans ht.1)
      simp [W, sw, r₁, s₁, r₂, s₂, b1.1, b1.2, b2.1, b2.2])
  intro t ht x hx
  have hW0 := hW_z (x, t) ⟨hx, ht⟩
  have hr_eq : r₂ (t, x) = r₁ (t, x) := by
    have := congrArg (fun v ↦ v 0) hW0; simp [W, sw] at this; linarith
  have hs_eq : s₂ (t, x) = s₁ (t, x) := by
    have := congrArg (fun v ↦ v 1) hW0; simp [W, sw] at this; linarith
  exact ⟨by rw [← densityOfRiemann_riemannInvariant ha hγ (hρ₂_pos (t, x) ⟨ht, hx⟩).le (u₂ (t, x)),
      ← densityOfRiemann_riemannInvariant ha hγ (hρ₁_pos (t, x) ⟨ht, hx⟩).le (u₁ (t, x))]
            exact congrArg₂ (densityOfRiemann a γ) hr_eq hs_eq,
    by rw [← velocityOfRiemann_riemannInvariant a γ (ρ₂ (t, x)) (u₂ (t, x)),
      ← velocityOfRiemann_riemannInvariant a γ (ρ₁ (t, x)) (u₁ (t, x))]
       exact congrArg₂ velocityOfRiemann hr_eq hs_eq⟩

/-- **Unconditional global Euler IBVP uniqueness**: if `(ρ₁, u₁)` is a positive supersonic
classical solution of `SatisfiesNonhomogEulerIBVP` on `[0, ∞) × [0, L]`, then every other
classical solution `(ρ₂, u₂)` with the same data coincides with `(ρ₁, u₁)`. -/
theorem global_eulerIBVP_unique_of_supersonic_solution {a γ L ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hL : 0 < L) {α ρL uL : ℝ → ℝ} (hα : Continuous α)
    {ρ₁ u₁ ρ₂ u₂ : ℝ × ℝ → ℝ}
    (hsol₁ : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ₁ u₁)
    (hsup₁ : ∀ p ∈ halfStripDomain L, 0 < ρ₁ p ∧ 0 < eulerLambda1 a γ (ρ₁ p) (u₁ p))
    (hsol₂ : SatisfiesNonhomogEulerIBVP a γ L ρBar uBar α ρL uL ρ₂ u₂) :
    ∀ p ∈ halfStripDomain L, ρ₂ p = ρ₁ p ∧ u₂ p = u₁ p := by
  by_contra hnot; push Not at hnot; obtain ⟨p_bad, hp_bad, hne_bad⟩ := hnot
  let T_bad := p_bad.1
  let A : Set ℝ := {T ∈ Icc 0 T_bad |
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 L, ρ₂ (t, x) = ρ₁ (t, x) ∧ u₂ (t, x) = u₁ (t, x)}
  have hA_bdd : BddAbove A := ⟨T_bad, fun _ h ↦ h.1.2⟩
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hp_bad.1⟩, fun t ht x hx ↦ by
    rw [le_antisymm ht.2 ht.1]
    exact ⟨(hsol₂.2.2.2.2.2.1 x hx).1.trans (hsol₁.2.2.2.2.2.1 x hx).1.symm,
      (hsol₂.2.2.2.2.2.1 x hx).2.trans (hsol₁.2.2.2.2.2.1 x hx).2.symm⟩⟩
  let T₀ := sSup A; have hT₀_ge : 0 ≤ T₀ := le_csSup hA_bdd h0A
  have hT₀_le : T₀ ≤ T_bad := csSup_le ⟨0, h0A⟩ fun _ h ↦ h.1.2
  have hT₀_mem : T₀ ∈ A := ⟨⟨hT₀_ge, hT₀_le⟩, fun t ht x hx ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le hT₀_ge with hT₀0 | hT₀_pos
      · exact h0A.2 T₀ ⟨ht.1, by linarith⟩ x hx
      · have hlt_eq : ∀ τ ∈ Ico 0 T₀, ρ₂ (τ, x) = ρ₁ (τ, x) ∧ u₂ (τ, x) = u₁ (τ, x) := fun τ hτ ↦ by
          obtain ⟨T', hT'A, hτT'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hτ.2
          exact hT'A.2 τ ⟨hτ.1, hτT'.le⟩ x hx
        have hc_eq : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, ContinuousOn f₁ (halfStripDomain L) →
            ContinuousOn f₂ (halfStripDomain L) → (∀ τ ∈ Ico 0 T₀, f₂ (τ, x) = f₁ (τ, x)) →
            f₂ (T₀, x) = f₁ (T₀, x) := fun hf₁ hf₂ heq ↦ by
          have hmem : Ici (0 : ℝ) ∈ 𝓝[<] T₀ :=
            Filter.mem_of_superset (Ioo_mem_nhdsLT hT₀_pos) fun _ h ↦ h.1.le
          exact tendsto_nhds_unique
            (((hf₂.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hτ ↦ ⟨hτ, hx⟩) T₀ hT₀_ge).mono_of_mem_nhdsWithin hmem)
            ((((hf₁.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hτ ↦ ⟨hτ, hx⟩) T₀ hT₀_ge).mono_of_mem_nhdsWithin hmem).congr'
              (Filter.mem_of_superset (Ioo_mem_nhdsLT hT₀_pos)
                fun τ hτ ↦ (heq τ ⟨hτ.1.le, hτ.2⟩).symm))
        exact ⟨hc_eq hsol₁.1.continuousOn hsol₂.1.continuousOn fun τ hτ ↦ (hlt_eq τ hτ).1,
          hc_eq hsol₁.2.1.continuousOn hsol₂.2.1.continuousOn fun τ hτ ↦ (hlt_eq τ hτ).2⟩
    · obtain ⟨T', hT'A, htT'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hlt
      exact hT'A.2 t ⟨ht.1, htT'.le⟩ x hx⟩
  have hT₀_lt : T₀ < T_bad := lt_of_le_of_ne hT₀_le fun heq ↦ by
    have h := hT₀_mem.2 p_bad.1 ⟨hp_bad.1, heq.symm.le⟩ p_bad.2 hp_bad.2; exact hne_bad h.1 h.2
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩
    (hsol₂.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hT₀_ge, hx⟩)
  have hδ : 0 < ρ₂ (T₀, xm) := by
    rw [(hT₀_mem.2 T₀ ⟨hT₀_ge, le_rfl⟩ xm hxm).1]; exact (hsup₁ (T₀, xm) ⟨hT₀_ge, hxm⟩).1
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hsol₂.1.continuousOn.mono
      (fun _ hp ↦ ⟨hT₀_ge.trans hp.1.1, hp.2⟩ : rectStripDomain T₀ (T₀ + 1) L ⊆ halfStripDomain L)))
    (ρ₂ (T₀, xm) / 2) (half_pos hδ)
  let η := min 1 (η₀ / 2); have hη : 0 < η := lt_min zero_lt_one (half_pos hη₀_pos)
  have heq_R := euler_eq_on_local_rect ha hγ hL hT₀_ge hη hα hsol₁ hsup₁ hsol₂ (by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hcl := hη₀ (t, x) ⟨⟨ht.1, ht.2.trans (by linarith [min_le_left 1 (η₀ / 2)])⟩, hx⟩
      (T₀, x) ⟨⟨le_rfl, by linarith⟩, hx⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [min_le_right 1 (η₀ / 2), ht.2])
    rw [Real.dist_eq, abs_lt] at hcl; linarith [show ρ₂ (T₀, xm) ≤ ρ₂ (T₀, x) from hmin hx])
    (hT₀_mem.2 T₀ ⟨hT₀_ge, le_rfl⟩)
  have hT₁_mem : min T_bad (T₀ + η) ∈ A := ⟨⟨hT₀_ge.trans (le_min hT₀_le (by linarith)),
    min_le_left _ _⟩, fun t ht x hx ↦ (le_total t T₀).elim
      (fun hle ↦ hT₀_mem.2 t ⟨ht.1, hle⟩ x hx)
      (fun hge ↦ heq_R t ⟨hge, ht.2.trans (min_le_right _ _)⟩ x hx)⟩
  linarith [le_csSup hA_bdd hT₁_mem, lt_min hT₀_lt (by linarith : T₀ < T₀ + η)]

end UniquenessCorollaries

end Papers.arxiv_2207_09116

end
