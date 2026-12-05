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

public import Papers.arxiv_2201_12945.InvariantManifold

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Planar Manifold Specialization and Invariant-Manifold Lipschitz Regularity

Planar hyperbolic manifold specialization (Example 3.1) and sharp Lipschitz regularity of the
canonical linearization `conjH` along the stable and unstable invariant manifolds and along
globally bounded trajectories for Weijie Lu, Manuel Pinto, and Y-H Xia, *"Higher regularity of
homeomorphisms in the Hartman-Grobman theorem and a conjecture on its sharpness"*
(`arXiv:2201.12945v1`).

## Main declarations

* `Papers.arxiv_2201_12945.example_2_0_planar_manifold`: planar hyperbolic manifold
  specialization for `x' = diag(-1, 1) x + f(x)` (Example 3.1).
* `Papers.arxiv_2201_12945.conjH_unstable_component_lipschitz_on_stable`,
  `Papers.arxiv_2201_12945.conjH_stable_component_lipschitz_on_unstable`,
  `Papers.arxiv_2201_12945.conjH_lipschitz_on_globally_bounded_orbits`: Lipschitz regularity of
  `conjH` along the stable and unstable invariant manifolds and on globally bounded trajectories
  (repaired Step 1-1 of Theorem 2.11).

## Source correspondence

* Source: `main.tex` (`arXiv:2201.12945v1`).
* Example 3.1: `example_2_0_planar_manifold`.
* Theorem 2.11 (Step 1-1):
  `conjH_unstable_component_lipschitz_on_stable`,
  `conjH_stable_component_lipschitz_on_unstable`,
  `conjH_lipschitz_on_globally_bounded_orbits`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology NNReal

namespace Papers.arxiv_2201_12945

section PlanarExample

/-- **Planar hyperbolic manifold specialization** (Example 3.1): for
`x' = diag(-1, 1) x + f(x)` on `ℝ²` (`K = 1, α = 1`) with `f(0) = 0`, `‖f(x)‖ ≤ μ`, and
`‖f(x) - f(y)‖ ≤ r ‖x - y‖` where `0 ≤ r` and `2 * r < 1`, there exist `0 < ε < 1 - 2 * r` and
`c₁ = 1 / (1 - 2 * r / (1 - ε)) > 0` such that:
1. the equilibrium `0` is a global solution (`solX ... t 0 0 = 0`);
2. every `ξ₁` with `ODE.projStableFinTwoOp ξ₁ = ξ₁` uniquely determines a forward-bounded
   solution on `[0, ∞)`, and any two forward-bounded solutions `x, x_bar` satisfy
   `‖x t - x_bar t‖ ≤ c₁ * Real.exp (-ε * t) * ‖ODE.projStableFinTwoOp (x 0 - x_bar 0)‖` for all
   `t ≥ 0`;
3. every `ξ₂` with `(1 - ODE.projStableFinTwoOp) ξ₂ = ξ₂` uniquely determines a backward-bounded
   solution on `(-∞, 0]`, and any two backward-bounded solutions `x, x_bar` satisfy
   `‖x t - x_bar t‖ ≤ c₁ * Real.exp (ε * t) * ‖(1 - ODE.projStableFinTwoOp) (x 0 - x_bar 0)‖` for
   all `t ≤ 0`. -/
theorem example_2_0_planar_manifold
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {μ r : ℝ}
    (hf_cont : Continuous f) (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hr_lt : 2 * r < 1)
    (hf₀ : f 0 = 0)
    (hf_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ μ)
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖f x - f y‖ ≤ r * ‖x - y‖) :
    ∃ ε c₁ : ℝ,
      0 < ε ∧ ε < 1 - 2 * r ∧ 0 < c₁ ∧ c₁ = 1 / (1 - 2 * r / (1 - ε)) ∧
      (∀ t : ℝ, solX (fun _ ↦ ODE.diagNegOneOneOp) (fun _ ↦ f) (fun _ ↦ r) t 0 0 = 0) ∧
      (∀ ξ₁ : EuclideanSpace ℝ (Fin 2), ODE.projStableFinTwoOp ξ₁ = ξ₁ →
        ∃! x₀ : EuclideanSpace ℝ (Fin 2),
          ODE.projStableFinTwoOp x₀ = ξ₁ ∧
          ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ),
            ‖solX (fun _ ↦ ODE.diagNegOneOneOp) (fun _ ↦ f) (fun _ ↦ r) t 0 x₀‖ ≤ M) ∧
      (∀ x x_bar : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt x (ODE.diagNegOneOneOp (x t) + f (x t)) t) →
        HasDerivWithinAt x (ODE.diagNegOneOneOp (x 0) + f (x 0)) (Ici 0) 0 →
        (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖x t‖ ≤ M) →
        (∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt x_bar (ODE.diagNegOneOneOp (x_bar t) + f (x_bar t)) t) →
        HasDerivWithinAt x_bar (ODE.diagNegOneOneOp (x_bar 0) + f (x_bar 0)) (Ici 0) 0 →
        (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖x_bar t‖ ≤ M) →
        ∀ t ∈ Ici (0 : ℝ),
          ‖x t - x_bar t‖ ≤
            c₁ * Real.exp (-ε * t) * ‖ODE.projStableFinTwoOp (x 0 - x_bar 0)‖) ∧
      (∀ ξ₂ : EuclideanSpace ℝ (Fin 2), (1 - ODE.projStableFinTwoOp) ξ₂ = ξ₂ →
        ∃! x₀ : EuclideanSpace ℝ (Fin 2),
          (1 - ODE.projStableFinTwoOp) x₀ = ξ₂ ∧
          ∃ M : ℝ, ∀ t ∈ Iic (0 : ℝ),
            ‖solX (fun _ ↦ ODE.diagNegOneOneOp) (fun _ ↦ f) (fun _ ↦ r) t 0 x₀‖ ≤ M) ∧
      (∀ x x_bar : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ∈ Iio (0 : ℝ),
          HasDerivAt x (ODE.diagNegOneOneOp (x t) + f (x t)) t) →
        HasDerivWithinAt x (ODE.diagNegOneOneOp (x 0) + f (x 0)) (Iic 0) 0 →
        (∃ M : ℝ, ∀ t ∈ Iic (0 : ℝ), ‖x t‖ ≤ M) →
        (∀ t ∈ Iio (0 : ℝ),
          HasDerivAt x_bar (ODE.diagNegOneOneOp (x_bar t) + f (x_bar t)) t) →
        HasDerivWithinAt x_bar (ODE.diagNegOneOneOp (x_bar 0) + f (x_bar 0)) (Iic 0) 0 →
        (∃ M : ℝ, ∀ t ∈ Iic (0 : ℝ), ‖x_bar t‖ ≤ M) →
        ∀ t ∈ Iic (0 : ℝ),
          ‖x t - x_bar t‖ ≤
            c₁ * Real.exp (ε * t) * ‖(1 - ODE.projStableFinTwoOp) (x 0 - x_bar 0)‖) := by
  let A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ODE.diagNegOneOneOp
  let P : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ODE.projStableFinTwoOp
  have h_int_exp (a c : ℝ) (ha : 0 < a) (t : ℝ) :
      Integrable (fun s : ℝ ↦ Real.exp (-a * |t - s|) * c) :=
    (((TauCeti.integrable_exp_neg_mul_abs ha).comp_sub_left t).congr
      (.of_forall fun s ↦ by dsimp only; rw [neg_mul])).mul_const c
  have hf_uncurry : Continuous (Function.uncurry fun _ : ℝ ↦ f) := hf_cont.comp continuous_snd
  have hP : IsGlobalPerturbation A P (fun _ ↦ f) (fun _ ↦ r) (fun _ ↦ μ) 1 1 (2 * r) (2 * μ) :=
    ⟨continuous_const, ODE.diagNegOneOne_hasUniformExpDichotomy, hf_uncurry,
      locallyIntegrable_const r, fun _ ↦ hr, fun _ ↦ hμ, fun _ x y ↦ hf_lip x y,
      fun _ x ↦ hf_bdd x, h_int_exp 1 μ one_pos,
      fun t ↦ by rw [ODE.expKernelOp_const one_pos μ t]; linarith,
      fun t ↦ by rw [ODE.expKernelOp_const one_pos r t]; linarith,
      by norm_num; exact hr_lt⟩
  let ε : ℝ := (1 - 2 * r) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < 1 - 2 * r := by dsimp only [ε]; linarith
  let α₁ : ℝ := 1 - ε
  have hα₁ : 0 < α₁ := by dsimp only [α₁, ε]; linarith
  let θ_tilde : ℝ := 2 * r / (1 - ε)
  have hθ_tilde_lt : θ_tilde < (1 : ℝ)⁻¹ := by
    rw [inv_one]; dsimp only [θ_tilde]; rw [div_lt_one (by linarith)]; linarith
  let c₁ : ℝ := 1 / (1 - 2 * r / (1 - ε))
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]; refine div_pos one_pos ?_
    have h1 : θ_tilde < 1 := by simpa only [inv_one] using hθ_tilde_lt
    dsimp only [θ_tilde] at h1; linarith
  have hsol_deriv (x₁ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      HasDerivAt (fun s ↦ solX A (fun _ ↦ f) (fun _ ↦ r) s 0 x₁)
        (A t (solX A (fun _ ↦ f) (fun _ ↦ r) t 0 x₁) +
          f (solX A (fun _ ↦ f) (fun _ ↦ r) t 0 x₁)) t :=
    ODE.hasDerivAt_nonautSemilinearSol continuous_const hf_uncurry
      (locallyIntegrable_const r) (fun _ ↦ hr) (fun _ x y ↦ hf_lip x y) 0 x₁ t
  have hsol0 (x₁ : EuclideanSpace ℝ (Fin 2)) :
      solX A (fun _ ↦ f) (fun _ ↦ r) 0 0 x₁ = x₁ :=
    ODE.nonautSemilinearSol_init A (fun _ ↦ f) (fun _ ↦ r) 0 x₁
  have hc1_eq : 1 / (1 - 1 * θ_tilde) = c₁ := by dsimp only [c₁, θ_tilde]; ring
  refine ⟨ε, c₁, hε_pos, hε_lt, hc₁_pos, rfl, fun t ↦ ?_, fun ξ₁ hξ₁ ↦ ?_, ?_, fun ξ₂ hξ₂ ↦ ?_, ?_⟩
  · rw [solX_def]
    exact (ODE.eq_nonautSemilinearSol_of_hasDerivAt
      (x := fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      continuous_const hf_uncurry (locallyIntegrable_const r) (fun _ ↦ hr)
      (fun _ x y ↦ hf_lip x y) rfl
      (fun s ↦ by simpa only [map_zero, hf₀, add_zero] using
        hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))) t).symm
  · obtain ⟨x₀, hx₀_P, hx₀_bdd, _, hx₀_uniq⟩ :=
      lemma_3_10_stable_manifold hP (h_int_exp 1 r one_pos) 0 ξ₁ hξ₁
    refine ⟨x₀, ⟨hx₀_P, hx₀_bdd⟩, fun x₁ ⟨hx₁_P, hx₁_bdd⟩ ↦ ?_⟩
    have h0 := hx₀_uniq (fun t ↦ solX A (fun _ ↦ f) (fun _ ↦ r) t 0 x₁)
      (fun t _ ↦ hsol_deriv x₁ t) (hsol_deriv x₁ 0).hasDerivWithinAt hx₁_bdd
      (by rw [hsol0]; exact hx₁_P) 0 self_mem_Ici
    rwa [hsol0, hsol0] at h0
  · intro x x_bar hx_oi hx_w hx_bdd hx_bar_oi hx_bar_w hx_bar_bdd t ht
    have hdec := lemma_3_10_stable_decay hP hα₁ hε_pos.le (by dsimp only [α₁]; ring)
      (h_int_exp α₁ r hα₁) (fun t ↦ by rw [ODE.expKernelOp_const hα₁ r t]) hθ_tilde_lt
      hx_oi hx_w hx_bdd hx_bar_oi hx_bar_w hx_bar_bdd t ht
    rw [hc1_eq, sub_zero] at hdec; exact hdec.trans_eq (by ring)
  · obtain ⟨x₀, hx₀_Q, hx₀_bdd, _, hx₀_uniq⟩ :=
      lemma_3_10_unstable_manifold hP (h_int_exp 1 r one_pos) 0 ξ₂ hξ₂
    refine ⟨x₀, ⟨hx₀_Q, hx₀_bdd⟩, fun x₁ ⟨hx₁_Q, hx₁_bdd⟩ ↦ ?_⟩
    have h0 := hx₀_uniq (fun t ↦ solX A (fun _ ↦ f) (fun _ ↦ r) t 0 x₁)
      (fun t _ ↦ hsol_deriv x₁ t) (hsol_deriv x₁ 0).hasDerivWithinAt hx₁_bdd
      (by rw [hsol0]; exact hx₁_Q) 0 self_mem_Iic
    rwa [hsol0, hsol0] at h0
  · intro x x_bar hx_io hx_w hx_bdd hx_bar_io hx_bar_w hx_bar_bdd t ht
    have hdec := lemma_3_10_unstable_decay hP hα₁ hε_pos.le (by dsimp only [α₁]; ring)
      (h_int_exp α₁ r hα₁) (fun t ↦ by rw [ODE.expKernelOp_const hα₁ r t]) hθ_tilde_lt
      hx_io hx_w hx_bdd hx_bar_io hx_bar_w hx_bar_bdd t ht
    rw [hc1_eq, sub_zero] at hdec; exact hdec.trans_eq (by ring)

end PlanarExample

section ManifoldRegularity

private lemma nonautGreenOp_split_half {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} {μ : ℝ → ℝ} {K α : ℝ}
    (hA : Continuous A) (hD : ODE.HasUniformExpDichotomy A P K α)
    (hφ : Continuous φ) (hφ_le : ∀ s : ℝ, ‖φ s‖ ≤ μ s) (t : ℝ)
    (hμ_int : Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * μ s)) :
    ODE.nonautGreenOp A P φ t =
      (∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (φ s)) -
        ∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (φ s) := by
  have hint_all := ODE.integrable_nonautGreenKernel_apply hA hD hφ hφ_le t
    (by simpa only [zero_mul, add_zero] using hμ_int)
  rw [ODE.nonautGreenOp_def, ← setIntegral_univ, ← Iic_union_Ioi (a := t),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn,
    setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by rw [ODE.nonautGreenKernel_of_le A P hs],
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [ODE.nonautGreenKernel_of_lt A P hs, neg_apply],
    integral_neg, sub_eq_add_neg]

private lemma one_sub_proj_dispH_eq {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 - P t) (dispH A P f r t t x) =
      ∫ s in Ioi t, (TauCeti.linearPropagator A t s * (1 - P s)) (f s (solX A f r s t x)) := by
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, hf_bdd, hμ_int, _, _, _⟩
  have hφ_c : Continuous fun s ↦ f s (solX A f r s t x) := hf_cont.comp (continuous_id.prodMk
    (ODE.continuous_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x))
  rw [dispH_def, nonautGreenOp_split_half hA hD hφ_c (fun s ↦ hf_bdd s _) t (hμ_int t),
    map_neg, map_sub,
    clm_integral_eq_zero_of_mul_eq_zero
      (integrableOn_prop_proj_Iic hA hD hφ_c (fun s ↦ hf_bdd s _) t (hμ_int t))
      (one_sub_proj_mul_prop_proj_eq_zero hD t),
    clm_integral_eq_self_of_mul_eq measurableSet_Ioi
      (integrableOn_prop_one_sub_Ioi hA hD hφ_c (fun s ↦ hf_bdd s _) t (hμ_int t))
      (one_sub_proj_mul_prop_one_sub_eq hD t),
    zero_sub, neg_neg]

private lemma proj_dispH_eq {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P t (dispH A P f r t t x) =
      -∫ s in Iic t, (TauCeti.linearPropagator A t s * P s) (f s (solX A f r s t x)) := by
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, hf_bdd, hμ_int, _, _, _⟩
  have hφ_c : Continuous fun s ↦ f s (solX A f r s t x) := hf_cont.comp (continuous_id.prodMk
    (ODE.continuous_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x))
  rw [dispH_def, nonautGreenOp_split_half hA hD hφ_c (fun s ↦ hf_bdd s _) t (hμ_int t),
    map_neg, map_sub,
    clm_integral_eq_self_of_mul_eq measurableSet_Iic
      (integrableOn_prop_proj_Iic hA hD hφ_c (fun s ↦ hf_bdd s _) t (hμ_int t))
      (proj_mul_prop_proj_eq hD t),
    clm_integral_eq_zero_of_mul_eq_zero
      (integrableOn_prop_one_sub_Ioi hA hD hφ_c (fun s ↦ hf_bdd s _) t (hμ_int t))
      (proj_mul_prop_one_sub_eq_zero hD t),
    sub_zero]

private lemma conjH_component_lip_aux {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ α₁ α₂ θ_tilde : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int_α₁ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    (hθ_tilde : ∀ t : ℝ, ODE.expKernelOp α₁ r t ≤ θ_tilde)
    (hθ_tilde_lt : θ_tilde < K⁻¹)
    {t : ℝ} {x x_bar : EuclideanSpace ℝ (Fin n)}
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ₁ : ‖Q₁‖ ≤ K) (hQ₂ : ‖Q₂‖ ≤ K)
    (L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {S : Set ℝ} (hS : MeasurableSet S)
    (hdisp_eq : ‖Q₁ (dispH A P f r t t x - dispH A P f r t t x_bar)‖ =
      ‖(∫ s in S, L s (f s (solX A f r s t x))) - ∫ s in S, L s (f s (solX A f r s t x_bar))‖)
    (hL_int : ∀ z : ℝ → EuclideanSpace ℝ (Fin n), Continuous z →
      IntegrableOn (fun s ↦ L s (f s (z s))) S)
    (hL_bound : ∀ s ∈ S, ‖L s‖ ≤ K * Real.exp (-α * |t - s|))
    (hdec : ∀ s ∈ S, ‖solX A f r s t x - solX A f r s t x_bar‖ ≤
      (K / (1 - K * θ_tilde)) * ‖Q₂ (x - x_bar)‖ * Real.exp (-α₂ * |t - s|))
    (hexp : ∀ s ∈ S,
      Real.exp (-α * |t - s|) * Real.exp (-α₂ * |t - s|) ≤ Real.exp (-α₁ * |t - s|)) :
    ‖Q₁ (dispH A P f r t t x - dispH A P f r t t x_bar)‖ ≤
        (K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖Q₂ (x - x_bar)‖ ∧
      ‖Q₁ (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
        (K + K ^ 3 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖ ∧
      (‖Q₁‖ ≤ 1 → ‖Q₂‖ ≤ 1 →
        ‖Q₁ (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
          (1 + K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖) := by
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, _, _, _, _, _⟩
  have h1mKθ : 0 < 1 - K * θ_tilde := by
    have : K * θ_tilde < 1 :=
      (mul_lt_mul_of_pos_left hθ_tilde_lt hD.K_pos).trans_eq (mul_inv_cancel₀ hD.K_pos.ne')
    linarith
  have hθ_nn : 0 ≤ θ_tilde :=
    (ODE.expKernelOp_nonneg (Eventually.of_forall hr₀) 0).trans (hθ_tilde 0)
  have hcoeff : 0 ≤ K ^ 2 * θ_tilde / (1 - K * θ_tilde) := by positivity
  have h₁ := hL_int _ (ODE.continuous_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x)
  have h₂ := hL_int _ (ODE.continuous_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x_bar)
  let C₀ : ℝ := (K ^ 2 / (1 - K * θ_tilde)) * ‖Q₂ (x - x_bar)‖
  have hC₀ : 0 ≤ C₀ := by positivity
  have hdisp_bound :
      ‖Q₁ (dispH A P f r t t x - dispH A P f r t t x_bar)‖ ≤
        (K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖Q₂ (x - x_bar)‖ := by
    rw [hdisp_eq]; simp only [solX_def]; rw [setIntegral_clm_sub hS h₁ h₂]
    have hnorm_int : IntegrableOn
        (fun s ↦ ‖L s (f s (ODE.nonautSemilinearSol A f r s t x) -
          f s (ODE.nonautSemilinearSol A f r s t x_bar))‖) S :=
      ((h₁.sub h₂).norm).congr (.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; rw [map_sub])
    refine ((norm_integral_le_integral_norm _).trans (setIntegral_mono_ae_restrict hnorm_int
      ((hr_int_α₁ t).const_mul C₀).integrableOn
      (ae_restrict_of_forall_mem (μ := volume) hS fun s hs ↦ ?_))).trans ?_
    · have hs1 : ‖L s (f s (ODE.nonautSemilinearSol A f r s t x) -
          f s (ODE.nonautSemilinearSol A f r s t x_bar))‖ ≤
          K * Real.exp (-α * |t - s|) * (r s * ‖solX A f r s t x - solX A f r s t x_bar‖) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hL_bound s hs) (hf_lip s _ _) (norm_nonneg _)
            (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))
      exact (hs1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdec s hs) (hr₀ s))
        (mul_nonneg hD.K_pos.le (Real.exp_nonneg _)))).trans_eq (by dsimp only [C₀]; ring) |>.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hexp s hs) (hr₀ s)) hC₀)
    · rw [integral_const_mul]
      have h_int_le : C₀ * ∫ s : ℝ, Real.exp (-α₁ * |t - s|) * r s ≤
          K ^ 2 * θ_tilde / (1 - K * θ_tilde) * ‖Q₂ (x - x_bar)‖ := by
        rw [← ODE.expKernelOp_def]
        exact (mul_le_mul_of_nonneg_left (hθ_tilde t) hC₀).trans_eq (by dsimp only [C₀]; ring)
      exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral (hr_int_α₁ t)
        (.of_forall fun s ↦ mul_nonneg (Real.exp_nonneg _) (hr₀ s))) hC₀).trans h_int_le
  have hstep_op : ‖Q₁ (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
      ‖Q₁‖ * ‖x - x_bar‖ + (K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * (‖Q₂‖ * ‖x - x_bar‖) := by
    rw [conjH_def, conjH_def, show (x + dispH A P f r t t x) - (x_bar + dispH A P f r t t x_bar) =
      (x - x_bar) + (dispH A P f r t t x - dispH A P f r t t x_bar) by abel, map_add]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      (hdisp_bound.trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hcoeff)))
  have hbnd {a b : ℝ} (ha : ‖Q₁‖ ≤ a) (hb : ‖Q₂‖ ≤ b) :
      ‖Q₁ (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
        (a + b * (K ^ 2 * θ_tilde / (1 - K * θ_tilde))) * ‖x - x_bar‖ :=
    (hstep_op.trans (add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hcoeff))).trans_eq
      (by ring)
  exact ⟨hdisp_bound, (hbnd hQ₁ hQ₂).trans_eq (by ring),
    fun h1 h2 ↦ (hbnd h1 h2).trans_eq (by ring)⟩

/-- **Lipschitz regularity of the unstable component of `conjH` along the stable manifold**
(repaired Step 1-1 of Theorem 2.11): for any `x, x_bar` whose forward
trajectories `s ↦ solX A f r s t x` and `s ↦ solX A f r s t x_bar` are bounded on `[t, ∞)`:
1. `‖(1 - P t) (dispH A P f r t t x - dispH A P f r t t x_bar)‖ ≤`
   `(K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖P t (x - x_bar)‖`;
2. `‖(1 - P t) (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤`
   `(K + K ^ 3 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖`;
3. whenever `‖P t‖ ≤ 1` and `‖1 - P t‖ ≤ 1` (in particular whenever `K ≤ 1`),
   `‖(1 - P t) (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤`
   `(1 + K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖`. -/
theorem conjH_unstable_component_lipschitz_on_stable {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ α₁ α₂ θ_tilde : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hr_int_α₁ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    (hθ_tilde : ∀ t : ℝ, ODE.expKernelOp α₁ r t ≤ θ_tilde)
    (hθ_tilde_lt : θ_tilde < K⁻¹)
    {t : ℝ} {x x_bar : EuclideanSpace ℝ (Fin n)}
    (hx_fwd : ∃ M : ℝ, ∀ s ∈ Ici t, ‖solX A f r s t x‖ ≤ M)
    (hx_bar_fwd : ∃ M : ℝ, ∀ s ∈ Ici t, ‖solX A f r s t x_bar‖ ≤ M) :
    ‖(1 - P t) (dispH A P f r t t x - dispH A P f r t t x_bar)‖ ≤
        (K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖P t (x - x_bar)‖ ∧
      ‖(1 - P t) (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
        (K + K ^ 3 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖ ∧
      (‖P t‖ ≤ 1 → ‖1 - P t‖ ≤ 1 →
        ‖(1 - P t) (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
          (1 + K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖) := by
  have hP_copy := hP
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, hf_bdd, hμ_int, _, _, _⟩
  have hdec := lemma_3_10_stable_decay hP_copy hα₁ hα₂ hα hr_int_α₁ hθ_tilde hθ_tilde_lt
    (fun s _ ↦ ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x s)
    (ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x t).hasDerivWithinAt hx_fwd
    (fun s _ ↦ ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x_bar s)
    (ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x_bar t).hasDerivWithinAt
    hx_bar_fwd
  obtain ⟨h1, h2, h3⟩ := conjH_component_lip_aux (α := α) (α₁ := α₁) (α₂ := α₂)
    hP_copy hr_int_α₁ hθ_tilde hθ_tilde_lt (1 - P t) (P t)
    (one_sub_proj_norm_le_K hA hD t) (proj_norm_le_K hA hD t)
    (fun s ↦ TauCeti.linearPropagator A t s * (1 - P s)) measurableSet_Ioi
    (by
      rw [map_sub]
      exact congrArg norm (congrArg₂ (· - ·) (one_sub_proj_dispH_eq hP_copy t x)
        (one_sub_proj_dispH_eq hP_copy t x_bar)))
    (fun z hz ↦ integrableOn_prop_one_sub_Ioi hA hD
      (hf_cont.comp (continuous_id.prodMk hz)) (fun s ↦ hf_bdd s _) t (hμ_int t))
    (fun s hs ↦ norm_prop_one_sub_op_le hD (le_of_lt hs))
    (fun s hs ↦ by
      have hd := hdec s (le_of_lt hs)
      have hx0 := ODE.nonautSemilinearSol_init A f r t x
      have hxb0 := ODE.nonautSemilinearSol_init A f r t x_bar
      rw [hx0, hxb0] at hd
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hs)), neg_sub]; simpa only [solX_def] using hd)
    (fun s hs ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hs)), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr (le_of_lt hs)]))
  exact ⟨h1, h2, fun hP1 h1mP1 ↦ h3 h1mP1 hP1⟩

/-- **Lipschitz regularity of the stable component of `conjH` along the unstable manifold**
(repaired Step 1-1 of Theorem 2.11): for any `x, x_bar` whose backward
trajectories `s ↦ solX A f r s t x` and `s ↦ solX A f r s t x_bar` are bounded on `(-∞, t]`:
1. `‖P t (dispH A P f r t t x - dispH A P f r t t x_bar)‖ ≤`
   `(K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖(1 - P t) (x - x_bar)‖`;
2. `‖P t (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤`
   `(K + K ^ 3 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖`;
3. whenever `‖P t‖ ≤ 1` and `‖1 - P t‖ ≤ 1` (in particular whenever `K ≤ 1`),
   `‖P t (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤`
   `(1 + K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖`. -/
theorem conjH_stable_component_lipschitz_on_unstable {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ α₁ α₂ θ_tilde : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hα : α = α₁ + α₂)
    (hr_int_α₁ : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α₁ * |t - s|) * r s))
    (hθ_tilde : ∀ t : ℝ, ODE.expKernelOp α₁ r t ≤ θ_tilde)
    (hθ_tilde_lt : θ_tilde < K⁻¹)
    {t : ℝ} {x x_bar : EuclideanSpace ℝ (Fin n)}
    (hx_bwd : ∃ M : ℝ, ∀ s ∈ Iic t, ‖solX A f r s t x‖ ≤ M)
    (hx_bar_bwd : ∃ M : ℝ, ∀ s ∈ Iic t, ‖solX A f r s t x_bar‖ ≤ M) :
    ‖P t (dispH A P f r t t x - dispH A P f r t t x_bar)‖ ≤
        (K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖(1 - P t) (x - x_bar)‖ ∧
      ‖P t (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
        (K + K ^ 3 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖ ∧
      (‖P t‖ ≤ 1 → ‖1 - P t‖ ≤ 1 →
        ‖P t (conjH A P f r t x - conjH A P f r t x_bar)‖ ≤
          (1 + K ^ 2 * θ_tilde / (1 - K * θ_tilde)) * ‖x - x_bar‖) := by
  have hP_copy := hP
  rcases hP with ⟨hA, hD, hf_cont, hr_loc, hr₀, _, hf_lip, hf_bdd, hμ_int, _, _, _⟩
  have hdec := lemma_3_10_unstable_decay hP_copy hα₁ hα₂ hα hr_int_α₁ hθ_tilde hθ_tilde_lt
    (fun s _ ↦ ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x s)
    (ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x t).hasDerivWithinAt hx_bwd
    (fun s _ ↦ ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x_bar s)
    (ODE.hasDerivAt_nonautSemilinearSol hA hf_cont hr_loc hr₀ hf_lip t x_bar t).hasDerivWithinAt
    hx_bar_bwd
  exact conjH_component_lip_aux (α := α) (α₁ := α₁) (α₂ := α₂)
    hP_copy hr_int_α₁ hθ_tilde hθ_tilde_lt (P t) (1 - P t)
    (proj_norm_le_K hA hD t) (one_sub_proj_norm_le_K hA hD t)
    (fun s ↦ TauCeti.linearPropagator A t s * P s) measurableSet_Iic
    (by rw [map_sub, proj_dispH_eq hP_copy t x, proj_dispH_eq hP_copy t x_bar,
      neg_sub_neg, norm_sub_rev])
    (fun z hz ↦ integrableOn_prop_proj_Iic hA hD
      (hf_cont.comp (continuous_id.prodMk hz)) (fun s ↦ hf_bdd s _) t (hμ_int t))
    (fun s hs ↦ norm_prop_proj_op_le hD hs)
    (fun s hs ↦ by
      have hd := hdec s hs
      rw [ODE.nonautSemilinearSol_init, ODE.nonautSemilinearSol_init] at hd
      rw [abs_of_nonneg (sub_nonneg.mpr hs)]
      simpa only [solX_def, show α₂ * (s - t) = -α₂ * (t - s) by ring] using hd)
    (fun s hs ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr hs), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hs]))

/-- **Uniqueness and Lipschitz estimate of `conjH` along globally bounded trajectories**
(Theorem 2.11): for any two globally bounded solutions
`x, x_bar` of `z'(s) = A(s) z(s) + f(s, z(s))` on `ℝ`, `x(t) = x_bar(t)` for all `t : ℝ` and
hence `‖conjH A P f r t (x t) - conjH A P f r t (x_bar t)‖ ≤ C * ‖x t - x_bar t‖` for every
`C : ℝ` and `t : ℝ`. -/
theorem conjH_lipschitz_on_globally_bounded_orbits {n : ℕ}
    {A P : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r μ : ℝ → ℝ} {K α θ M_μ : ℝ}
    (hP : IsGlobalPerturbation A P f r μ K α θ M_μ)
    (hr_int : ∀ t : ℝ, Integrable (fun s : ℝ ↦ Real.exp (-α * |t - s|) * r s))
    {x x_bar : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (A t (x t) + f t (x t)) t)
    (hx_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖x t‖ ≤ M)
    (hx_bar_deriv : ∀ t : ℝ, HasDerivAt x_bar (A t (x_bar t) + f t (x_bar t)) t)
    (hx_bar_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖x_bar t‖ ≤ M) (t : ℝ) :
    x t = x_bar t ∧
      ∀ C : ℝ, ‖conjH A P f r t (x t) - conjH A P f r t (x_bar t)‖ ≤ C * ‖x t - x_bar t‖ := by
  rcases hP with ⟨hA, hD, hf_cont, _, hr₀, _, hf_lip, hf_bdd, hμ_int, hM_μ, hθ, hθ_lt⟩
  obtain ⟨M₁, hM₁⟩ := hx_bdd; obtain ⟨M₂, hM₂⟩ := hx_bar_bdd
  have hx_c : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  have hx_bar_c : Continuous x_bar :=
    continuous_iff_continuousAt.mpr fun s ↦ (hx_bar_deriv s).continuousAt
  have hμ_int0 (u : ℝ) : Integrable (fun s : ℝ ↦ Real.exp (-α * |u - s| + 0 * |s|) * μ s) := by
    simpa only [zero_mul, add_zero] using hμ_int u
  have hμ_bdd0 (u : ℝ) : (∫ s : ℝ, Real.exp (-α * |u - s| + 0 * |s|) * μ s) ≤ M_μ := by
    have h1 := hM_μ u; rw [ODE.expKernelOp_def] at h1; simpa only [zero_mul, add_zero] using h1
  have hx_green := ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd hA hD
    (hf_cont.comp (continuous_id.prodMk hx_c)) (fun s ↦ hf_bdd s _) hμ_int0 hμ_bdd0
    hx_deriv ⟨M₁, hM₁⟩
  have hx_bar_green := ODE.eq_nonautGreenOp_of_hasDerivAt_of_bdd hA hD
    (hf_cont.comp (continuous_id.prodMk hx_bar_c)) (fun s ↦ hf_bdd s _) hμ_int0 hμ_bdd0
    hx_bar_deriv ⟨M₂, hM₂⟩
  have hstep : ∀ B : ℝ, (∀ s : ℝ, ‖x s - x_bar s‖ ≤ B) →
      ∀ s : ℝ, ‖x s - x_bar s‖ ≤ (K * θ) * B := by
    intro B hB s
    rw [hx_green s, hx_bar_green s, ← ODE.nonautGreenOp_sub
      (ODE.integrable_nonautGreenKernel_apply hA hD (hf_cont.comp (continuous_id.prodMk hx_c))
        (fun u ↦ hf_bdd u _) s (hμ_int0 s))
      (ODE.integrable_nonautGreenKernel_apply hA hD (hf_cont.comp (continuous_id.prodMk hx_bar_c))
        (fun u ↦ hf_bdd u _) s (hμ_int0 s))]
    refine (ODE.norm_nonautGreenOp_le hA hD ((hf_cont.comp (continuous_id.prodMk hx_c)).sub
        (hf_cont.comp (continuous_id.prodMk hx_bar_c)))
      (fun u ↦ (hf_lip u _ _).trans (mul_le_mul_of_nonneg_left (hB u) (hr₀ u)))
      (((hr_int s).mul_const B).congr
        (.of_forall fun u ↦ by dsimp only; rw [zero_mul, add_zero, mul_assoc]))).trans ?_
    have hint_eq : (∫ u : ℝ, Real.exp (-α * |s - u| + 0 * |u|) * (r u * B)) =
        ODE.expKernelOp α r s * B := by
      rw [ODE.expKernelOp_def, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [zero_mul, add_zero, mul_assoc])
    rw [hint_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ s) hD.K_pos.le)
      ((norm_nonneg (x 0 - x_bar 0)).trans (hB 0))
  have hpow (k : ℕ) : ∀ s : ℝ, ‖x s - x_bar s‖ ≤ (K * θ) ^ k * (M₁ + M₂) := by
    induction k with
    | zero =>
      intro s; rw [pow_zero, one_mul]; exact (norm_sub_le _ _).trans (add_le_add (hM₁ s) (hM₂ s))
    | succ k ih => intro s; rw [pow_succ', mul_assoc]; exact hstep _ ih s
  have htend : Tendsto (fun k : ℕ ↦ (K * θ) ^ k * (M₁ + M₂)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hD.K_pos.le ((ODE.expKernelOp_nonneg (Eventually.of_forall hr₀) 0).trans (hθ 0)))
      ((mul_lt_mul_of_pos_left hθ_lt hD.K_pos).trans_eq (mul_inv_cancel₀ hD.K_pos.ne'))).mul_const
      (M₁ + M₂)
  have hxt_eq : x t = x_bar t :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto' htend fun k ↦ hpow k t)
      (norm_nonneg _)))
  exact ⟨hxt_eq, fun C ↦ by rw [hxt_eq, sub_self, sub_self, norm_zero, mul_zero]⟩

end ManifoldRegularity

end Papers.arxiv_2201_12945
