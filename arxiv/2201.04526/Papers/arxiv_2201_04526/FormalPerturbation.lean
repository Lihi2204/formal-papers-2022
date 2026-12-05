module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2201_04526.FormalComposition
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Formal Perturbative Existence and Uniqueness

Formalizes Proposition 1 (, Section 1.1) of `arXiv:2201.04526v4`
(`project.tex`), together with concrete non-vacuity witnesses including proper open domains
`Y ≠ Set.univ`.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

section FormalExistence


/-- Recursive step producing the formal power series prefix `0, ..., n` from `f₀` and `F`. -/
private noncomputable def buildFormalPrefix {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f₀ : ℂ → (Fin N → ℂ)) :
    ℕ → ℕ → ℂ → (Fin N → ℂ)
  | 0 => fun k ↦ if k = 0 then f₀ else fun _ ↦ 0
  | n + 1 => fun k ↦
      if k ≤ n then buildFormalPrefix F f₀ n k
      else if k = n + 1 then
        fun x ↦
          (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).inverse
            (deriv (buildFormalPrefix F f₀ n n) x -
              formalComposeLower F (buildFormalPrefix F f₀ n) (n + 1) x)
      else fun _ ↦ 0

private theorem buildFormalPrefix_eq_of_le {N : ℕ}
    (F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)) (f₀ : ℂ → (Fin N → ℂ)) {m n k : ℕ}
    (hkm : k ≤ m) (hmn : m ≤ n) :
    buildFormalPrefix F f₀ n k = buildFormalPrefix F f₀ m k := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hkn : k ≤ n := hkm.trans hmn'
      simp only [buildFormalPrefix, ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
      exact ih hmn'

/-- **Formal Perturbative Existence and Uniqueness** (Proposition 1, ):
Let `X ⊆ ℂ` and `Y ⊆ ℂ^N` be open, let `F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)` be a sequence of
holomorphic maps on `X ×ˢ Y`, and let `(x₀, y₀)` be a regular point (`IsRegularPoint X Y F x₀ y₀`).
Then there exists `r > 0` with `Metric.ball x₀ r ⊆ X` such that on the open disc
`X₀ := Metric.ball x₀ r`:
1. There exists a formal perturbative solution `f` on `(X₀, Y)` with `f 0 x₀ = y₀` and
   invertible partial Jacobian `∂_y F_0(x, f 0 x)` for all `x ∈ X₀`;
2. Every formal perturbative solution `g` on `(X₀, Y)` with `g 0 x₀ = y₀` coincides with `f` at
   every order on `X₀`. -/
theorem formal_existence_and_uniqueness {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    (hX : IsOpen X) (hY : IsOpen Y) {x₀ : ℂ} {y₀ : Fin N → ℂ}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hF : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y))
    (hreg : IsRegularPoint X Y F x₀ y₀) :
    ∃ r > 0, Metric.ball x₀ r ⊆ X ∧
      ∃ f : ℕ → ℂ → (Fin N → ℂ),
        IsFormalSolution (Metric.ball x₀ r) Y F f ∧
        f 0 x₀ = y₀ ∧
        (∀ x ∈ Metric.ball x₀ r, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x)).IsInvertible) ∧
        (∀ g : ℕ → ℂ → (Fin N → ℂ),
          IsFormalSolution (Metric.ball x₀ r) Y F g → g 0 x₀ = y₀ →
            ∀ n, Set.EqOn (g n) (f n) (Metric.ball x₀ r)) := by
  obtain ⟨hx₀, hy₀, hF0_zero, hJ0_inv⟩ := hreg
  have hF0_ev : ∀ᶠ p in 𝓝 (x₀, y₀), DifferentiableAt ℂ (F 0) p := by
    filter_upwards [(hX.prod hY).mem_nhds ⟨hx₀, hy₀⟩] with p hp
    exact (hF 0).differentiableAt ((hX.prod hY).mem_nhds hp)
  have hJ0_eq :
      fderiv ℂ (F 0) (x₀, y₀) ∘L ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ) =
        fderiv ℂ (fun y ↦ F 0 (x₀, y)) y₀ := by
    have hdiff : DifferentiableAt ℂ (F 0) (x₀, y₀) :=
      (hF 0).differentiableAt ((hX.prod hY).mem_nhds ⟨hx₀, hy₀⟩)
    have hcomp : HasFDerivAt (fun y : Fin N → ℂ ↦ F 0 (x₀, y))
        ((fderiv ℂ (F 0) (x₀, y₀)).comp (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ))) y₀ := by
      simpa using hdiff.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
    exact hcomp.fderiv.symm
  have hinv_prod :
      (fderiv ℂ (F 0) (x₀, y₀) ∘L ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ)).IsInvertible := by
    rwa [hJ0_eq]
  obtain ⟨ψ, hψ_an, hψ0, hψ_sol, hψ_uniq⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt hF0_ev hinv_prod
  rw [hF0_zero] at hψ_an hψ0 hψ_sol hψ_uniq
  let f₀ : ℂ → (Fin N → ℂ) := fun x ↦ ψ (x, 0)
  have hmap0 : Tendsto (fun x : ℂ ↦ (x, (0 : Fin N → ℂ))) (𝓝 x₀) (𝓝 (x₀, (0 : Fin N → ℂ))) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hf₀_an : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℂ f₀ x := by
    filter_upwards [hmap0.eventually hψ_an] with x hx
    exact hx.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hf₀_sol : ∀ᶠ x in 𝓝 x₀, F 0 (x, f₀ x) = 0 := hmap0.eventually hψ_sol
  have hf₀_tendsto : Tendsto f₀ (𝓝 x₀) (𝓝 y₀) := by
    simpa [f₀, hψ0] using hf₀_an.self_of_nhds.continuousAt.tendsto
  have hf₀_mem_ev : ∀ᶠ x in 𝓝 x₀, f₀ x ∈ Y := hf₀_tendsto.eventually (hY.mem_nhds hy₀)
  have hJ_ev : ∀ᶠ x in 𝓝 x₀, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).IsInvertible := by
    have hF0_an : AnalyticAt ℂ (F 0) (x₀, y₀) :=
      (hF 0).analyticAt_of_finiteDimensional ((hX.prod hY).mem_nhds ⟨hx₀, hy₀⟩)
    have hpair : Tendsto (fun x : ℂ ↦ (x, f₀ x)) (𝓝 x₀) (𝓝 (x₀, y₀)) :=
      continuousAt_id.tendsto.prodMk_nhds hf₀_tendsto
    let post : ((ℂ × (Fin N → ℂ)) →L[ℂ] (Fin N → ℂ)) →L[ℂ]
        ((Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) :=
      (ContinuousLinearMap.compL ℂ (Fin N → ℂ) (ℂ × (Fin N → ℂ)) (Fin N → ℂ)).flip
        (ContinuousLinearMap.inr ℂ ℂ (Fin N → ℂ))
    have hinv_open :
        ∀ᶠ x in 𝓝 x₀, (post (fderiv ℂ (F 0) (x, f₀ x))).IsInvertible :=
      ((post.continuous.continuousAt.comp_of_eq
        hF0_an.fderiv.continuousAt rfl).tendsto.comp hpair).eventually
        (ContinuousLinearMap.IsInvertible.eventually_nhds hinv_prod)
    filter_upwards [hX.mem_nhds hx₀, hf₀_mem_ev, hinv_open] with x hx hfx hinvx
    have hdiff : DifferentiableAt ℂ (F 0) (x, f₀ x) :=
      (hF 0).differentiableAt ((hX.prod hY).mem_nhds ⟨hx, hfx⟩)
    have hcomp : HasFDerivAt (fun y : Fin N → ℂ ↦ F 0 (x, y))
        (post (fderiv ℂ (F 0) (x, f₀ x))) (f₀ x) := by
      simpa [post] using hdiff.hasFDerivAt.comp (f₀ x) (hasFDerivAt_prodMk_right x (f₀ x))
    rwa [hcomp.fderiv]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (show
      {x : ℂ | x ∈ X ∧ f₀ x ∈ Y ∧ AnalyticAt ℂ f₀ x ∧ F 0 (x, f₀ x) = 0 ∧
        (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).IsInvertible} ∈ 𝓝 x₀ by
    filter_upwards [hX.mem_nhds hx₀, hf₀_mem_ev, hf₀_an, hf₀_sol, hJ_ev] with
      x hx hfx han hsol hinvx
    exact ⟨hx, hfx, han, hsol, hinvx⟩)
  let X₀ : Set ℂ := Metric.ball x₀ r
  have hX₀_open : IsOpen X₀ := Metric.isOpen_ball
  have hsub : X₀ ⊆ X := fun x hx ↦ (hball hx).1
  have hf₀_mem : ∀ x ∈ X₀, f₀ x ∈ Y := fun x hx ↦ (hball hx).2.1
  have hf₀_anOn : AnalyticOnNhd ℂ f₀ X₀ := fun x hx ↦ (hball hx).2.2.1
  have hf₀_zero : ∀ x ∈ X₀, F 0 (x, f₀ x) = 0 := fun x hx ↦ (hball hx).2.2.2.1
  have hJ_inv : ∀ x ∈ X₀, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).IsInvertible :=
    fun x hx ↦ (hball hx).2.2.2.2
  have hJinv_diff :
      DifferentiableOn ℂ (fun x ↦ (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).inverse) X₀ := by
    have hJ_diff := differentiableOn_partialJacobian hX hX₀_open hY hsub (hF 0)
      hf₀_anOn.differentiableOn hf₀_mem
    intro x hx
    exact (DifferentiableAt.clm_inverse_of_completeSpace
      (hJ_diff.differentiableAt (hX₀_open.mem_nhds hx)) (hJ_inv x hx)).differentiableWithinAt
  let f : ℕ → ℂ → (Fin N → ℂ) := fun n ↦ buildFormalPrefix F f₀ n n
  have hf_prefix : ∀ n k, k ≤ n → buildFormalPrefix F f₀ n k = f k := fun n k hkn ↦
    buildFormalPrefix_eq_of_le F f₀ le_rfl hkn
  have hf0_eq : f 0 = f₀ := by simp [f, buildFormalPrefix]
  have hf_succ_eq : ∀ n, f (n + 1) = fun x ↦
      (fderiv ℂ (fun y ↦ F 0 (x, y)) (f₀ x)).inverse
        (deriv (f n) x - formalComposeLower F (buildFormalPrefix F f₀ n) (n + 1) x) := by
    intro n
    simp [f, buildFormalPrefix]
  have hf_diff : ∀ n, DifferentiableOn ℂ (f n) X₀ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact hf0_eq ▸ hf₀_anOn.differentiableOn
      | succ n =>
        have hderiv_diff : DifferentiableOn ℂ (deriv (f n)) X₀ := fun x hx ↦
          (((ih n (Nat.lt_succ_self n)).analyticOnNhd hX₀_open) x hx).deriv.differentiableAt
            |>.differentiableWithinAt
        have hlow_diff :
            DifferentiableOn ℂ (formalComposeLower F (buildFormalPrefix F f₀ n) (n + 1)) X₀ :=
          differentiableOn_formalComposeLower hX hX₀_open hY hsub hF
            (fun j hj ↦ by rw [hf_prefix n j hj]; exact ih j (Nat.lt_succ_of_le hj))
            (fun x hx ↦ by
              rw [congrFun (hf_prefix n 0 (Nat.zero_le n)) x, hf0_eq]
              exact hf₀_mem x hx)
        rw [hf_succ_eq n]
        intro x hx
        exact ((hJinv_diff.differentiableAt (hX₀_open.mem_nhds hx)).clm_apply
          ((hderiv_diff.differentiableAt (hX₀_open.mem_nhds hx)).sub
            (hlow_diff.differentiableAt (hX₀_open.mem_nhds hx)))).differentiableWithinAt
  have hf_sol : IsFormalSolution X₀ Y F f := by
    refine ⟨hX₀_open, hY, hf_diff, fun x hx ↦ hf0_eq.symm ▸ hf₀_mem x hx,
      fun x hx ↦ ⟨?_, fun n ↦ ?_⟩⟩
    · rw [formalComposeCoeff_zero, hf0_eq]
      exact hf₀_zero x hx
    · rw [formalComposeCoeff_succ_eq_fderiv_add hY hF f n (hsub hx) (hf0_eq.symm ▸ hf₀_mem x hx),
        hf0_eq]
      have hlow_eq :
          formalComposeLower F (buildFormalPrefix F f₀ n) (n + 1) x =
            formalComposeLower F f (n + 1) x :=
        formalComposeLower_congr_upto fun j hj ↦ congrFun (hf_prefix n j hj) x
      rw [congrFun (hf_succ_eq n) x, hlow_eq, (hJ_inv x hx).self_apply_inverse, sub_add_cancel]
  have hf_J_inv : ∀ x ∈ X₀, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x)).IsInvertible := by
    simpa [hf0_eq] using hJ_inv
  refine ⟨r, hr, hsub, f, hf_sol, by rw [hf0_eq]; exact hψ0, hf_J_inv, ?_⟩
  intro g hg hg0
  have hg0_eq_f0 : Set.EqOn (g 0) (f 0) X₀ := by
    have hg0_an : AnalyticOnNhd ℂ (g 0) X₀ := (hg.2.2.1 0).analyticOnNhd hX₀_open
    have hf0_an : AnalyticOnNhd ℂ (f 0) X₀ := hf0_eq ▸ hf₀_anOn
    have hmap :
        Tendsto (fun x : ℂ ↦ ((x, g 0 x), (0 : Fin N → ℂ))) (𝓝 x₀)
          (𝓝 ((x₀, y₀), (0 : Fin N → ℂ))) := by
      simpa [hg0] using ((continuousAt_id.prodMk
        (hg0_an x₀ (Metric.mem_ball_self hr)).continuousAt).prodMk continuousAt_const).tendsto
    have hev_g0 : g 0 =ᶠ[𝓝 x₀] f 0 := by
      filter_upwards [hX₀_open.mem_nhds (Metric.mem_ball_self hr), hmap.eventually hψ_uniq] with
        x hx hiff
      rw [hf0_eq]
      exact (hiff.mp (by simpa [formalComposeCoeff_zero] using (hg.2.2.2.2 x hx).1)).symm
    exact hg0_an.eqOn_of_preconnected_of_eventuallyEq hf0_an
      (convex_ball x₀ r).isPreconnected (Metric.mem_ball_self hr) hev_g0
  have hf_eq_g := IsFormalSolution.eqOn_of_eqOn_zero hsub hF hf_sol hg hf_J_inv hg0_eq_f0.symm
  exact fun n x hx ↦ (hf_eq_g n hx).symm

/-- **Asymptotic-system version of Proposition 1**:
Given a singularly perturbed holomorphic differential system `IsSingularlyPerturbedSystem X S Y
F_an F` and a regular point `IsRegularPoint X Y F x₀ y₀`, the locally uniform asymptotic
expansion coefficients `F` are uniquely determined by `F_an` on `X ×ˢ Y`, and there exists a
unique formal perturbative solution near `x₀` with `f 0 x₀ = y₀`. -/
theorem formal_existence_and_uniqueness_of_asymptotic {N : ℕ} {X S : Set ℂ} {Y : Set (Fin N → ℂ)}
    {x₀ : ℂ} {y₀ : Fin N → ℂ}
    {F_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {F : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hsys : IsSingularlyPerturbedSystem X S Y F_an F)
    (hreg : IsRegularPoint X Y F x₀ y₀) :
    (∀ G, HasLocallyUniformAsymptoticExpansion X S Y F_an G →
      ∀ k, ∀ x ∈ X, ∀ y ∈ Y, G k (x, y) = F k (x, y)) ∧
    ∃ r > 0, Metric.ball x₀ r ⊆ X ∧
      ∃ f : ℕ → ℂ → (Fin N → ℂ),
        IsFormalSolution (Metric.ball x₀ r) Y F f ∧
        f 0 x₀ = y₀ ∧
        (∀ x ∈ Metric.ball x₀ r, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x)).IsInvertible) ∧
        (∀ g : ℕ → ℂ → (Fin N → ℂ),
          IsFormalSolution (Metric.ball x₀ r) Y F g → g 0 x₀ = y₀ →
            ∀ n, Set.EqOn (g n) (f n) (Metric.ball x₀ r)) :=
  ⟨fun _ hG k x hx y hy ↦ (hsys.2.2.2.2.2.2.eqOn hsys.2.2.2.1 hG k x hx y hy).symm,
    formal_existence_and_uniqueness hsys.1 hsys.2.1 hsys.2.2.2.2.2.1 hreg⟩

end FormalExistence

section NonVacuityWitness

/-- The one-dimensional Euler model right-hand side `F_0(x, y) = y`, `F_1(x, y) = (1 + x)⁻¹`,
`F_{k+2}(x, y) = 0`, representing the singularly perturbed ODE `ℏ ∂_x f = f + ℏ (1 + x)⁻¹`. -/
noncomputable def eulerModelRHS : ℕ → ℂ × (Fin 1 → ℂ) → (Fin 1 → ℂ)
  | 0 => fun p _ ↦ p.2 0
  | 1 => fun p _ ↦ (1 + p.1)⁻¹
  | _ + 2 => fun _ _ ↦ 0

/-- Explicit formal power series solution of the Euler model: `f_0(x) = 0` and
`f_{n+1}(x) = (-1)^{n+1} n! (1 + x)^{-(n+1)}`. -/
noncomputable def eulerModelSol : ℕ → ℂ → (Fin 1 → ℂ)
  | 0 => fun _ _ ↦ 0
  | n + 1 => fun x _ ↦ (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) * ((1 + x) ^ (n + 1))⁻¹

@[simp, grind =]
theorem eulerModelRHS_zero (p : ℂ × (Fin 1 → ℂ)) : eulerModelRHS 0 p = fun _ ↦ p.2 0 := by
  rfl

@[simp, grind =]
theorem eulerModelRHS_one (p : ℂ × (Fin 1 → ℂ)) : eulerModelRHS 1 p = fun _ ↦ (1 + p.1)⁻¹ := by
  rfl

@[simp, grind =]
theorem eulerModelRHS_add_two (k : ℕ) (p : ℂ × (Fin 1 → ℂ)) :
    eulerModelRHS (k + 2) p = fun _ ↦ 0 := by
  rfl

@[simp, grind =]
theorem eulerModelSol_zero (x : ℂ) : eulerModelSol 0 x = fun _ ↦ 0 := by
  rfl

@[simp, grind =]
theorem eulerModelSol_succ (n : ℕ) (x : ℂ) :
    eulerModelSol (n + 1) x =
      fun _ ↦ (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) * ((1 + x) ^ (n + 1))⁻¹ := by
  rfl

private theorem zero_mem_closure_ball_diff_zero :
    (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1 \ {0}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  refine ⟨(δ : ℂ), ⟨?_, Complex.ofReal_ne_zero.mpr hδ_pos.ne'⟩, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_right _ _).trans_lt (by norm_num)
  · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- Non-vacuity witness for `formal_existence_and_uniqueness`: on `X = {x : ℂ | 1 + x ≠ 0}` and
`Y = Set.univ` at `(x₀, y₀) = (0, 0)`, the Euler model satisfies all hypotheses of Proposition 1
and `eulerModelSol` is its explicit formal perturbative solution. -/
theorem eulerModel_isFormalSolution :
    IsOpen {x : ℂ | 1 + x ≠ 0} ∧
    IsOpen (Set.univ : Set (Fin 1 → ℂ)) ∧
    (∀ k, DifferentiableOn ℂ (eulerModelRHS k) ({x : ℂ | 1 + x ≠ 0} ×ˢ Set.univ)) ∧
    IsRegularPoint {x : ℂ | 1 + x ≠ 0} Set.univ eulerModelRHS 0 0 ∧
    IsFormalSolution {x : ℂ | 1 + x ≠ 0} Set.univ eulerModelRHS eulerModelSol ∧
    eulerModelSol 0 0 = 0 := by
  let X : Set ℂ := {x : ℂ | 1 + x ≠ 0}
  have hX_open : IsOpen X := isOpen_ne.preimage (continuous_const.add continuous_id)
  have h0_mem : (0 : ℂ) ∈ X := by simp [X]
  have hF_diff : ∀ k, DifferentiableOn ℂ (eulerModelRHS k) (X ×ˢ Set.univ) := by
    intro k
    match k with
    | 0 =>
      have h : eulerModelRHS 0 = fun p : ℂ × (Fin 1 → ℂ) ↦ p.2 := by
        ext p i; simp [Subsingleton.elim i 0]
      exact h ▸ differentiableOn_snd
    | 1 =>
      refine differentiableOn_pi.mpr fun _ ↦ ?_
      exact ((differentiableOn_const (1 : ℂ)).add differentiableOn_fst).inv fun p hp ↦ hp.1
    | _ + 2 => exact differentiableOn_const 0
  have hF0_zero : eulerModelRHS 0 (0, 0) = 0 := by ext i; simp
  have hJ0_inv : (fderiv ℂ (fun y ↦ eulerModelRHS 0 (0, y)) 0).IsInvertible := by
    have hfun : (fun y : Fin 1 → ℂ ↦ eulerModelRHS 0 (0, y)) = id := by
      ext y i; simp [Subsingleton.elim i 0]
    rw [hfun, fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ), rfl⟩
  have hsol_diff : ∀ n, DifferentiableOn ℂ (eulerModelSol n) X := by
    intro n
    cases n with
    | zero => exact differentiableOn_const 0
    | succ n =>
      refine differentiableOn_pi.mpr fun _ ↦ ?_
      have hpow : DifferentiableOn ℂ (fun x : ℂ ↦ (1 + x) ^ (n + 1)) X :=
        ((differentiableOn_const (1 : ℂ)).add differentiableOn_id).pow (n + 1)
      exact (hpow.inv fun x hx ↦ pow_ne_zero (n + 1) hx).const_mul _
  have hcompose_succ : ∀ n : ℕ, ∀ x ∈ X,
      formalComposeCoeff eulerModelRHS eulerModelSol (n + 1) x =
        eulerModelSol (n + 1) x +
          if n = 0 then (fun _ : Fin 1 ↦ (1 + x)⁻¹) else (0 : Fin 1 → ℂ) := by
    intro n x hx
    rw [formalComposeCoeff_def, Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have h0term :
        (((n + 1).factorial : ℂ)⁻¹ •
            iteratedDeriv (n + 1)
              (fun h : ℂ ↦
                eulerModelRHS 0 (x, ∑ j ∈ Finset.range (n + 1 + 1), h ^ j • eulerModelSol j x)) 0) =
          eulerModelSol (n + 1) x := by
      have hfun :
          (fun h : ℂ ↦
              eulerModelRHS 0 (x, ∑ j ∈ Finset.range (n + 1 + 1), h ^ j • eulerModelSol j x)) =
            fun h : ℂ ↦ ∑ j ∈ Finset.range (n + 1 + 1), h ^ j • eulerModelSol j x := by
        ext h i; simp [Subsingleton.elim i 0]
      rw [hfun, iteratedDeriv_fun_sum fun j _ ↦
        ((analyticAt_id.pow j).smul analyticAt_const).contDiffAt.of_le le_top]
      have hterm : ∀ j ∈ Finset.range (n + 1 + 1),
          iteratedDeriv (n + 1) (fun h : ℂ ↦ h ^ j • eulerModelSol j x) 0 =
            if j = n + 1 then ((n + 1).factorial : ℂ) • eulerModelSol (n + 1) x else 0 := by
        intro j hj
        rw [iteratedDeriv_smul_const ((analyticAt_id.pow j).contDiffAt.of_le le_top),
          iteratedDeriv_pow]
        split_ifs with hjn
        · subst hjn
          rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
        · have hjlt : j < n + 1 := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjlt, Nat.cast_zero, zero_mul, zero_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1 + 1)) (n + 1),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))) h),
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))), one_smul]
    have hrest :
        (∑ k ∈ Finset.range (n + 1),
            ((n + 1 - (k + 1)).factorial : ℂ)⁻¹ •
              iteratedDeriv (n + 1 - (k + 1))
                (fun h : ℂ ↦
                  eulerModelRHS (k + 1)
                    (x, ∑ j ∈ Finset.range (n + 1 - (k + 1) + 1), h ^ j • eulerModelSol j x)) 0) =
          if n = 0 then (fun _ : Fin 1 ↦ (1 + x)⁻¹) else (0 : Fin 1 → ℂ) := by
      rw [Finset.sum_range_succ']
      have htail :
          (∑ k ∈ Finset.range n,
              ((n + 1 - (k + 1 + 1)).factorial : ℂ)⁻¹ •
                iteratedDeriv (n + 1 - (k + 1 + 1))
                  (fun h : ℂ ↦
                    eulerModelRHS (k + 1 + 1)
                      (x, ∑ j ∈ Finset.range (n + 1 - (k + 1 + 1) + 1), h ^ j • eulerModelSol j x))
                  0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hzero :
            (fun h : ℂ ↦
                eulerModelRHS (k + 1 + 1)
                  (x, ∑ j ∈ Finset.range (n + 1 - (k + 1 + 1) + 1), h ^ j • eulerModelSol j x)) =
              fun _ ↦ (0 : Fin 1 → ℂ) := by
          ext h i; simp [eulerModelRHS_add_two]
        rw [hzero, iteratedDeriv_const, ite_self, smul_zero]
      rw [htail, zero_add, show n + 1 - (0 + 1) = n by omega]
      have hconst :
          (fun h : ℂ ↦
              eulerModelRHS 1 (x, ∑ j ∈ Finset.range (n + 1), h ^ j • eulerModelSol j x)) =
            fun _ ↦ (fun _ : Fin 1 ↦ (1 + x)⁻¹) := by
        ext h i; simp
      rw [hconst, iteratedDeriv_const]
      cases n <;> simp
    rw [h0term, hrest, add_comm]
  have hsol : IsFormalSolution X Set.univ eulerModelRHS eulerModelSol := by
    refine ⟨hX_open, isOpen_univ, hsol_diff, fun _ _ ↦ trivial,
      fun x hx ↦ ⟨by rw [formalComposeCoeff_zero]; ext i; simp, fun n ↦ ?_⟩⟩
    rw [hcompose_succ n x hx]
    cases n with
    | zero =>
      rw [show eulerModelSol 0 = fun _ ↦ 0 from rfl, deriv_const]
      ext i; simp
    | succ n =>
      have hhd_coord :
          HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) * ((1 + z) ^ (n + 1))⁻¹)
            ((-1 : ℂ) ^ (n + 2) * ((n + 1).factorial : ℂ) * ((1 + x) ^ (n + 2))⁻¹) x := by
        have hadd : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 x := (hasDerivAt_id x).const_add (1 : ℂ)
        have h1 : HasDerivAt (fun z : ℂ ↦ (1 + z) ^ (n + 1))
            (((n + 1 : ℕ) : ℂ) * (1 + x) ^ n) x := by
          convert hadd.pow (n + 1) using 1
          simp
        have hmul := (h1.inv (pow_ne_zero (n + 1) hx)).const_mul
          ((-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ))
        convert hmul using 1
        simp only [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp [hx]
      have hhd : HasDerivAt (eulerModelSol (n + 1)) (eulerModelSol (n + 2) x) x := by
        have hpi : HasFDerivAt (eulerModelSol (n + 1))
            (ContinuousLinearMap.pi fun _ : Fin 1 ↦
              ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
                ((-1 : ℂ) ^ (n + 2) * ((n + 1).factorial : ℂ) * ((1 + x) ^ (n + 2))⁻¹)) x :=
          hasFDerivAt_pi.mpr fun _ ↦ hhd_coord.hasFDerivAt
        rw [hasDerivAt_iff_hasFDerivAt]
        convert hpi using 1
        ext v
        simp [eulerModelSol_succ]
      rw [hhd.deriv]
      simp
  exact ⟨hX_open, isOpen_univ, hF_diff, ⟨h0_mem, trivial, hF0_zero, hJ0_inv⟩, hsol, rfl⟩

/-- Non-vacuity witness for `formal_existence_and_uniqueness_of_asymptotic`: on
`X = {x : ℂ | 1 + x ≠ 0}`, `S = Metric.ball 0 1`, `Y = Set.univ` at `(x₀, y₀) = (0, 0)`, the
holomorphic map `F_an(x, ℏ, y) = y + ℏ (1 + x)⁻¹` defines a singularly perturbed system with
locally uniform asymptotic expansion `eulerModelRHS`, and its unique formal perturbative solution
agrees with `eulerModelSol` on `Metric.ball 0 r`. -/
theorem eulerModel_asymptotic_formalSolution :
    let X : Set ℂ := {x : ℂ | 1 + x ≠ 0}
    let S : Set ℂ := Metric.ball (0 : ℂ) 1
    let Y : Set (Fin 1 → ℂ) := Set.univ
    let F_an : ℂ × ℂ × (Fin 1 → ℂ) → Fin 1 → ℂ := fun p _ ↦ p.2.2 0 + p.2.1 * (1 + p.1)⁻¹
    IsSingularlyPerturbedSystem X S Y F_an eulerModelRHS ∧
    IsRegularPoint X Y eulerModelRHS 0 0 ∧
    (∀ G, HasLocallyUniformAsymptoticExpansion X S Y F_an G →
      ∀ k, ∀ x ∈ X, ∀ y ∈ Y, G k (x, y) = eulerModelRHS k (x, y)) ∧
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ X ∧
      ∃ f : ℕ → ℂ → (Fin 1 → ℂ),
        IsFormalSolution (Metric.ball (0 : ℂ) r) Y eulerModelRHS f ∧
        f 0 0 = 0 ∧
        (∀ x ∈ Metric.ball (0 : ℂ) r,
          (fderiv ℂ (fun y : Fin 1 → ℂ ↦ eulerModelRHS 0 (x, y)) (f 0 x)).IsInvertible) ∧
        (∀ g : ℕ → ℂ → (Fin 1 → ℂ),
          IsFormalSolution (Metric.ball (0 : ℂ) r) Y eulerModelRHS g → g 0 0 = 0 →
            ∀ n, Set.EqOn (g n) (f n) (Metric.ball (0 : ℂ) r)) ∧
        (∀ n, Set.EqOn (f n) (eulerModelSol n) (Metric.ball (0 : ℂ) r)) := by
  intro X S Y F_an
  obtain ⟨hX_open, hY_open, hF_diff, hreg, hsol, hsol0⟩ := eulerModel_isFormalSolution
  have hFan_diff : DifferentiableOn ℂ F_an (X ×ˢ (S ×ˢ Y)) := by
    refine differentiableOn_pi.mpr fun _ ↦ ?_
    have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 1 → ℂ) ↦ p.2.2 0) (X ×ˢ (S ×ˢ Y)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).differentiable.comp
        ((differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin 1 → ℂ)).comp
          (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ × (Fin 1 → ℂ))))).differentiableOn
    have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 1 → ℂ) ↦ p.2.1) (X ×ˢ (S ×ˢ Y)) :=
      (differentiable_fst.comp differentiable_snd).differentiableOn
    have h3 : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 1 → ℂ) ↦ (1 + p.1)⁻¹) (X ×ˢ (S ×ˢ Y)) :=
      ((differentiableOn_const (1 : ℂ)).add differentiableOn_fst).inv fun p hp ↦ hp.1
    exact h1.add (h2.mul h3)
  have hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an eulerModelRHS := by
    intro x₀ hx₀ y₀ _
    have h1x₀_pos : 0 < ‖1 + x₀‖ := norm_pos_iff.mpr hx₀
    let W_x : Set ℂ := Metric.ball x₀ (‖1 + x₀‖ / 2)
    let W_y : Set (Fin 1 → ℂ) := Metric.ball y₀ 1
    have hWx_sub : W_x ⊆ X := by
      intro x hx
      have hdist : ‖(1 + x₀) - (1 + x)‖ < ‖1 + x₀‖ / 2 := by
        simpa [W_x, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
      have hge : ‖1 + x₀‖ / 2 < ‖1 + x‖ := by
        have htri := norm_sub_norm_le (1 + x₀) (1 + x)
        linarith
      exact norm_pos_iff.mp (lt_trans (half_pos h1x₀_pos) hge)
    refine ⟨W_x, W_y, Metric.isOpen_ball, Metric.isOpen_ball, hWx_sub, subset_univ _,
      Metric.mem_ball_self (half_pos h1x₀_pos), Metric.mem_ball_self one_pos, fun n ↦ ?_⟩
    rcases n with _ | _ | m
    · refine ⟨‖y₀‖ + 1 + 2 / ‖1 + x₀‖, by positivity, 1, one_pos, fun x hx y hy h _ hh ↦ ?_⟩
      have hinv_le : ‖(1 + x)⁻¹‖ ≤ 2 / ‖1 + x₀‖ := by
        have hdist : ‖(1 + x₀) - (1 + x)‖ < ‖1 + x₀‖ / 2 := by
          simpa [W_x, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
        have hge : ‖1 + x₀‖ / 2 ≤ ‖1 + x‖ := by
          have htri := norm_sub_norm_le (1 + x₀) (1 + x)
          linarith
        rw [norm_inv, inv_eq_one_div]
        have hdiv : 1 / ‖1 + x‖ ≤ 1 / (‖1 + x₀‖ / 2) :=
          one_div_le_one_div_of_le (half_pos h1x₀_pos) hge
        simpa [one_div_div] using hdiv
      have hy_le : ‖y 0‖ ≤ ‖y₀‖ + 1 := by
        have hy_dist : ‖y - y₀‖ < 1 := by simpa [W_y, Metric.mem_ball, dist_eq_norm] using hy
        have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by
          have htri := norm_sub_norm_le y y₀
          linarith
        exact (norm_le_pi_norm y 0).trans hy_norm
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      rw [pi_norm_const]
      calc ‖y 0 + h * (1 + x)⁻¹‖
          ≤ ‖y 0‖ + ‖h * (1 + x)⁻¹‖ := norm_add_le _ _
        _ = ‖y 0‖ + ‖h‖ * ‖(1 + x)⁻¹‖ := by rw [norm_mul]
        _ ≤ (‖y₀‖ + 1) + 1 * (2 / ‖1 + x₀‖) := by
            exact add_le_add hy_le (mul_le_mul hh.le hinv_le (norm_nonneg _) zero_le_one)
        _ = ‖y₀‖ + 1 + 2 / ‖1 + x₀‖ := by ring
    · refine ⟨2 / ‖1 + x₀‖, by positivity, 1, one_pos, fun x hx y _ h _ _ ↦ ?_⟩
      have hinv_le : ‖(1 + x)⁻¹‖ ≤ 2 / ‖1 + x₀‖ := by
        have hdist : ‖(1 + x₀) - (1 + x)‖ < ‖1 + x₀‖ / 2 := by
          simpa [W_x, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
        have hge : ‖1 + x₀‖ / 2 ≤ ‖1 + x‖ := by
          have htri := norm_sub_norm_le (1 + x₀) (1 + x)
          linarith
        rw [norm_inv, inv_eq_one_div]
        have hdiv : 1 / ‖1 + x‖ ≤ 1 / (‖1 + x₀‖ / 2) :=
          one_div_le_one_div_of_le (half_pos h1x₀_pos) hge
        simpa [one_div_div] using hdiv
      simp only [Finset.sum_range_succ', Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, one_smul, pow_one]
      have hsub : (F_an (x, h, y) - eulerModelRHS 0 (x, y)) = fun _ : Fin 1 ↦ h * (1 + x)⁻¹ := by
        ext i; simp [F_an]
      rw [hsub, pi_norm_const, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg h)
    · refine ⟨1, one_pos, 1, one_pos, fun x _ y _ h _ _ ↦ ?_⟩
      have hzero : F_an (x, h, y) - ∑ k ∈ Finset.range (m + 2), h ^ k • eulerModelRHS k (x, y) =
          0 := by
        ext i
        simp [Finset.sum_range_succ', F_an]
        ring
      rw [hzero, norm_zero]
      positivity
  have hsys : IsSingularlyPerturbedSystem X S Y F_an eulerModelRHS :=
    ⟨hX_open, hY_open, Metric.isOpen_ball, zero_mem_closure_ball_diff_zero,
      hFan_diff, hF_diff, hAsymp⟩
  obtain ⟨huniq_coeff, r, hr, hr_sub, f, hf_sol, hf0, hf_J, huniq_sol⟩ :=
    formal_existence_and_uniqueness_of_asymptotic hsys hreg
  have hsol_ball : IsFormalSolution (Metric.ball (0 : ℂ) r) Y eulerModelRHS eulerModelSol :=
    hsol.mono Metric.isOpen_ball hr_sub
  have hf_eq_euler : ∀ n, Set.EqOn (f n) (eulerModelSol n) (Metric.ball (0 : ℂ) r) :=
    fun n ↦ (huniq_sol eulerModelSol hsol_ball hsol0 n).symm
  exact ⟨hsys, hreg, huniq_coeff, r, hr, hr_sub, f, hf_sol, hf0, hf_J, huniq_sol, hf_eq_euler⟩

/-- Non-vacuity witness with a proper open target domain `Y = {y : Fin 1 → ℂ | y 0 ≠ 0} ≠ Set.univ`:
for `F 0 (x, y) = fun _ ↦ (y 0)⁻¹ - (1 + x)` and `F (k + 1) = 0` at `(x₀, y₀) = (0, fun _ ↦ 1)`,
all hypotheses of Definition 1, Definition 3, and Proposition 1 hold on `(Set.univ, Metric.ball 0 1,
Y)` and yield a unique local formal perturbative solution valued in `Y`. -/
theorem properOpenDomain_asymptotic_formalSolution :
    let X : Set ℂ := Set.univ
    let S : Set ℂ := Metric.ball (0 : ℂ) 1
    let Y : Set (Fin 1 → ℂ) := {y : Fin 1 → ℂ | y 0 ≠ 0}
    let y₀ : Fin 1 → ℂ := fun _ ↦ 1
    let F_an : ℂ × ℂ × (Fin 1 → ℂ) → Fin 1 → ℂ := fun p _ ↦ (p.2.2 0)⁻¹ - (1 + p.1)
    let F : ℕ → ℂ × (Fin 1 → ℂ) → Fin 1 → ℂ := fun k p ↦
      match k with
      | 0 => fun _ ↦ (p.2 0)⁻¹ - (1 + p.1)
      | _ + 1 => 0
    Y ≠ Set.univ ∧
    IsSingularlyPerturbedSystem X S Y F_an F ∧
    IsRegularPoint X Y F 0 y₀ ∧
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ X ∧
      ∃ f : ℕ → ℂ → (Fin 1 → ℂ),
        IsFormalSolution (Metric.ball (0 : ℂ) r) Y F f ∧
        f 0 0 = y₀ ∧
        (∀ x ∈ Metric.ball (0 : ℂ) r, (fderiv ℂ (fun y ↦ F 0 (x, y)) (f 0 x)).IsInvertible) ∧
        (∀ g : ℕ → ℂ → (Fin 1 → ℂ),
          IsFormalSolution (Metric.ball (0 : ℂ) r) Y F g → g 0 0 = y₀ →
            ∀ n, Set.EqOn (g n) (f n) (Metric.ball (0 : ℂ) r)) := by
  intro X S Y y₀ F_an F
  have hY_ne : Y ≠ Set.univ := by
    intro h
    have h0 : (0 : Fin 1 → ℂ) ∈ Y := h.symm ▸ Set.mem_univ _
    exact h0 rfl
  have hY_open : IsOpen Y := isOpen_ne.preimage (continuous_apply 0)
  have hFan_diff : DifferentiableOn ℂ F_an (X ×ˢ (S ×ˢ Y)) := by
    refine differentiableOn_pi.mpr fun _ ↦ ?_
    have hy : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 1 → ℂ) ↦ p.2.2 0) (X ×ˢ (S ×ˢ Y)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).differentiable.comp
        ((differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin 1 → ℂ)).comp
          (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ × (Fin 1 → ℂ))))).differentiableOn
    exact (hy.inv fun p hp ↦ hp.2.2).sub ((differentiableOn_const (1 : ℂ)).add differentiableOn_fst)
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) (X ×ˢ Y) := by
    intro k
    cases k with
    | zero =>
      refine differentiableOn_pi.mpr fun _ ↦ ?_
      have hy : DifferentiableOn ℂ (fun p : ℂ × (Fin 1 → ℂ) ↦ p.2 0) (X ×ˢ Y) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ :=
          fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)).differentiable.comp
          differentiable_snd).differentiableOn
      exact (hy.inv fun p hp ↦ hp.2).sub ((differentiableOn_const (1 : ℂ)).add differentiableOn_fst)
    | succ k => exact differentiableOn_const 0
  have hAsymp : HasLocallyUniformAsymptoticExpansion X S Y F_an F := by
    intro x₀ _ y₁ hy₁
    have hy₁_pos : 0 < ‖y₁ 0‖ := norm_pos_iff.mpr hy₁
    let W_x : Set ℂ := Metric.ball x₀ 1
    let W_y : Set (Fin 1 → ℂ) := Metric.ball y₁ (‖y₁ 0‖ / 2)
    have hWy_sub : W_y ⊆ Y := by
      intro y hy
      have hdist : ‖y₁ 0 - y 0‖ < ‖y₁ 0‖ / 2 :=
        lt_of_le_of_lt (norm_le_pi_norm (y₁ - y) 0) (by
          simpa [W_y, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy)
      have hge : ‖y₁ 0‖ / 2 < ‖y 0‖ := by
        have htri := norm_sub_norm_le (y₁ 0) (y 0)
        linarith
      exact norm_pos_iff.mp (lt_trans (half_pos hy₁_pos) hge)
    refine ⟨W_x, W_y, Metric.isOpen_ball, Metric.isOpen_ball, subset_univ _, hWy_sub,
      Metric.mem_ball_self one_pos, Metric.mem_ball_self (half_pos hy₁_pos), fun n ↦ ?_⟩
    cases n with
    | zero =>
      refine ⟨2 / ‖y₁ 0‖ + ‖x₀‖ + 2, by positivity, 1, one_pos, fun x hx y hy _ _ _ ↦ ?_⟩
      have hinv_le : ‖(y 0)⁻¹‖ ≤ 2 / ‖y₁ 0‖ := by
        have hdist : ‖y₁ 0 - y 0‖ < ‖y₁ 0‖ / 2 :=
          lt_of_le_of_lt (norm_le_pi_norm (y₁ - y) 0) (by
            simpa [W_y, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy)
        have hge : ‖y₁ 0‖ / 2 ≤ ‖y 0‖ := by
          have htri := norm_sub_norm_le (y₁ 0) (y 0)
          linarith
        rw [norm_inv, inv_eq_one_div]
        have hdiv : 1 / ‖y 0‖ ≤ 1 / (‖y₁ 0‖ / 2) :=
          one_div_le_one_div_of_le (half_pos hy₁_pos) hge
        simpa [one_div_div] using hdiv
      have hx_le : ‖1 + x‖ ≤ ‖x₀‖ + 2 := by
        have hx_dist : ‖x - x₀‖ < 1 := by simpa [W_x, Metric.mem_ball, dist_eq_norm] using hx
        have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
          have htri := norm_sub_norm_le x x₀
          linarith
        calc ‖1 + x‖ ≤ ‖(1 : ℂ)‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 + (‖x₀‖ + 1) := by rw [norm_one]; linarith
          _ = ‖x₀‖ + 2 := by ring
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      rw [pi_norm_const]
      calc ‖(y 0)⁻¹ - (1 + x)‖ ≤ ‖(y 0)⁻¹‖ + ‖1 + x‖ := norm_sub_le _ _
        _ ≤ 2 / ‖y₁ 0‖ + (‖x₀‖ + 2) := add_le_add hinv_le hx_le
        _ = 2 / ‖y₁ 0‖ + ‖x₀‖ + 2 := by ring
    | succ m =>
      refine ⟨1, one_pos, 1, one_pos, fun x _ y _ h _ _ ↦ ?_⟩
      have hzero : F_an (x, h, y) - ∑ k ∈ Finset.range (m + 1), h ^ k • F k (x, y) = 0 := by
        rw [Finset.sum_range_succ']
        have htail : (∑ k ∈ Finset.range m, h ^ (k + 1) • F (k + 1) (x, y)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [F]
        rw [htail, zero_add, pow_zero, one_smul]
        ext i; simp [F_an, F]
      rw [hzero, norm_zero]
      positivity
  have hsys : IsSingularlyPerturbedSystem X S Y F_an F :=
    ⟨isOpen_univ, hY_open, Metric.isOpen_ball, zero_mem_closure_ball_diff_zero,
      hFan_diff, hF_diff, hAsymp⟩
  have hJ0_inv : (fderiv ℂ (fun y ↦ F 0 (0, y)) y₀).IsInvertible := by
    let p0 : (Fin 1 → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1)
    have hinv_deriv : HasFDerivAt (fun y : Fin 1 → ℂ ↦ (y 0)⁻¹ - (1 + (0 : ℂ))) (-p0) y₀ := by
      have hinv := (hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)).comp_hasFDerivAt y₀ p0.hasFDerivAt
      convert hinv.sub (hasFDerivAt_const (1 + (0 : ℂ)) y₀) using 1
      · ext y; simp [p0]
      · ext v; simp
    have hpi : HasFDerivAt (fun y : Fin 1 → ℂ ↦ F 0 (0, y))
        (-ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) y₀ := by
      convert hasFDerivAt_pi.mpr fun _ : Fin 1 ↦ hinv_deriv using 1
      ext v i
      simp [p0, Subsingleton.elim i 0]
    rw [hpi.fderiv]
    refine ⟨{ toFun := fun v ↦ -v
              invFun := fun v ↦ -v
              left_inv := neg_neg
              right_inv := neg_neg
              map_add' := neg_add
              map_smul' := fun c v ↦ by simp
              continuous_toFun := continuous_neg
              continuous_invFun := continuous_neg }, ?_⟩
    ext v i
    simp
  have hreg : IsRegularPoint X Y F 0 y₀ :=
    ⟨trivial, one_ne_zero, by ext i; simp [F, y₀], hJ0_inv⟩
  exact ⟨hY_ne, hsys, hreg, (formal_existence_and_uniqueness_of_asymptotic hsys hreg).2⟩

end NonVacuityWitness

end Papers.arxiv_2201_04526
