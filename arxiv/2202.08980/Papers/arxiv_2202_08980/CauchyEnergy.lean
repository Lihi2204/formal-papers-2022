module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Szilárd Csaba, "On the strong
   convergence of the trajectories of a Tikhonov regularized second order dynamical system with
   asymptotically vanishing damping", arXiv:2202.08980 (v1), https://arxiv.org/abs/2202.08980, DOI:
   https://doi.org/10.1016/j.jde.2023.03.014. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_08980.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Cauchy Energy Dissipation, Phase-Space Formulation, and Uniqueness

This module formalizes the mechanical-plus-regularized energy functional $W(t)$ (`cauchyEnergy`),
its dissipation identity and compact-interval velocity/position bounds, the first-order Hamiltonian
phase-space formulation `\eqref{DynSys-2}` (`hamiltonianField`), and global uniqueness on
`[t₀, ∞)` from Appendix A.1 of `arXiv:2202.08980v1`.

## Main declarations

* `Papers.arxiv_2202_08980.cauchyEnergy`: mechanical-plus-regularized energy
  $W(t, x, v) = \frac{1}{2}\|v\|^2 + g(x) + \frac{a}{2 t^p}\|x\|^2$, dissipation identity
  `hasDerivWithinAt_cauchyEnergy`, antitonicity `antitoneOn_cauchyEnergy_Icc`, and compact-interval
  velocity/position bounds `norm_vel_le_of_cauchyEnergy_Icc` and `norm_pos_le_of_cauchyEnergy_Icc`.
* `Papers.arxiv_2202_08980.hamiltonianField`: first-order phase-space vector field on `H × H`
  for `\eqref{DynSys-2}`, together with `contDiffOn_two_and_ode_Icc_iff_exists_hamiltonian` and
  `isTikhonovDynSysSolution_iff_exists_hamiltonian_Ici`.
* `Papers.arxiv_2202_08980.eqOn_of_isTikhonovDynSysSolution`: global uniqueness on `[t₀, ∞)` of
  positions and velocities when `∇ g` is Lipschitz on bounded sets and `0 < t₀`.

## Source correspondence

* Cauchy-problem energy $W(t)$ and dissipation identity (`arXiv:2202.08980v1`, Appendix A.1,
  `strconv1.tex` L928–936): `cauchyEnergy`, `hasDerivWithinAt_cauchyEnergy`,
  `antitoneOn_cauchyEnergy_Icc`.
* First-order Hamiltonian system `\eqref{DynSys-2}` and uniqueness (`strconv1.tex` L917–927):
  `hamiltonianField`, `isTikhonovDynSysSolution_iff_exists_hamiltonian_Ici`,
  `eqOn_of_isTikhonovDynSysSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_08980

open Filter InnerProductSpace Metric Set
open scoped Gradient NNReal Topology

/-! ### Cauchy-problem energy `W(t)`, dissipation, and a priori bounds -/

section CauchyEnergyBasic

variable {H : Type*} [NormedAddCommGroup H]

/-- Mechanical-plus-regularized energy functional
$W(t, x, v) = \frac{1}{2}\|v\|^2 + g(x) + \frac{a}{2 t^p}\|x\|^2$ for the Cauchy problem. -/
noncomputable def cauchyEnergy (g : H → ℝ) (a p t : ℝ) (x v : H) : ℝ :=
  (1 / 2) * ‖v‖ ^ 2 + g x + a / (2 * t ^ p) * ‖x‖ ^ 2

theorem cauchyEnergy_def (g : H → ℝ) (a p t : ℝ) :
    cauchyEnergy g a p t = fun x v ↦ (1 / 2) * ‖v‖ ^ 2 + g x + a / (2 * t ^ p) * ‖x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem cauchyEnergy_apply (g : H → ℝ) (a p t : ℝ) (x v : H) :
    cauchyEnergy g a p t x v = (1 / 2) * ‖v‖ ^ 2 + g x + a / (2 * t ^ p) * ‖x‖ ^ 2 := by
  rfl

/-- Decomposition of `cauchyEnergy` into kinetic energy `(1 / 2) * ‖v‖ ^ 2` plus `tikhonovObj`. -/
theorem cauchyEnergy_eq_add_tikhonovObj (g : H → ℝ) (a p t : ℝ) (x v : H) :
    cauchyEnergy g a p t x v = (1 / 2) * ‖v‖ ^ 2 + tikhonovObj g a p t x := by
  simp only [cauchyEnergy_apply, tikhonovObj_apply, add_assoc]

end CauchyEnergyBasic

section CauchyEnergyEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Energy dissipation identity** within a set `S`: along any curves `x, y : ℝ → H` satisfying
$\dot{x}(t) = y(t)$ and $\dot{y}(t) = -\frac{\alpha}{t^q}y(t) - \nabla g(x(t)) - \frac{a}{t^p}x(t)$
within `S` at `t > 0`,
$$\frac{d}{dt} W(t, x(t), y(t)) = -\frac{\alpha}{t^q}\|y(t)\|^2 - \frac{a p}{2 t^{p+1}}\|x(t)\|^2.$$
-/
theorem hasDerivWithinAt_cauchyEnergy {g : H → ℝ} {x y : ℝ → H} {S : Set ℝ}
    {α q a p t : ℝ} (hd : Differentiable ℝ g) (ht : 0 < t)
    (hx : HasDerivWithinAt x (y t) S t)
    (hy : HasDerivWithinAt y
      (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t) S t) :
    HasDerivWithinAt (fun s ↦ cauchyEnergy g a p s (x s) (y s))
      (-(α / t ^ q) * ‖y t‖ ^ 2 - a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2) S t := by
  have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖y s‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * ⟪y t, -(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t⟫_ℝ))
      S t :=
    hy.norm_sq.const_mul (1 / 2 : ℝ)
  have hpot := hasDerivWithinAt_tikhonovObj_comp (a := a) (p := p) hd ht hx
  have hsum : HasDerivWithinAt (fun s ↦ cauchyEnergy g a p s (x s) (y s))
      ((1 / 2 : ℝ) * (2 * ⟪y t, -(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t⟫_ℝ) +
        (⟪gradient g (x t) + (a / t ^ p) • x t, y t⟫_ℝ -
          a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2)) S t :=
    (hkin.add hpot).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ cauchyEnergy_eq_add_tikhonovObj g a p s (x s) (y s))
      (cauchyEnergy_eq_add_tikhonovObj g a p t (x t) (y t))
  refine hsum.congr_deriv ?_
  have hinner :
      ⟪y t, -(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t⟫_ℝ =
        -(α / t ^ q) * ‖y t‖ ^ 2 - ⟪gradient g (x t) + (a / t ^ p) • x t, y t⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_add_left, real_inner_comm (y t),
      real_inner_comm (y t) ((a / t ^ p) • x t)]
    ring
  rw [hinner]
  ring

/-- Pointwise `HasDerivAt` version of the energy dissipation identity at `t > 0`. -/
theorem hasDerivAt_cauchyEnergy {g : H → ℝ} {x y : ℝ → H} {α q a p t : ℝ}
    (hd : Differentiable ℝ g) (ht : 0 < t)
    (hx : HasDerivAt x (y t) t)
    (hy : HasDerivAt y (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t) t) :
    HasDerivAt (fun s ↦ cauchyEnergy g a p s (x s) (y s))
      (-(α / t ^ q) * ‖y t‖ ^ 2 - a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2) t := by
  rw [← hasDerivWithinAt_univ] at hx hy ⊢
  exact hasDerivWithinAt_cauchyEnergy hd ht hx hy

/-- **Antitonicity of `cauchyEnergy` on `[t₀, T]`** along any first-order trajectory when `0 < t₀`
and `0 ≤ α, a, p`. -/
theorem antitoneOn_cauchyEnergy_Icc {g : H → ℝ} {x y : ℝ → H} {α q a p t₀ T : ℝ}
    (hd : Differentiable ℝ g) (ht₀ : 0 < t₀) (hα : 0 ≤ α) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (y t) (Set.Icc t₀ T) t)
    (hy : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt y (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t)
        (Set.Icc t₀ T) t) :
    AntitoneOn (fun s ↦ cauchyEnergy g a p s (x s) (y s)) (Set.Icc t₀ T) := by
  have hderiv : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt (fun s ↦ cauchyEnergy g a p s (x s) (y s))
        (-(α / t ^ q) * ‖y t‖ ^ 2 - a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2) (Set.Icc t₀ T) t :=
    fun t ht ↦ hasDerivWithinAt_cauchyEnergy hd (ht₀.trans_le ht.1) (hx t ht) (hy t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ T)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  have ht_pos : 0 < t := ht₀.trans_le (interior_subset ht).1
  have htp_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  have htp1_pos : 0 < t ^ (p + 1) := Real.rpow_pos_of_pos ht_pos (p + 1)
  have hterm1 : 0 ≤ α / t ^ q * ‖y t‖ ^ 2 := by positivity
  have hterm2 : 0 ≤ a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2 := by positivity
  linarith

/-- **A priori velocity bound on `[t₀, T]`**: when `argminSet g` is nonempty, `0 < t₀`, and
`0 ≤ α, a, p`, the velocity along any first-order trajectory on `[t₀, T]` satisfies
`‖y t‖ ≤ √(2 * (W(t₀) - minVal g))`. -/
theorem norm_vel_le_of_cauchyEnergy_Icc {g : H → ℝ} {x y : ℝ → H} {α q a p t₀ T : ℝ}
    (hd : Differentiable ℝ g) (hne : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (y t) (Set.Icc t₀ T) t)
    (hy : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt y (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t)
        (Set.Icc t₀ T) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖y t‖ ≤ Real.sqrt (2 * (cauchyEnergy g a p t₀ (x t₀) (y t₀) - minVal g)) := by
  have hant := antitoneOn_cauchyEnergy_Icc hd ht₀ hα ha hp hx hy
  have hWle : cauchyEnergy g a p t (x t) (y t) ≤ cauchyEnergy g a p t₀ (x t₀) (y t₀) :=
    hant ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  have hreg_nonneg : 0 ≤ a / (2 * t ^ p) * ‖x t‖ ^ 2 := by positivity
  have hg_nonneg : 0 ≤ g (x t) - minVal g := sub_minVal_nonneg hne (x t)
  have hsq : ‖y t‖ ^ 2 ≤ 2 * (cauchyEnergy g a p t₀ (x t₀) (y t₀) - minVal g) := by
    simp only [cauchyEnergy_apply] at hWle ⊢
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (y t))]
  exact Real.sqrt_le_sqrt hsq

/-- **A priori position bound on `[t₀, T]`**: when `argminSet g` is nonempty, `0 < t₀`, and
`0 ≤ α, a, p`, the position along any first-order trajectory on `[t₀, T]` satisfies
`‖x t‖ ≤ ‖x t₀‖ + √(2 * (W(t₀) - minVal g)) * (T - t₀)`. -/
theorem norm_pos_le_of_cauchyEnergy_Icc {g : H → ℝ} {x y : ℝ → H} {α q a p t₀ T : ℝ}
    (hd : Differentiable ℝ g) (hne : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hx : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt x (y t) (Set.Icc t₀ T) t)
    (hy : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt y (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t)
        (Set.Icc t₀ T) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖x t‖ ≤
      ‖x t₀‖ + Real.sqrt (2 * (cauchyEnergy g a p t₀ (x t₀) (y t₀) - minVal g)) * (T - t₀) := by
  set V₀ := Real.sqrt (2 * (cauchyEnergy g a p t₀ (x t₀) (y t₀) - minVal g))
  have hV₀ : 0 ≤ V₀ := Real.sqrt_nonneg _
  have hsub : ‖x t - x t₀‖ ≤ V₀ * ‖t - t₀‖ :=
    (convex_Icc t₀ T).norm_image_sub_le_of_norm_hasDerivWithin_le hx
      (fun s hs ↦ norm_vel_le_of_cauchyEnergy_Icc hd hne ht₀ hα ha hp hx hy hs)
      ⟨le_rfl, ht.1.trans ht.2⟩ ht
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at hsub
  have htri : ‖x t‖ ≤ ‖x t₀‖ + ‖x t - x t₀‖ := by
    simpa only [add_comm ‖x t₀‖] using norm_le_insert' (x t) (x t₀)
  have hmul : V₀ * (t - t₀) ≤ V₀ * (T - t₀) := by gcongr; exact ht.2
  linarith

namespace IsTikhonovDynSysSolution

variable {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H} {x : ℝ → H}

/-- Energy dissipation identity on `Set.Ici t₀` along a classical solution `x`. -/
theorem hasDerivWithinAt_cauchyEnergy_on (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hd : Differentiable ℝ g) (ht₀ : 0 < t₀) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt (fun s ↦ cauchyEnergy g a p s (x s) (derivWithin x (Set.Ici t₀) s))
      (-(α / t ^ q) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 -
        a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2) (Set.Ici t₀) t := by
  refine hasDerivWithinAt_cauchyEnergy hd (ht₀.trans_le ht) (hx.hasDerivWithinAt_of_ge ht) ?_
  have h2 := hx.hasDerivWithinAt_derivWithin_of_ge ht
  rw [hx.derivWithin_two_eq_of_ge ht] at h2
  refine h2.congr_deriv ?_
  simp only [neg_smul]
  abel

/-- Interior energy dissipation identity at `t > t₀` along a classical solution `x`. -/
theorem hasDerivAt_cauchyEnergy_of_gt (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hd : Differentiable ℝ g) (ht₀ : 0 < t₀) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s ↦ cauchyEnergy g a p s (x s) (deriv x s))
      (-(α / t ^ q) * ‖deriv x t‖ ^ 2 - a * p / (2 * t ^ (p + 1)) * ‖x t‖ ^ 2) t := by
  refine hasDerivAt_cauchyEnergy hd (ht₀.trans ht) (hx.hasDerivAt_of_gt ht) ?_
  have h2 := hx.hasDerivAt_deriv_of_gt ht
  rw [hx.deriv_deriv_eq_of_gt ht] at h2
  refine h2.congr_deriv ?_
  simp only [neg_smul]
  abel

private lemma hasDerivWithinAt_Icc_of_solution
    (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x) (T : ℝ) :
    (∀ s ∈ Set.Icc t₀ T, HasDerivWithinAt x (derivWithin x (Set.Ici t₀) s) (Set.Icc t₀ T) s) ∧
      (∀ s ∈ Set.Icc t₀ T,
        HasDerivWithinAt (derivWithin x (Set.Ici t₀))
          (-(α / s ^ q) • derivWithin x (Set.Ici t₀) s - gradient g (x s) - (a / s ^ p) • x s)
          (Set.Icc t₀ T) s) := by
  refine ⟨fun s hs ↦ (hx.hasDerivWithinAt_of_ge hs.1).mono fun _ h ↦ h.1,
    fun s hs ↦ ?_⟩
  have h2 : HasDerivWithinAt (derivWithin x (Set.Ici t₀))
      (derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) s) (Set.Icc t₀ T) s :=
    (hx.hasDerivWithinAt_derivWithin_of_ge hs.1).mono fun _ h ↦ h.1
  rw [hx.derivWithin_two_eq_of_ge hs.1] at h2
  exact h2.congr_deriv (by simp only [neg_smul]; abel)

/-- Antitonicity of `cauchyEnergy` on `Set.Ici t₀` along a classical solution `x`. -/
theorem antitoneOn_cauchyEnergy (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hd : Differentiable ℝ g) (ht₀ : 0 < t₀) (hα : 0 ≤ α) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    AntitoneOn (fun s ↦ cauchyEnergy g a p s (x s) (derivWithin x (Set.Ici t₀) s))
      (Set.Ici t₀) := by
  intro t₁ ht₁ t₂ ht₂ h12
  obtain ⟨hx_sub, hy_sub⟩ := hx.hasDerivWithinAt_Icc_of_solution t₂
  exact antitoneOn_cauchyEnergy_Icc hd ht₀ hα ha hp hx_sub hy_sub ⟨ht₁, h12⟩ ⟨ht₂, le_rfl⟩ h12

/-- Velocity bound on `[t₀, T]` along a classical solution `x` when `argminSet g` is nonempty. -/
theorem norm_derivWithin_le_of_mem_Icc (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hd : Differentiable ℝ g) (hne : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (ha : 0 ≤ a) (hp : 0 ≤ p)
    {T t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖derivWithin x (Set.Ici t₀) t‖ ≤
      Real.sqrt (2 * (cauchyEnergy g a p t₀ u₀ v₀ - minVal g)) := by
  obtain ⟨hx_sub, hy_sub⟩ := hx.hasDerivWithinAt_Icc_of_solution T
  simpa only [hx.init_pos, hx.init_vel] using
    norm_vel_le_of_cauchyEnergy_Icc hd hne ht₀ hα ha hp hx_sub hy_sub ht

/-- Position bound on `[t₀, T]` along a classical solution `x` when `argminSet g` is nonempty. -/
theorem norm_le_of_mem_Icc (hx : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x)
    (hd : Differentiable ℝ g) (hne : (argminSet g).Nonempty)
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (ha : 0 ≤ a) (hp : 0 ≤ p)
    {T t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ‖x t‖ ≤ ‖u₀‖ + Real.sqrt (2 * (cauchyEnergy g a p t₀ u₀ v₀ - minVal g)) * (T - t₀) := by
  obtain ⟨hx_sub, hy_sub⟩ := hx.hasDerivWithinAt_Icc_of_solution T
  simpa only [hx.init_pos, hx.init_vel] using
    norm_pos_le_of_cauchyEnergy_Icc hd hne ht₀ hα ha hp hx_sub hy_sub ht

end IsTikhonovDynSysSolution

end CauchyEnergyEstimates

/-! ### First-order Hamiltonian formulation and global uniqueness -/

section Hamiltonian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuousOn_div_rpow_aux (c r : ℝ) {S : Set ℝ} (hS : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t : ℝ ↦ c / t ^ r) S := by
  refine continuousOn_const.div ?_ fun t ht ↦ (Real.rpow_pos_of_pos (hS t ht) r).ne'
  exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (hS t ht).ne'

/-- The first-order phase-space vector field on `H × H` corresponding to `\eqref{DynSys-2}`:
`hamiltonianField g α q a p t (x, y) = (y, -(α / t ^ q) • y - ∇ g x - (a / t ^ p) • x)`. -/
noncomputable def hamiltonianField (g : H → ℝ) (α q a p t : ℝ) (z : H × H) : H × H :=
  (z.2, -(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1)

theorem hamiltonianField_def (g : H → ℝ) (α q a p t : ℝ) :
    hamiltonianField g α q a p t =
      fun z : H × H ↦ (z.2, -(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1) := by
  rfl

@[simp, grind =]
theorem hamiltonianField_apply (g : H → ℝ) (α q a p t : ℝ) (z : H × H) :
    hamiltonianField g α q a p t z =
      (z.2, -(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1) := by
  rfl

@[grind =]
theorem hamiltonianField_fst (g : H → ℝ) (α q a p t : ℝ) (z : H × H) :
    (hamiltonianField g α q a p t z).1 = z.2 := by
  rfl

@[grind =]
theorem hamiltonianField_snd (g : H → ℝ) (α q a p t : ℝ) (z : H × H) :
    (hamiltonianField g α q a p t z).2 =
      -(α / t ^ q) • z.2 - gradient g z.1 - (a / t ^ p) • z.1 := by
  rfl

private lemma contDiffOn_two_and_ode_iff_exists_hamiltonian_on {g : H → ℝ} {α q a p t₀ : ℝ}
    {S : Set ℝ} (hg_smooth : ContDiff ℝ 1 g) (hud : UniqueDiffOn ℝ S)
    (ht₀_mem : t₀ ∈ S) (hpos : ∀ t ∈ S, 0 < t) {u₀ v₀ : H} {x : ℝ → H} :
    (ContDiffOn ℝ 2 x S ∧
      x t₀ = u₀ ∧
      derivWithin x S t₀ = v₀ ∧
      ∀ t ∈ S,
        derivWithin (derivWithin x S) S t + (α / t ^ q) • derivWithin x S t +
          gradient g (x t) + (a / t ^ p) • x t = 0) ↔
      x t₀ = u₀ ∧ ∃ y : ℝ → H, y t₀ = v₀ ∧
        ∀ t ∈ S,
          HasDerivWithinAt (fun s ↦ (x s, y s))
            (hamiltonianField g α q a p t (x t, y t)) S t := by
  constructor
  · rintro ⟨hC2, hx₀, hv₀, hode⟩
    refine ⟨hx₀, derivWithin x S, hv₀, fun t ht ↦ ?_⟩
    have hC1 : ContDiffOn ℝ 1 (derivWithin x S) S := hC2.derivWithin hud (by norm_num)
    have hx' : HasDerivWithinAt x (derivWithin x S t) S t :=
      ((hC2.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    have hy' : HasDerivWithinAt (derivWithin x S) (derivWithin (derivWithin x S) S t) S t :=
      ((hC1.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
    have h2eq : derivWithin (derivWithin x S) S t =
        -(α / t ^ q) • derivWithin x S t - gradient g (x t) - (a / t ^ p) • x t := by
      have h0 := hode t ht
      calc
        derivWithin (derivWithin x S) S t =
            (derivWithin (derivWithin x S) S t + (α / t ^ q) • derivWithin x S t +
              gradient g (x t) + (a / t ^ p) • x t) -
              (α / t ^ q) • derivWithin x S t - gradient g (x t) - (a / t ^ p) • x t := by abel
        _ = -(α / t ^ q) • derivWithin x S t - gradient g (x t) - (a / t ^ p) • x t := by
          rw [h0]; simp only [neg_smul]; abel
    exact hx'.prodMk (h2eq ▸ hy')
  · rintro ⟨hx₀, y, hy₀, hz⟩
    have hx' : ∀ t ∈ S, HasDerivWithinAt x (y t) S t := fun t ht ↦ (hz t ht).fst
    have hy' : ∀ t ∈ S,
        HasDerivWithinAt y (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t) S t :=
      fun t ht ↦ (hz t ht).snd
    have hdy_eq : Set.EqOn (derivWithin x S) y S := fun t ht ↦ (hx' t ht).derivWithin (hud t ht)
    have hd2 : ∀ t ∈ S,
        HasDerivWithinAt (derivWithin x S)
          (-(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t) S t :=
      fun t ht ↦ (hy' t ht).congr (fun s hs ↦ hdy_eq hs) (hdy_eq ht)
    have hd2_eq : ∀ t ∈ S,
        derivWithin (derivWithin x S) S t =
          -(α / t ^ q) • y t - gradient g (x t) - (a / t ^ p) • x t :=
      fun t ht ↦ (hd2 t ht).derivWithin (hud t ht)
    have hx_cont : ContinuousOn x S := fun t ht ↦ (hx' t ht).continuousWithinAt
    have hy_cont : ContinuousOn y S := fun t ht ↦ (hy' t ht).continuousWithinAt
    have hgrad_cont : Continuous (gradient g) := hg_smooth.continuous_gradient one_ne_zero
    have hd2_cont : ContinuousOn (derivWithin (derivWithin x S) S) S := by
      refine ((((continuousOn_div_rpow_aux α q hpos).smul hy_cont).neg.sub
        (hgrad_cont.comp_continuousOn hx_cont)).sub
        ((continuousOn_div_rpow_aux a p hpos).smul hx_cont)).congr fun t ht ↦ ?_
      rw [hd2_eq t ht]; simp [neg_smul]
    have hC1 : ContDiffOn ℝ 1 (derivWithin x S) S :=
      (contDiffOn_one_iff_derivWithin hud).mpr
        ⟨fun t ht ↦ (hd2 t ht).differentiableWithinAt, hd2_cont⟩
    have hC2 : ContDiffOn ℝ 2 x S :=
      (contDiffOn_succ_iff_derivWithin (n := 1) hud).mpr
        ⟨fun t ht ↦ (hx' t ht).differentiableWithinAt, by simp, hC1⟩
    refine ⟨hC2, hx₀, (hdy_eq ht₀_mem).trans hy₀, fun t ht ↦ ?_⟩
    rw [hd2_eq t ht, hdy_eq ht]; simp only [neg_smul]; abel

/-- Equivalence on a compact interval `[t₀, T]` (`0 < t₀ < T`) between $C^2$ solutions of the
second-order Tikhonov dynamical system and integral curves of `hamiltonianField`. -/
theorem contDiffOn_two_and_ode_Icc_iff_exists_hamiltonian {g : H → ℝ} {α q a p t₀ T : ℝ}
    (hg_smooth : ContDiff ℝ 1 g) (ht₀ : 0 < t₀) (hT : t₀ < T) {u₀ v₀ : H} {x : ℝ → H} :
    (ContDiffOn ℝ 2 x (Set.Icc t₀ T) ∧
      x t₀ = u₀ ∧
      derivWithin x (Set.Icc t₀ T) t₀ = v₀ ∧
      ∀ t ∈ Set.Icc t₀ T,
        derivWithin (derivWithin x (Set.Icc t₀ T)) (Set.Icc t₀ T) t +
          (α / t ^ q) • derivWithin x (Set.Icc t₀ T) t +
          gradient g (x t) + (a / t ^ p) • x t = 0) ↔
      x t₀ = u₀ ∧ ∃ y : ℝ → H, y t₀ = v₀ ∧
        ∀ t ∈ Set.Icc t₀ T,
          HasDerivWithinAt (fun s ↦ (x s, y s))
            (hamiltonianField g α q a p t (x t, y t)) (Set.Icc t₀ T) t :=
  contDiffOn_two_and_ode_iff_exists_hamiltonian_on hg_smooth (uniqueDiffOn_Icc hT)
    ⟨le_rfl, hT.le⟩ fun _ ht ↦ ht₀.trans_le ht.1

/-- Equivalence on `[t₀, ∞)` (`0 < t₀`) between `IsTikhonovDynSysSolution` and integral curves of
`hamiltonianField`. -/
theorem isTikhonovDynSysSolution_iff_exists_hamiltonian_Ici {g : H → ℝ} {α q a p t₀ : ℝ}
    (hg_smooth : ContDiff ℝ 1 g) (ht₀ : 0 < t₀) {u₀ v₀ : H} {x : ℝ → H} :
    IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x ↔
      x t₀ = u₀ ∧ ∃ y : ℝ → H, y t₀ = v₀ ∧
        ∀ t ∈ Set.Ici t₀,
          HasDerivWithinAt (fun s ↦ (x s, y s))
            (hamiltonianField g α q a p t (x t, y t)) (Set.Ici t₀) t := by
  rw [isTikhonovDynSysSolution_iff]
  exact contDiffOn_two_and_ode_iff_exists_hamiltonian_on hg_smooth (uniqueDiffOn_Ici t₀)
    self_mem_Ici fun _ ht ↦ ht₀.trans_le ht

/-- Local Lipschitz bound on `closedBall 0 R` for `hamiltonianField`. -/
theorem lipschitzOnWith_hamiltonianField_of_bounds {g : H → ℝ} {α q a p t : ℝ}
    {R Cα Ca : ℝ} {Kg : ℝ≥0}
    (hKg : LipschitzOnWith Kg (gradient g) (closedBall (0 : H) R))
    (hCα_nonneg : 0 ≤ Cα) (hCa_nonneg : 0 ≤ Ca)
    (hCα : |α / t ^ q| ≤ Cα) (hCa : |a / t ^ p| ≤ Ca) :
    LipschitzOnWith (max 1 (Cα + Kg + Ca)).toNNReal
      (hamiltonianField g α q a p t) (closedBall (0 : H × H) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hz₁_fst : z₁.1 ∈ closedBall (0 : H) R := by
    rw [mem_closedBall_zero_iff] at hz₁ ⊢
    exact (le_max_left ‖z₁.1‖ ‖z₁.2‖).trans hz₁
  have hz₂_fst : z₂.1 ∈ closedBall (0 : H) R := by
    rw [mem_closedBall_zero_iff] at hz₂ ⊢
    exact (le_max_left ‖z₂.1‖ ‖z₂.2‖).trans hz₂
  have hgrad_lip : ‖gradient g z₁.1 - gradient g z₂.1‖ ≤ Kg * ‖z₁.1 - z₂.1‖ := by
    simpa only [dist_eq_norm] using hKg.dist_le_mul z₁.1 hz₁_fst z₂.1 hz₂_fst
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · calc
      ‖(hamiltonianField g α q a p t z₁ - hamiltonianField g α q a p t z₂).1‖
        = ‖z₁.2 - z₂.2‖ := rfl
      _ ≤ 1 * ‖z₁ - z₂‖ := by
        rw [one_mul, Prod.norm_def]
        exact le_max_right _ _
      _ ≤ max 1 (Cα + Kg + Ca) * ‖z₁ - z₂‖ := by
        gcongr
        exact le_max_left _ _
  · have hdiff_snd :
        (hamiltonianField g α q a p t z₁ - hamiltonianField g α q a p t z₂).2 =
          -(α / t ^ q) • (z₁.2 - z₂.2) - (gradient g z₁.1 - gradient g z₂.1) -
            (a / t ^ p) • (z₁.1 - z₂.1) := by
      simp only [Prod.snd_sub, hamiltonianField_snd, smul_sub, neg_smul]
      abel
    have hle1 : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := le_max_left _ _
    have hle2 : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := le_max_right _ _
    rw [hdiff_snd]
    calc
      ‖-(α / t ^ q) • (z₁.2 - z₂.2) - (gradient g z₁.1 - gradient g z₂.1) -
          (a / t ^ p) • (z₁.1 - z₂.1)‖
        ≤ ‖-(α / t ^ q) • (z₁.2 - z₂.2)‖ + ‖gradient g z₁.1 - gradient g z₂.1‖ +
            ‖(a / t ^ p) • (z₁.1 - z₂.1)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = |α / t ^ q| * ‖z₁.2 - z₂.2‖ + ‖gradient g z₁.1 - gradient g z₂.1‖ +
            |a / t ^ p| * ‖z₁.1 - z₂.1‖ := by
        simp only [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ Cα * ‖z₁ - z₂‖ + Kg * ‖z₁ - z₂‖ + Ca * ‖z₁ - z₂‖ := by
        gcongr
        exact hgrad_lip.trans (by gcongr)
      _ = (Cα + Kg + Ca) * ‖z₁ - z₂‖ := by ring
      _ ≤ max 1 (Cα + Kg + Ca) * ‖z₁ - z₂‖ := by
        gcongr
        exact le_max_right _ _

/-- Uniqueness on `[t₀, T]` of integral curves of `hamiltonianField`. -/
theorem eqOn_hamiltonian_Icc {g : H → ℝ} {α q a p t₀ T : ℝ} {z₁ z₂ : ℝ → H × H}
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀)
    (hz₀ : z₁ t₀ = z₂ t₀)
    (hz₁ : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt z₁ (hamiltonianField g α q a p t (z₁ t)) (Set.Icc t₀ T) t)
    (hz₂ : ∀ t ∈ Set.Icc t₀ T,
      HasDerivWithinAt z₂ (hamiltonianField g α q a p t (z₂ t)) (Set.Icc t₀ T) t) :
    Set.EqOn z₁ z₂ (Set.Icc t₀ T) := by
  rcases lt_or_ge T t₀ with hTt₀ | ht₀T
  · intro t ht
    exact absurd (ht.1.trans ht.2) hTt₀.not_ge
  have hz₁_cont : ContinuousOn z₁ (Set.Icc t₀ T) := fun t ht ↦ (hz₁ t ht).continuousWithinAt
  have hz₂_cont : ContinuousOn z₂ (Set.Icc t₀ T) := fun t ht ↦ (hz₂ t ht).continuousWithinAt
  have hbdd_z : Bornology.IsBounded (z₁ '' Set.Icc t₀ T ∪ z₂ '' Set.Icc t₀ T) :=
    (isCompact_Icc.image_of_continuousOn hz₁_cont).isBounded.union
      (isCompact_Icc.image_of_continuousOn hz₂_cont).isBounded
  obtain ⟨R₀, hR₀⟩ := hbdd_z.subset_closedBall (0 : H × H)
  let R : ℝ := max R₀ 0
  have hmem_z₁ : ∀ t ∈ Set.Icc t₀ T, z₁ t ∈ closedBall (0 : H × H) R := fun t ht ↦
    closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ (Or.inl ⟨t, ht, rfl⟩))
  have hmem_z₂ : ∀ t ∈ Set.Icc t₀ T, z₂ t ∈ closedBall (0 : H × H) R := fun t ht ↦
    closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ (Or.inr ⟨t, ht, rfl⟩))
  have hpos : ∀ t ∈ Set.Icc t₀ T, 0 < t := fun t ht ↦ ht₀.trans_le ht.1
  obtain ⟨Cα₀, hCα₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_div_rpow_aux α q hpos)
  obtain ⟨Ca₀, hCa₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_div_rpow_aux a p hpos)
  let Cα : ℝ := max Cα₀ 0
  let Ca : ℝ := max Ca₀ 0
  obtain ⟨Kg, hKg⟩ := hg_lip (closedBall (0 : H) R) isBounded_closedBall
  have hlip : ∀ t ∈ Set.Ico t₀ T,
      LipschitzOnWith (max 1 (Cα + Kg + Ca)).toNNReal
        (hamiltonianField g α q a p t) (closedBall (0 : H × H) R) := by
    intro t ht
    have ht' : t ∈ Set.Icc t₀ T := ⟨ht.1, ht.2.le⟩
    exact lipschitzOnWith_hamiltonianField_of_bounds hKg (le_max_right Cα₀ 0) (le_max_right Ca₀ 0)
      ((Real.norm_eq_abs _ ▸ hCα₀ t ht').trans (le_max_left Cα₀ 0))
      ((Real.norm_eq_abs _ ▸ hCa₀ t ht').trans (le_max_left Ca₀ 0))
  have hnhds : ∀ t ∈ Set.Ico t₀ T, Set.Icc t₀ T ∈ 𝓝[Set.Ici t] t := by
    intro t ht
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio T, isOpen_Iio, ht.2, fun s hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩
  exact ODE_solution_unique_of_mem_Icc_right hlip hz₁_cont
    (fun t ht ↦ (hz₁ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht ↦ hmem_z₁ t ⟨ht.1, ht.2.le⟩)
    hz₂_cont
    (fun t ht ↦ (hz₂ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht ↦ hmem_z₂ t ⟨ht.1, ht.2.le⟩)
    hz₀

/-- **Global uniqueness on `[t₀, ∞)`**: if `∇ g` is Lipschitz on bounded sets and `0 < t₀`, any two
classical solutions `x₁, x₂` with the same initial data `(u₀, v₀)` at `t₀` agree in both position
and velocity throughout `[t₀, ∞)`. -/
theorem eqOn_of_isTikhonovDynSysSolution {g : H → ℝ} {α q a p t₀ : ℝ} {u₀ v₀ : H}
    {x₁ x₂ : ℝ → H}
    (hg_lip : ∀ B : Set H, Bornology.IsBounded B → ∃ K : NNReal, LipschitzOnWith K (gradient g) B)
    (ht₀ : 0 < t₀)
    (hx₁ : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x₁)
    (hx₂ : IsTikhonovDynSysSolution g α q a p t₀ u₀ v₀ x₂) :
    Set.EqOn x₁ x₂ (Set.Ici t₀) ∧
      Set.EqOn (derivWithin x₁ (Set.Ici t₀)) (derivWithin x₂ (Set.Ici t₀)) (Set.Ici t₀) := by
  let z₁ : ℝ → H × H := fun t ↦ (x₁ t, derivWithin x₁ (Set.Ici t₀) t)
  let z₂ : ℝ → H × H := fun t ↦ (x₂ t, derivWithin x₂ (Set.Ici t₀) t)
  have hz₀ : z₁ t₀ = z₂ t₀ := Prod.ext (hx₁.init_pos.trans hx₂.init_pos.symm)
    (hx₁.init_vel.trans hx₂.init_vel.symm)
  have h_eq : ∀ T ∈ Set.Ici t₀, z₁ T = z₂ T := by
    intro T hT
    have hz₁_Icc : ∀ t ∈ Set.Icc t₀ T,
        HasDerivWithinAt z₁ (hamiltonianField g α q a p t (z₁ t)) (Set.Icc t₀ T) t := by
      intro t ht
      have h1 : HasDerivWithinAt x₁ (derivWithin x₁ (Set.Ici t₀) t) (Set.Icc t₀ T) t :=
        (hx₁.hasDerivWithinAt_of_ge ht.1).mono fun _ h ↦ h.1
      have h2 : HasDerivWithinAt (derivWithin x₁ (Set.Ici t₀))
          (derivWithin (derivWithin x₁ (Set.Ici t₀)) (Set.Ici t₀) t) (Set.Icc t₀ T) t :=
        (hx₁.hasDerivWithinAt_derivWithin_of_ge ht.1).mono fun _ h ↦ h.1
      rw [hx₁.derivWithin_two_eq_of_ge ht.1] at h2
      exact h1.prodMk (h2.congr_deriv (by simp only [neg_smul]; abel))
    have hz₂_Icc : ∀ t ∈ Set.Icc t₀ T,
        HasDerivWithinAt z₂ (hamiltonianField g α q a p t (z₂ t)) (Set.Icc t₀ T) t := by
      intro t ht
      have h1 : HasDerivWithinAt x₂ (derivWithin x₂ (Set.Ici t₀) t) (Set.Icc t₀ T) t :=
        (hx₂.hasDerivWithinAt_of_ge ht.1).mono fun _ h ↦ h.1
      have h2 : HasDerivWithinAt (derivWithin x₂ (Set.Ici t₀))
          (derivWithin (derivWithin x₂ (Set.Ici t₀)) (Set.Ici t₀) t) (Set.Icc t₀ T) t :=
        (hx₂.hasDerivWithinAt_derivWithin_of_ge ht.1).mono fun _ h ↦ h.1
      rw [hx₂.derivWithin_two_eq_of_ge ht.1] at h2
      exact h1.prodMk (h2.congr_deriv (by simp only [neg_smul]; abel))
    exact eqOn_hamiltonian_Icc hg_lip ht₀ hz₀ hz₁_Icc hz₂_Icc ⟨hT, le_rfl⟩
  exact ⟨fun T hT ↦ congrArg Prod.fst (h_eq T hT), fun T hT ↦ congrArg Prod.snd (h_eq T hT)⟩

end Hamiltonian

end Papers.arxiv_2202_08980
