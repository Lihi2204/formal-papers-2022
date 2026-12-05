/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Lotka-Volterra
   competition models on finite graphs", arXiv:2209.13327, https://arxiv.org/abs/2209.13327.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13327.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Basic

/-!
# Parabolic Maximum Principles for Weakly Coupled Systems on Finite Graphs

This module formalizes Section 2 of Hu and Lei (`arXiv:2209.13327`):
- Strict maximum principle on bounded graph domains `Ω_T` (`Lemma \ref{L1}`), in both `< 0` and
  `> 0` forms for Neumann (`\eqref{2.3}` / `\eqref{1,4}`) and Dirichlet (`\eqref{42}`) boundary
  conditions.
- Weak and strong parabolic maximum principles on `Ω_T` (`Theorem \ref{bj}`), proving the strong
  positivity/negativity propagation directly on connected finite graphs.
- Strict, weak, and strong parabolic maximum principles on whole finite graphs `V_T` without
  boundary (`Lemma \ref{23}` and `Theorem \ref{1.4}`).

## Main declarations

- `strict_max_principle_boundary_lt`, `strict_max_principle_boundary_gt` (`Lemma \ref{L1}`).
- `weak_max_principle_boundary_le`, `weak_max_principle_boundary_ge`,
  `strong_max_principle_boundary_lt`, `strong_max_principle_boundary_gt` (`Theorem \ref{bj}`).
- `strict_max_principle_whole_lt`, `strict_max_principle_whole_gt` (`Lemma \ref{23}`).
- `weak_max_principle_whole_le`, `weak_max_principle_whole_ge`,
  `strong_max_principle_whole_lt`, `strong_max_principle_whole_gt` (`Theorem \ref{1.4}`).

## Source correspondence

Corresponds to Section 2 of `sy1019.tex`:
- `Lemma \ref{L1}` (lines 301–344).
- `Theorem \ref{bj}` (lines 346–387).
- `Lemma \ref{23}` (lines 402–421).
- `Theorem \ref{1.4}` (lines 424–448).

## Formalization notes

In `Theorem \ref{bj}` (`sy1019.tex`, line 360,
`arXiv:2209.13327v1`), the paper writes `$u_i(x,t) < 0$ on $\bar{\Omega} \times (0, T]$ for all
$k = 1, \dots, m$` (and similarly on $\Omega \times (0, T]$ for `\eqref{2,4}`) when a single
component satisfies `u_i(\cdot, 0) \not\equiv 0`. As shown by
`counterexample_theorem_2_2_all_components` (using 0-based `Fin 2` component indexing), when
`h_{kl} = 0` (`k \ne l`) and `u 1 (\cdot) 0 \equiv 0`, `u 1` can vanish identically while
`u 0 < 0`. `strong_max_principle_boundary_lt` and `strong_max_principle_boundary_gt` state the
sharp component-`i` conclusion, matching `Theorem \ref{1.4}` (`sy1019.tex:424–432`, conclusion at
line 431).
-/

public section

namespace Papers.arxiv_2209_13327

open Set Filter
open scoped Topology

/-! ### Auxiliary Calculus and Monotonicity Helpers -/

private lemma hasDerivWithinAt_mul_exp {f : ℝ → ℝ} {f' α t : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ f τ * Real.exp (α * τ))
      ((f' + α * f t) * Real.exp (α * t)) s t := by
  have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (α * τ)) (Real.exp (α * t) * α) s t := by
    have h1 : HasDerivWithinAt (fun τ ↦ α * τ) α s t := by
      simpa using (hasDerivWithinAt_id t s).const_mul α
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (α * t)).comp_hasDerivWithinAt t h1
  convert hf.mul hexp using 1
  ring

private lemma neBot_nhdsWithin_Ico {t₀ : ℝ} (ht₀ : 0 < t₀) : (𝓝[Ico 0 t₀] t₀).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨max 0 (t₀ - ε / 2), ⟨le_max_left _ _, max_lt ht₀ (by linarith)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [max_le ht₀.le (by linarith : t₀ - ε / 2 ≤ t₀)],
    by linarith [le_max_right (0 : ℝ) (t₀ - ε / 2)]⟩

private lemma neBot_nhdsWithin_Ioc {t₀ : ℝ} (ht₀ : 0 < t₀) : (𝓝[Ioc 0 t₀] (0 : ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨min (t₀ / 2) (ε / 2),
    ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans (by linarith)⟩, ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (le_min (by linarith) (by linarith))]
  exact (min_le_right _ _).trans_lt (by linarith)

private lemma hasDerivWithinAt_const_mul_exp {c β t : ℝ} {s : Set ℝ} :
    HasDerivWithinAt (fun τ ↦ c * Real.exp (β * τ)) (c * β * Real.exp (β * t)) s t := by
  have h1 : HasDerivWithinAt (fun τ ↦ β * τ) β s t := by
    simpa using (hasDerivWithinAt_id t s).const_mul β
  have h2 : HasDerivWithinAt (fun τ ↦ Real.exp (β * τ)) (Real.exp (β * t) * β) s t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (β * t)).comp_hasDerivWithinAt t h1
  convert h2.const_mul c using 1
  ring

private lemma derivWithin_nonneg_of_neg_on_Ico {v : ℝ → ℝ} {v' T t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioc 0 T) (hv_deriv : HasDerivWithinAt v v' (Icc 0 T) t₀)
    (hv_neg : ∀ s ∈ Ico 0 t₀, v s < 0) (hv_zero : v t₀ = 0) :
    0 ≤ v' := by
  have hslope : Tendsto (fun s ↦ (s - t₀)⁻¹ • (v s - v t₀)) (𝓝[Icc 0 T \ {t₀}] t₀) (𝓝 v') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hv_deriv
  have hsub : Ico 0 t₀ ⊆ Icc 0 T \ {t₀} := fun s ⟨hs0, hst⟩ ↦
    ⟨⟨hs0, hst.le.trans ht₀.2⟩, ne_of_lt hst⟩
  have hlim : Tendsto (fun s ↦ (s - t₀)⁻¹ * (v s - v t₀)) (𝓝[Ico 0 t₀] t₀) (𝓝 v') := by
    simpa [smul_eq_mul] using hslope.mono_left (nhdsWithin_mono t₀ hsub)
  have hnonneg : ∀ᶠ s in 𝓝[Ico 0 t₀] t₀, 0 ≤ (s - t₀)⁻¹ * (v s - v t₀) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hvs : v s - v t₀ < 0 := by rw [hv_zero, sub_zero]; exact hv_neg s hs
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_neg.mpr hs.2).le) hvs.le
  have := neBot_nhdsWithin_Ico ht₀.1
  exact ge_of_tendsto hlim hnonneg

private lemma isTimeC1On_neg {W : Type*} {s : Set W} {T : ℝ} {u : W → ℝ → ℝ}
    (hreg : IsTimeC1On s T u) :
    IsTimeC1On s T (fun x t ↦ -u x t) := by
  refine ⟨fun x ↦ (hreg.1 x).neg, ?_⟩
  obtain ⟨u', hu'cont, hu'd⟩ := hreg.2
  exact ⟨fun x t ↦ -u' x t, fun x hx ↦ (hu'cont x hx).neg, fun x hx t ht ↦ (hu'd x hx t ht).neg⟩

private lemma parabolicBoundaryVal_neg_sum {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) (k : Fin m) (u' : ℝ) (u : Fin m → W → ℝ)
    (h : Fin m → Fin m → ℝ) (x : W) :
    parabolicBoundaryVal D k (-u') (fun y ↦ -u k y) x + ∑ l : Fin m, h k l * (-u l x) =
      -(parabolicBoundaryVal D k u' (fun y ↦ u k y) x + ∑ l : Fin m, h k l * u l x) := by
  have hlap : interiorLaplacian D k (fun y ↦ -u k y) x =
      -interiorLaplacian D k (fun y ↦ u k y) x := by
    simp only [interiorLaplacian_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∑ l : Fin m, h k l * (-u l x) = -∑ l : Fin m, h k l * u l x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [parabolicBoundaryVal_apply, hlap, hsum, parabolicBoundaryVal_apply]
  ring

private lemma parabolicWholeVal_neg_sum {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) (k : Fin m) (u' : ℝ) (u : Fin m → V → ℝ)
    (h : Fin m → Fin m → ℝ) (x : V) :
    parabolicWholeVal D k (-u') (fun y ↦ -u k y) x + ∑ l : Fin m, h k l * (-u l x) =
      -(parabolicWholeVal D k u' (fun y ↦ u k y) x + ∑ l : Fin m, h k l * u l x) := by
  have hlap : wholeLaplacian D k (fun y ↦ -u k y) x =
      -wholeLaplacian D k (fun y ↦ u k y) x := by
    simp only [wholeLaplacian_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∑ l : Fin m, h k l * (-u l x) = -∑ l : Fin m, h k l * u l x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [parabolicWholeVal_apply, hlap, hsum, parabolicWholeVal_apply]
  ring

private lemma neg_boundary_ineq_lt {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) {T : ℝ} {h : Fin m → Fin m → W → ℝ → ℝ}
    {u : Fin m → W → ℝ → ℝ}
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 < parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t)) :
    ∀ k, ∃ w' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (fun τ ↦ -u k x τ) (w' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal D k (w' x t) (fun y ↦ -u k y t) x +
          ∑ l : Fin m, h k l x t * (-u l x t) < 0) := by
  intro k
  obtain ⟨u', hu'⟩ := hineq k
  refine ⟨fun x t ↦ -u' x t, fun x hx t ht ↦ ?_⟩
  obtain ⟨hd, hp⟩ := hu' x hx t ht
  refine ⟨hd.neg, ?_⟩
  have heq := parabolicBoundaryVal_neg_sum D k (u' x t) (fun l y ↦ u l y t)
    (fun k l ↦ h k l x t) x
  rw [heq]; linarith

private lemma neg_boundary_ineq_le {W : Type*} [Fintype W] {m : ℕ}
    (D : BoundaryGraphData W m) {T : ℝ} {h : Fin m → Fin m → W → ℝ → ℝ}
    {u : Fin m → W → ℝ → ℝ}
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 ≤ parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t)) :
    ∀ k, ∃ w' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (fun τ ↦ -u k x τ) (w' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal D k (w' x t) (fun y ↦ -u k y t) x +
          ∑ l : Fin m, h k l x t * (-u l x t) ≤ 0) := by
  intro k
  obtain ⟨u', hu'⟩ := hineq k
  refine ⟨fun x t ↦ -u' x t, fun x hx t ht ↦ ?_⟩
  obtain ⟨hd, hp⟩ := hu' x hx t ht
  refine ⟨hd.neg, ?_⟩
  have heq := parabolicBoundaryVal_neg_sum D k (u' x t) (fun l y ↦ u l y t)
    (fun k l ↦ h k l x t) x
  rw [heq]; linarith

private lemma neg_whole_ineq_lt {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) {T : ℝ} {h : Fin m → Fin m → V → ℝ → ℝ}
    {u : Fin m → V → ℝ → ℝ}
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 < parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t)) :
    ∀ k, ∃ w' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (fun τ ↦ -u k x τ) (w' x t) (Icc 0 T) t ∧
        parabolicWholeVal D k (w' x t) (fun y ↦ -u k y t) x +
          ∑ l : Fin m, h k l x t * (-u l x t) < 0) := by
  intro k
  obtain ⟨u', hu'⟩ := hineq k
  refine ⟨fun x t ↦ -u' x t, fun x t ht ↦ ?_⟩
  obtain ⟨hd, hp⟩ := hu' x t ht
  refine ⟨hd.neg, ?_⟩
  have heq := parabolicWholeVal_neg_sum D k (u' x t) (fun l y ↦ u l y t)
    (fun k l ↦ h k l x t) x
  rw [heq]; linarith

private lemma neg_whole_ineq_le {V : Type*} [Fintype V] {m : ℕ}
    (D : WholeGraphData V m) {T : ℝ} {h : Fin m → Fin m → V → ℝ → ℝ}
    {u : Fin m → V → ℝ → ℝ}
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 ≤ parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t)) :
    ∀ k, ∃ w' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (fun τ ↦ -u k x τ) (w' x t) (Icc 0 T) t ∧
        parabolicWholeVal D k (w' x t) (fun y ↦ -u k y t) x +
          ∑ l : Fin m, h k l x t * (-u l x t) ≤ 0) := by
  intro k
  obtain ⟨u', hu'⟩ := hineq k
  refine ⟨fun x t ↦ -u' x t, fun x t ht ↦ ?_⟩
  obtain ⟨hd, hp⟩ := hu' x t ht
  refine ⟨hd.neg, ?_⟩
  have heq := parabolicWholeVal_neg_sum D k (u' x t) (fun l y ↦ u l y t)
    (fun k l ↦ h k l x t) x
  rw [heq]; linarith

/-! ### Maximum Principle on Bounded Graph Domains (`Lemma \ref{L1}`, `Theorem \ref{bj}`) -/

section BoundaryMaxPrinciple

variable {W : Type*} [Fintype W] {m : ℕ}

/-- **Lemma 2.1 (, `< 0` form)**: strict parabolic maximum principle on `Ω_T` for
weakly coupled systems under Neumann (`\eqref{2.3}` / `\eqref{1,4}`) or Dirichlet (`\eqref{42}`)
boundary inequalities. -/
theorem strict_max_principle_boundary_lt (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {T : ℝ} (hT : 0 < T) {h : Fin m → Fin m → W → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → W → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (u k))
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t < 0))
    (hinit : ∀ k x, u k x 0 < 0)
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      if bk k = .dirichlet then u k x t < 0
      else boundaryOp D bk k (fun y ↦ u k y t) x ≤ 0) :
    ∀ k x, ∀ t ∈ Icc 0 T, u k x t < 0 := by
  by_cases hm : m = 0
  · subst hm; intro k; exact Fin.elim0 k
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let k₀ : Fin m := ⟨0, hm_pos⟩
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have hne_pair : (Finset.univ : Finset (Fin m × W)).Nonempty :=
    ⟨(k₀, x_any), Finset.mem_univ _⟩
  obtain ⟨M, hM⟩ := hbdd
  let α : ℝ := max M 0 + 1
  let v : Fin m → W → ℝ → ℝ := fun k x t ↦ u k x t * Real.exp (-α * t)
  have hv_cont : ∀ k x, ContinuousOn (v k x) (Icc 0 T) := fun k x ↦
    ((hreg k).1 x).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hv_init : ∀ k x, v k x 0 < 0 := fun k x ↦ by simpa [v] using hinit k x
  let A : Set ℝ := {t : ℝ | t ∈ Icc 0 T ∧ ∀ k x, ∀ s ∈ Icc 0 t, v k x s < 0}
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, hT.le⟩, fun k x s hs ↦ ?_⟩
    rw [le_antisymm hs.2 hs.1]; exact hv_init k x
  have hAbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_le : t₀ ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hδ : ∃ δ ∈ Ioc 0 T, ∀ k x, ∀ s ∈ Icc 0 δ, v k x s < 0 := by
    have hopen : ∀ k x, ∃ ε > 0, ∀ s ∈ Icc 0 T, s < ε → v k x s < 0 := by
      intro k x
      have hnh : ∀ᶠ s in 𝓝[Icc 0 T] 0, v k x s < 0 :=
        ((hv_cont k x).continuousWithinAt ⟨le_rfl, hT.le⟩).eventually
          (isOpen_Iio.mem_nhds (hv_init k x))
      rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball (Icc 0 T)).eventually_iff] at hnh
      obtain ⟨ε, hε, hball⟩ := hnh
      refine ⟨ε, hε, fun s hs hlt ↦ hball ⟨?_, hs⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hlt
    choose ε hε_pos hε_lt using hopen
    let εmin : ℝ := Finset.univ.inf' hne_pair
      (fun p : Fin m × W ↦ min (ε p.1 p.2) T)
    have hεmin_pos : 0 < εmin := by
      rw [Finset.lt_inf'_iff]; intro p _; exact lt_min (hε_pos p.1 p.2) hT
    refine ⟨εmin / 2, ⟨by linarith, ?_⟩, fun k x s hs ↦ ?_⟩
    · have hle : εmin ≤ min (ε k₀ x_any) T :=
        Finset.inf'_le (fun p : Fin m × W ↦ min (ε p.1 p.2) T) (Finset.mem_univ (k₀, x_any))
      have hmin : min (ε k₀ x_any) T ≤ T := min_le_right _ _
      linarith
    · have hle : εmin ≤ min (ε k x) T :=
        Finset.inf'_le (fun p : Fin m × W ↦ min (ε p.1 p.2) T) (Finset.mem_univ (k, x))
      have hmin1 : min (ε k x) T ≤ T := min_le_right _ _
      have hmin2 : min (ε k x) T ≤ ε k x := min_le_left _ _
      exact hε_lt k x s ⟨hs.1, hs.2.trans (by linarith)⟩ (hs.2.trans_lt (by linarith))
  obtain ⟨δ, hδ_mem, hδ_lt⟩ := hδ
  have ht₀_pos : 0 < t₀ :=
    lt_of_lt_of_le hδ_mem.1 (le_csSup hAbdd ⟨⟨hδ_mem.1.le, hδ_mem.2⟩, hδ_lt⟩)
  have ht₀_mem : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_le⟩
  have hv_lt_Ico : ∀ k x, ∀ s ∈ Ico 0 t₀, v k x s < 0 := fun k x s hs ↦ by
    obtain ⟨t₁, ht₁A, hst₁⟩ := lt_csSup_iff hAbdd ⟨0, h0A⟩ |>.mp hs.2
    exact ht₁A.2 k x s ⟨hs.1, hst₁.le⟩
  have hv_le_t₀ : ∀ k x, v k x t₀ ≤ 0 := fun k x ↦ by
    have hcont : ContinuousWithinAt (v k x) (Ico 0 t₀) t₀ :=
      (hv_cont k x t₀ ⟨ht₀_pos.le, ht₀_le⟩).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_le))
    have := neBot_nhdsWithin_Ico ht₀_pos
    exact le_of_tendsto hcont.tendsto
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hv_lt_Ico k x s hs).le)
  have hv_lt_t₀ : ∀ k x, v k x t₀ < 0 := by
    have hv_int_lt : ∀ k, ∀ x ∈ D.interior, v k x t₀ < 0 := by
      intro k x hx
      by_contra hnot
      have h0 : v k x t₀ = 0 := le_antisymm (hv_le_t₀ k x) (not_lt.mp hnot)
      obtain ⟨u', hu'⟩ := hineq k
      obtain ⟨hud, huineq⟩ := hu' x hx t₀ ht₀_mem
      have hvd : HasDerivWithinAt (v k x) ((u' x t₀ - α * u k x t₀) * Real.exp (-α * t₀))
          (Icc 0 T) t₀ := by
        convert hasDerivWithinAt_mul_exp (α := -α) hud using 1; ring
      have hv'_nonneg : 0 ≤ (u' x t₀ - α * u k x t₀) * Real.exp (-α * t₀) :=
        derivWithin_nonneg_of_neg_on_Ico ht₀_mem hvd (hv_lt_Ico k x) h0
      have hlap_nonpos : D.diff k * interiorLaplacian D k (fun y ↦ v k y t₀) x ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (D.diff_pos k).le ?_
        rw [interiorLaplacian_apply]
        refine Finset.sum_nonpos fun y _ ↦ ?_
        have hdiff : v k y t₀ - v k x t₀ ≤ 0 := by rw [h0, sub_zero]; exact hv_le_t₀ k y
        exact mul_nonpos_of_nonpos_of_nonneg hdiff
          (div_nonneg (D.isWeight k |>.nonneg y x) (D.meas_pos k x).le)
      have hcoupling : 0 ≤ ∑ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) *
          v l x t₀ := by
        refine Finset.sum_nonneg fun l _ ↦ ?_
        by_cases hlk : l = k
        · subst hlk; simp [h0]
        · simp only [hlk, ↓reduceIte]
          exact mul_nonneg_of_nonpos_of_nonpos (hoff k l (Ne.symm hlk) x hx t₀ ht₀_mem)
            (hv_le_t₀ l x)
      have hsum_eq : (u' x t₀ - α * u k x t₀) * Real.exp (-α * t₀) -
          D.diff k * interiorLaplacian D k (fun y ↦ v k y t₀) x +
          ∑ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) * v l x t₀ =
          (parabolicBoundaryVal D k (u' x t₀) (fun y ↦ u k y t₀) x +
            ∑ l : Fin m, h k l x t₀ * u l x t₀) * Real.exp (-α * t₀) := by
        have hlap_scale : interiorLaplacian D k (fun y ↦ v k y t₀) x =
            interiorLaplacian D k (fun y ↦ u k y t₀) x * Real.exp (-α * t₀) := by
          simp only [interiorLaplacian_apply, v, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
        have hcoup_scale :
            ∑ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) * v l x t₀ =
            (∑ l : Fin m, h k l x t₀ * u l x t₀ + α * u k x t₀) * Real.exp (-α * t₀) := by
          have h1 : ∀ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) * v l x t₀ =
              h k l x t₀ * u l x t₀ * Real.exp (-α * t₀) +
              (if l = k then α * u k x t₀ * Real.exp (-α * t₀) else 0) := fun l ↦ by
            split_ifs with hlk <;> simp [v, hlk] <;> ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.sum_mul]
          ring
        rw [hlap_scale, hcoup_scale, parabolicBoundaryVal_apply]; ring
      have hnonneg : 0 ≤ (parabolicBoundaryVal D k (u' x t₀) (fun y ↦ u k y t₀) x +
          ∑ l : Fin m, h k l x t₀ * u l x t₀) * Real.exp (-α * t₀) := by
        rw [← hsum_eq]; linarith
      have hneg := mul_neg_of_neg_of_pos huineq (Real.exp_pos (-α * t₀))
      linarith
    intro k x
    by_cases hx : x ∈ D.interior
    · exact hv_int_lt k x hx
    · have hbc_k := hbc k x hx t₀ ⟨ht₀_pos.le, ht₀_le⟩
      by_cases hdir : bk k = .dirichlet
      · simp only [hdir, ↓reduceIte] at hbc_k
        exact mul_neg_of_neg_of_pos hbc_k (Real.exp_pos _)
      · simp only [hdir, ↓reduceIte] at hbc_k
        by_contra hnot
        have h0 : v k x t₀ = 0 := le_antisymm (hv_le_t₀ k x) (not_lt.mp hnot)
        have hv_bc : boundaryOp D bk k (fun y ↦ v k y t₀) x =
            boundaryOp D bk k (fun y ↦ u k y t₀) x * Real.exp (-α * t₀) := by
          have hv_eq : (fun y ↦ v k y t₀) = Real.exp (-α * t₀) • (fun y ↦ u k y t₀) := by
            ext y; simp [v, smul_eq_mul, mul_comm]
          rw [hv_eq, boundaryOp_smul, mul_comm]
        have hbc_nonpos : boundaryOp D bk k (fun y ↦ v k y t₀) x ≤ 0 := by
          rw [hv_bc]
          exact mul_nonpos_of_nonpos_of_nonneg hbc_k (Real.exp_pos _).le
        obtain ⟨y₀, hy₀, hwy₀⟩ := D.boundary_adj k x hx
        have hwy₀' : 0 < D.weight k y₀ x := by rw [(D.isWeight k).symm]; exact hwy₀
        have hpos_term : 0 < (v k x t₀ - v k y₀ t₀) * (D.weight k y₀ x / D.meas k x) := by
          rw [h0, zero_sub]
          exact mul_pos (neg_pos.mpr (hv_int_lt k y₀ hy₀)) (div_pos hwy₀' (D.meas_pos k x))
        have hnonneg_term : ∀ y : W,
            0 ≤ (v k x t₀ - v k y t₀) * (D.weight k y x / D.meas k x) := fun y ↦ by
          rw [h0, zero_sub]
          exact mul_nonneg (neg_nonneg.mpr (hv_le_t₀ k y))
            (div_nonneg ((D.isWeight k).nonneg y x) (D.meas_pos k x).le)
        have hstrict : 0 < boundaryOp D bk k (fun y ↦ v k y t₀) x := by
          cases hbk : bk k
          · simp only [boundaryOp_neumannInt _ hbk]
            exact Finset.sum_pos' (fun y _ ↦ hnonneg_term y) ⟨y₀, hy₀, hpos_term⟩
          · simp only [boundaryOp_neumannFull _ hbk]
            exact Finset.sum_pos' (fun y _ ↦ hnonneg_term y) ⟨y₀, Finset.mem_univ y₀, hpos_term⟩
          · exact absurd hbk hdir
        linarith
  have ht₀_eq_T : t₀ = T := by
    by_contra hne
    have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le hne
    have hopen : ∀ k x, ∃ ε > 0, ∀ s ∈ Icc 0 T, |s - t₀| < ε → v k x s < 0 := by
      intro k x
      have hnh : ∀ᶠ s in 𝓝[Icc 0 T] t₀, v k x s < 0 :=
        ((hv_cont k x).continuousWithinAt ⟨ht₀_pos.le, ht₀_le⟩).eventually
          (isOpen_Iio.mem_nhds (hv_lt_t₀ k x))
      rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball (Icc 0 T)).eventually_iff] at hnh
      obtain ⟨ε, hε, hball⟩ := hnh
      exact ⟨ε, hε, fun s hs hlt ↦ hball ⟨by simpa [Real.dist_eq] using hlt, hs⟩⟩
    choose ε hε_pos hε_lt using hopen
    let εmin : ℝ := Finset.univ.inf' hne_pair
      (fun p : Fin m × W ↦ min (ε p.1 p.2) (T - t₀))
    have hεmin_pos : 0 < εmin := by
      rw [Finset.lt_inf'_iff]; intro p _; exact lt_min (hε_pos p.1 p.2) (sub_pos.mpr ht₀_lt)
    have ht₁_le_T : t₀ + εmin / 2 ≤ T := by
      have hle : εmin ≤ min (ε k₀ x_any) (T - t₀) :=
        Finset.inf'_le (fun p : Fin m × W ↦ min (ε p.1 p.2) (T - t₀))
          (Finset.mem_univ (k₀, x_any))
      have hmin : min (ε k₀ x_any) (T - t₀) ≤ T - t₀ := min_le_right _ _
      linarith
    have ht₁A : t₀ + εmin / 2 ∈ A := by
      refine ⟨⟨by linarith, ht₁_le_T⟩, fun k x s hs ↦ ?_⟩
      by_cases hst : s < t₀
      · exact hv_lt_Ico k x s ⟨hs.1, hst⟩
      · have hle_s : t₀ ≤ s := not_lt.mp hst
        by_cases hseq : s = t₀
        · rw [hseq]; exact hv_lt_t₀ k x
        · have hle : εmin ≤ min (ε k x) (T - t₀) :=
            Finset.inf'_le (fun p : Fin m × W ↦ min (ε p.1 p.2) (T - t₀)) (Finset.mem_univ (k, x))
          have hmin : min (ε k x) (T - t₀) ≤ ε k x := min_le_left _ _
          have hs_hi : s ≤ t₀ + εmin / 2 := hs.2
          have hdist : |s - t₀| < ε k x := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle_s)]
            linarith
          exact hε_lt k x s ⟨hs.1, hs.2.trans ht₁_le_T⟩ hdist
    have hlt : t₀ + εmin / 2 ≤ t₀ := le_csSup hAbdd ht₁A
    linarith
  intro k x t ht
  have hv_t : v k x t < 0 := by
    by_cases hlt : t < T
    · rw [← ht₀_eq_T] at hlt
      exact hv_lt_Ico k x t ⟨ht.1, hlt⟩
    · have heq : t = T := le_antisymm ht.2 (not_lt.mp hlt)
      rw [heq, ← ht₀_eq_T]
      exact hv_lt_t₀ k x
  have hmul : v k x t * Real.exp (α * t) < 0 := mul_neg_of_neg_of_pos hv_t (Real.exp_pos _)
  have hu_eq : u k x t = v k x t * Real.exp (α * t) := by
    simp [v, mul_assoc, ← Real.exp_add]
  rwa [hu_eq]

/-- **Lemma 2.1 (, `> 0` form)**: dual strict parabolic maximum principle on `Ω_T`. -/
theorem strict_max_principle_boundary_gt (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {T : ℝ} (hT : 0 < T) {h : Fin m → Fin m → W → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → W → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (u k))
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 < parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t))
    (hinit : ∀ k x, 0 < u k x 0)
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      if bk k = .dirichlet then 0 < u k x t
      else 0 ≤ boundaryOp D bk k (fun y ↦ u k y t) x) :
    ∀ k x, ∀ t ∈ Icc 0 T, 0 < u k x t := by
  have hbc_w : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      if bk k = .dirichlet then -u k x t < 0
      else boundaryOp D bk k (fun y ↦ -u k y t) x ≤ 0 := by
    intro k x hx t ht
    have h1 := hbc k x hx t ht
    by_cases hdir : bk k = .dirichlet
    · simp only [hdir, ↓reduceIte] at h1 ⊢; linarith
    · simp only [hdir, ↓reduceIte] at h1 ⊢
      have heq : (fun y ↦ -u k y t) = -(fun y ↦ u k y t) := rfl
      rw [heq, boundaryOp_neg]; linarith
  have hlt := strict_max_principle_boundary_lt D bk hT hbdd hoff
    (fun k ↦ isTimeC1On_neg (hreg k)) (neg_boundary_ineq_lt D hineq)
    (fun k x ↦ neg_lt_zero.mpr (hinit k x)) hbc_w
  intro k x t ht
  exact neg_lt_zero.mp (hlt k x t ht)

/-- **Theorem 2.2 (, weak `≤ 0` form)**: weak parabolic maximum principle on `Ω_T`. -/
theorem weak_max_principle_boundary_le (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {T : ℝ} (hT : 0 < T) {h : Fin m → Fin m → W → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → W → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (u k))
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t ≤ 0))
    (hinit : ∀ k x, u k x 0 ≤ 0)
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, boundaryOp D bk k (fun y ↦ u k y t) x ≤ 0) :
    ∀ k x, ∀ t ∈ Icc 0 T, u k x t ≤ 0 := by
  obtain ⟨M, hM⟩ := hbdd
  let β : ℝ := (m : ℝ) * max M 0 + 1
  have hβ_sum : ∀ k, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      0 < β + ∑ l : Fin m, h k l x t := by
    intro k x hx t ht
    have hsum_le : ∑ l : Fin m, |h k l x t| ≤ (m : ℝ) * max M 0 := by
      calc ∑ l : Fin m, |h k l x t|
          ≤ ∑ _l : Fin m, max M 0 := Finset.sum_le_sum fun l _ ↦
            (hM k l x hx t ht).trans (le_max_left M 0)
        _ = (m : ℝ) * max M 0 := by simp
    have habs : -∑ l : Fin m, h k l x t ≤ ∑ l : Fin m, |h k l x t| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun l _ ↦ neg_le_abs _
    linarith
  have hpt : ∀ ε : ℝ, 0 < ε → ∀ k x, ∀ t ∈ Icc 0 T, u k x t ≤ ε * Real.exp (β * t) := by
    intro ε hε
    let v : Fin m → W → ℝ → ℝ := fun k x t ↦ u k x t - ε * Real.exp (β * t)
    have hreg_v : ∀ k, IsTimeC1On (D.interior : Set W) T (v k) := fun k ↦ by
      refine ⟨fun x ↦ ((hreg k).1 x).sub
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn), ?_⟩
      obtain ⟨u', hu'cont, hu'd⟩ := (hreg k).2
      refine ⟨fun x t ↦ u' x t - ε * β * Real.exp (β * t), fun x hx ↦ ?_, fun x hx t ht ↦ ?_⟩
      · exact (hu'cont x hx).sub
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn)
      · exact (hu'd x hx t ht).sub hasDerivWithinAt_const_mul_exp
    have hineq_v : ∀ k, ∃ v' : W → ℝ → ℝ,
        (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
          HasDerivWithinAt (v k x) (v' x t) (Icc 0 T) t ∧
          parabolicBoundaryVal D k (v' x t) (fun y ↦ v k y t) x +
            ∑ l : Fin m, h k l x t * v l x t < 0) := by
      intro k
      obtain ⟨u', hu'⟩ := hineq k
      refine ⟨fun x t ↦ u' x t - ε * β * Real.exp (β * t), fun x hx t ht ↦ ?_⟩
      obtain ⟨hud, huineq⟩ := hu' x hx t ht
      refine ⟨hud.sub hasDerivWithinAt_const_mul_exp, ?_⟩
      have hlap : interiorLaplacian D k (fun y ↦ v k y t) x =
          interiorLaplacian D k (fun y ↦ u k y t) x := by
        simp only [interiorLaplacian_apply, v]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
      have heq : parabolicBoundaryVal D k (u' x t - ε * β * Real.exp (β * t))
          (fun y ↦ v k y t) x + ∑ l : Fin m, h k l x t * v l x t =
          (parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
            ∑ l : Fin m, h k l x t * u l x t) -
          ε * Real.exp (β * t) * (β + ∑ l : Fin m, h k l x t) := by
        rw [parabolicBoundaryVal_apply, hlap, parabolicBoundaryVal_apply]
        have hsum : ∑ l : Fin m, h k l x t * v l x t =
            ∑ l : Fin m, h k l x t * u l x t -
              ε * Real.exp (β * t) * ∑ l : Fin m, h k l x t := by
          simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
        rw [hsum]; ring
      rw [heq]
      have hpos := mul_pos (mul_pos hε (Real.exp_pos (β * t))) (hβ_sum k x hx t ht)
      linarith
    have hinit_v : ∀ k x, v k x 0 < 0 := fun k x ↦ by
      simp only [v, mul_zero, Real.exp_zero, mul_one]; linarith [hinit k x]
    have hbc_v : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
        if bk k = .dirichlet then v k x t < 0
        else boundaryOp D bk k (fun y ↦ v k y t) x ≤ 0 := by
      intro k x hx t ht
      have h1 := hbc k x hx t ht
      by_cases hdir : bk k = .dirichlet
      · simp only [hdir, ↓reduceIte, boundaryOp_dirichlet _ hdir] at h1 ⊢
        have hexp : 0 < ε * Real.exp (β * t) := mul_pos hε (Real.exp_pos _)
        simp only [v]; linarith
      · simp only [hdir, ↓reduceIte]
        have hconst : (fun y ↦ v k y t) =
            (fun y ↦ u k y t) - (fun _ ↦ ε * Real.exp (β * t)) := rfl
        rw [hconst, boundaryOp_sub]
        have hneu : bk k = .neumannInt ∨ bk k = .neumannFull := by
          cases hbk : bk k <;> simp_all
        rw [boundaryOp_const_neumann D hneu, sub_zero]
        exact h1
    have hlt :=
      strict_max_principle_boundary_lt D bk hT ⟨M, hM⟩ hoff hreg_v hineq_v hinit_v hbc_v
    intro k x t ht
    exact sub_lt_zero.mp (hlt k x t ht) |>.le
  intro k x t ht
  by_contra hnot
  have hpos : 0 < u k x t := not_le.mp hnot
  have hle := hpt (u k x t / (2 * Real.exp (β * t)))
    (div_pos hpos (mul_pos two_pos (Real.exp_pos (β * t)))) k x t ht
  have heq : u k x t / (2 * Real.exp (β * t)) * Real.exp (β * t) = u k x t / 2 := by
    field_simp [(Real.exp_pos (β * t)).ne']
  rw [heq] at hle
  linarith

/-- **Theorem 2.2 (, weak `≥ 0` form)**: dual weak parabolic maximum principle. -/
theorem weak_max_principle_boundary_ge (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {T : ℝ} (hT : 0 < T) {h : Fin m → Fin m → W → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → W → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (u k))
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 ≤ parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t))
    (hinit : ∀ k x, 0 ≤ u k x 0)
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, 0 ≤ boundaryOp D bk k (fun y ↦ u k y t) x) :
    ∀ k x, ∀ t ∈ Icc 0 T, 0 ≤ u k x t := by
  have hbc_w : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      boundaryOp D bk k (fun y ↦ -u k y t) x ≤ 0 := fun k x hx t ht ↦ by
    have heq : (fun y ↦ -u k y t) = -(fun y ↦ u k y t) := rfl
    rw [heq, boundaryOp_neg]
    exact neg_nonpos.mpr (hbc k x hx t ht)
  have hle := weak_max_principle_boundary_le D bk hT hbdd hoff
    (fun k ↦ isTimeC1On_neg (hreg k)) (neg_boundary_ineq_le D hineq)
    (fun k x ↦ neg_nonpos.mpr (hinit k x)) hbc_w
  intro k x t ht
  exact neg_nonpos.mp (hle k x t ht)

/-- **Theorem 2.2 (, strong `< 0` form)**: if component `i` additionally satisfies
`u_i(·, 0) ≢ 0` on `W`, then `u_i < 0` on `W × (0, T]` under Neumann boundary conditions and on
`Ω × (0, T]` under Dirichlet boundary conditions. -/
theorem strong_max_principle_boundary_lt (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {T : ℝ} (hT : 0 < T) {h : Fin m → Fin m → W → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → W → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (u k))
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t ≤ 0))
    (hinit : ∀ k x, u k x 0 ≤ 0)
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, boundaryOp D bk k (fun y ↦ u k y t) x ≤ 0)
    (i : Fin m) (hnontriv : ∃ x : W, u i x 0 ≠ 0) :
    ∀ x : W, ∀ t ∈ Ioc 0 T,
      (bk i = .dirichlet → x ∈ D.interior → u i x t < 0) ∧
      (bk i ≠ .dirichlet → u i x t < 0) := by
  have hle : ∀ k x, ∀ t ∈ Icc 0 T, u k x t ≤ 0 :=
    weak_max_principle_boundary_le D bk hT hbdd hoff hreg hineq hinit hbc
  obtain ⟨M, hM⟩ := hbdd
  have ⟨x_any, _⟩ := hnontriv
  let dmax : ℝ := Finset.univ.sup' ⟨x_any, Finset.mem_univ _⟩
    (fun x : W ↦ ∑ y : W, D.weight i y x / D.meas i x)
  let K : ℝ := max M 0 + D.diff i * max dmax 0 + 1
  obtain ⟨u', hu'⟩ := hineq i
  have hanti : ∀ x ∈ D.interior, AntitoneOn (fun t ↦ u i x t * Real.exp (K * t)) (Icc 0 T) := by
    intro x hx
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t ↦ (u' x t + K * u i x t) * Real.exp (K * t))
      (((hreg i).1 x).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
      ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hasDerivWithinAt_mul_exp (hu' x hx t ⟨ht.1, ht.2.le⟩).1).mono Ioo_subset_Icc_self
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_, hpar⟩ := hu' x hx t ⟨ht.1, ht.2.le⟩
      have hdiag_le : D.diff i * (∑ y : W, D.weight i y x / D.meas i x) + h i i x t ≤ K := by
        have h1 : h i i x t ≤ max M 0 :=
          (le_abs_self _).trans ((hM i i x hx t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
        have h2 : ∑ y : W, D.weight i y x / D.meas i x ≤ max dmax 0 :=
          (Finset.le_sup' (fun z : W ↦ ∑ y : W, D.weight i y z / D.meas i z)
            (Finset.mem_univ x)).trans (le_max_left _ _)
        linarith [mul_le_mul_of_nonneg_left h2 (D.diff_pos i).le]
      have hoff_nonpos : 0 ≤ ∑ l ∈ Finset.univ.erase i, h i l x t * u l x t :=
        Finset.sum_nonneg fun l hl ↦
          mul_nonneg_of_nonpos_of_nonpos
            (hoff i l (Finset.mem_erase.mp hl).1.symm x hx t ⟨ht.1, ht.2.le⟩)
            (hle l x t ⟨ht.1.le, ht.2.le⟩)
      have hscalar : u' x t - D.diff i * interiorLaplacian D i (fun y ↦ u i y t) x +
          h i i x t * u i x t ≤ 0 := by
        rw [parabolicBoundaryVal_apply] at hpar
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ h i l x t * u l x t) (Finset.mem_univ i)]
          at hpar
        linarith
      have hnbr_nonpos : D.diff i * ∑ y : W, u i y t * (D.weight i y x / D.meas i x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (D.diff_pos i).le <| Finset.sum_nonpos fun y _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hle i y t ⟨ht.1.le, ht.2.le⟩)
            (div_nonneg ((D.isWeight i).nonneg y x) (D.meas_pos i x).le)
      have hlap_split : interiorLaplacian D i (fun y ↦ u i y t) x =
          (∑ y : W, u i y t * (D.weight i y x / D.meas i x)) -
          u i x t * ∑ y : W, D.weight i y x / D.meas i x := by
        simp only [interiorLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hlap_split] at hscalar
      have hineq_deriv : u' x t + K * u i x t ≤
          (K - (D.diff i * ∑ y : W, D.weight i y x / D.meas i x + h i i x t)) * u i x t := by
        linarith
      have hrhs_nonpos :
          (K - (D.diff i * ∑ y : W, D.weight i y x / D.meas i x + h i i x t)) * u i x t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdiag_le) (hle i x t ⟨ht.1.le, ht.2.le⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (hineq_deriv.trans hrhs_nonpos) (Real.exp_pos _).le
  have hzero_up_to : ∀ t₀ ∈ Ioc 0 T, ∀ x ∈ D.interior, u i x t₀ = 0 →
      ∀ t ∈ Icc 0 t₀, u i x t = 0 := by
    intro t₀ ht₀ x hx hx0 t ht
    have hmono := (hanti x hx) ⟨ht.1, ht.2.trans ht₀.2⟩ ⟨ht₀.1.le, ht₀.2⟩ ht.2
    dsimp only at hmono
    rw [hx0, zero_mul] at hmono
    have hu_le : u i x t * Real.exp (K * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hle i x t ⟨ht.1, ht.2.trans ht₀.2⟩) (Real.exp_pos _).le
    have hmul0 : u i x t * Real.exp (K * t) = 0 := le_antisymm hu_le hmono
    exact (mul_eq_zero.mp hmul0).resolve_right (Real.exp_pos _).ne'
  have hzero_nbr : ∀ t₀ ∈ Ioc 0 T, ∀ x ∈ D.interior, (∀ t ∈ Icc 0 t₀, u i x t = 0) →
      ∀ y : W, 0 < D.weight i y x → ∀ t ∈ Icc 0 t₀, u i y t = 0 := by
    intro t₀ ht₀ x hx hxzero y hyw
    have hderiv0 : ∀ t ∈ Ioc 0 t₀, u' x t = 0 := by
      intro t ht
      have hdx : HasDerivWithinAt (u i x) (u' x t) (Icc 0 t₀) t :=
        (hu' x hx t ⟨ht.1, ht.2.trans ht₀.2⟩).1.mono (Icc_subset_Icc_right ht₀.2)
      have hdx' : HasDerivWithinAt (u i x) 0 (Icc 0 t₀) t :=
        (hasDerivWithinAt_const t (Icc 0 t₀) 0).congr hxzero (hxzero t ⟨ht.1.le, ht.2⟩)
      exact (uniqueDiffOn_Icc ht₀.1 t ⟨ht.1.le, ht.2⟩).eq_deriv (Icc 0 t₀) hdx hdx'
    have hy_Ioc : ∀ t ∈ Ioc 0 t₀, u i y t = 0 := by
      intro t ht
      obtain ⟨_, hpar⟩ := hu' x hx t ⟨ht.1, ht.2.trans ht₀.2⟩
      rw [parabolicBoundaryVal_apply] at hpar
      have hxt : u i x t = 0 := hxzero t ⟨ht.1.le, ht.2⟩
      have hderivt : u' x t = 0 := hderiv0 t ht
      have hsum_nonpos : ∑ l : Fin m, h i l x t * u l x t ≥ 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ h i l x t * u l x t) (Finset.mem_univ i)]
        rw [hxt, mul_zero, zero_add]
        refine Finset.sum_nonneg fun l hl ↦ ?_
        exact mul_nonneg_of_nonpos_of_nonpos
          (hoff i l (Finset.mem_erase.mp hl).1.symm x hx t ⟨ht.1, ht.2.trans ht₀.2⟩)
          (hle l x t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
      have hlap_eq : interiorLaplacian D i (fun z ↦ u i z t) x =
          ∑ z : W, u i z t * (D.weight i z x / D.meas i x) := by
        simp only [interiorLaplacian_apply, hxt, sub_zero]
      have hdiff_nonneg : 0 ≤ D.diff i * ∑ z : W, u i z t * (D.weight i z x / D.meas i x) := by
        rw [hderivt, hlap_eq] at hpar
        linarith
      have hsum_nonneg : 0 ≤ ∑ z : W, u i z t * (D.weight i z x / D.meas i x) :=
        nonneg_of_mul_nonneg_right hdiff_nonneg (D.diff_pos i)
      have hsum_nonpos2 : ∑ z : W, u i z t * (D.weight i z x / D.meas i x) ≤ 0 :=
        Finset.sum_nonpos fun z _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hle i z t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
            (div_nonneg ((D.isWeight i).nonneg z x) (D.meas_pos i x).le)
      have hsum_zero : ∑ z : W, (-u i z t) * (D.weight i z x / D.meas i x) = 0 := by
        have heq : ∑ z : W, (-u i z t) * (D.weight i z x / D.meas i x) =
            -∑ z : W, u i z t * (D.weight i z x / D.meas i x) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq, le_antisymm hsum_nonpos2 hsum_nonneg, neg_zero]
      have hterm0 : (-u i y t) * (D.weight i y x / D.meas i x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
          mul_nonneg (neg_nonneg.mpr (hle i z t ⟨ht.1.le, ht.2.trans ht₀.2⟩))
            (div_nonneg ((D.isWeight i).nonneg z x) (D.meas_pos i x).le)).mp hsum_zero y
          (Finset.mem_univ y)
      have hneg0 : -u i y t = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (div_pos hyw (D.meas_pos i x)).ne'
      linarith
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hcont : ContinuousWithinAt (u i y) (Ioc 0 t₀) 0 :=
        ((hreg i).1 y 0 ⟨le_rfl, hT.le⟩).mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht₀.2))
      have := neBot_nhdsWithin_Ioc ht₀.1
      exact tendsto_nhds_unique (hcont.tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact hy_Ioc s hs)) tendsto_const_nhds
    · exact hy_Ioc t ⟨htpos, ht.2⟩
  have hzero_all_interior : ∀ t₀ ∈ Ioc 0 T, ∀ x₀ ∈ D.interior, u i x₀ t₀ = 0 → False := by
    intro t₀ ht₀ x₀ hx₀ h0
    have hprop : ∀ y ∈ D.interior, ∀ t ∈ Icc 0 t₀, u i y t = 0 := by
      intro y hy
      obtain ⟨w⟩ := (D.interior_connected i) ⟨x₀, hx₀⟩ ⟨y, hy⟩
      have hind : ∀ {a b : D.interior},
          ((WeightedGraph.supportGraph (D.weight i) (D.isWeight i)).induce
            (D.interior : Set W)).Walk a b →
          (∀ t ∈ Icc 0 t₀, u i a.1 t = 0) → ∀ t ∈ Icc 0 t₀, u i b.1 t = 0 := by
        intro a b p
        induction p with
        | nil => intro ha; exact ha
        | @cons a b c hadj _ ih =>
          intro ha
          have hwa : 0 < D.weight i b.1 a.1 := by
            rw [(D.isWeight i).symm]
            exact (WeightedGraph.supportGraph_adj (D.weight i) (D.isWeight i) a.1 b.1).mp hadj
          exact ih (hzero_nbr t₀ ht₀ a.1 a.2 ha b.1 hwa)
      exact hind w (hzero_up_to t₀ ht₀ x₀ hx₀ h0)
    obtain ⟨xw, hxw⟩ := hnontriv
    by_cases hxwΩ : xw ∈ D.interior
    · exact hxw (hprop xw hxwΩ 0 ⟨le_rfl, ht₀.1.le⟩)
    · obtain ⟨y, hy, hwy⟩ := D.boundary_adj i xw hxwΩ
      exact hxw (hzero_nbr t₀ ht₀ y hy (hprop y hy) xw hwy 0 ⟨le_rfl, ht₀.1.le⟩)
  intro x t ht
  refine ⟨fun _ hx ↦ lt_of_le_of_ne (hle i x t ⟨ht.1.le, ht.2⟩)
    (fun heq ↦ hzero_all_interior t ht x hx heq), fun hndir ↦ ?_⟩
  by_cases hx : x ∈ D.interior
  · exact lt_of_le_of_ne (hle i x t ⟨ht.1.le, ht.2⟩) (fun heq ↦ hzero_all_interior t ht x hx heq)
  · by_contra hnot
    have h0 : u i x t = 0 := le_antisymm (hle i x t ⟨ht.1.le, ht.2⟩) (not_lt.mp hnot)
    have hbc_i := hbc i x hx t ⟨ht.1.le, ht.2⟩
    obtain ⟨y₀, hy₀, hwy₀⟩ := D.boundary_adj i x hx
    have hwy₀' : 0 < D.weight i y₀ x := by rw [(D.isWeight i).symm]; exact hwy₀
    have hy₀_lt : u i y₀ t < 0 :=
      lt_of_le_of_ne (hle i y₀ t ⟨ht.1.le, ht.2⟩) (fun heq ↦ hzero_all_interior t ht y₀ hy₀ heq)
    have hpos_term : 0 < (u i x t - u i y₀ t) * (D.weight i y₀ x / D.meas i x) := by
      rw [h0, zero_sub]
      exact mul_pos (neg_pos.mpr hy₀_lt) (div_pos hwy₀' (D.meas_pos i x))
    have hnonneg_term : ∀ y : W,
        0 ≤ (u i x t - u i y t) * (D.weight i y x / D.meas i x) := fun y ↦ by
      rw [h0, zero_sub]
      exact mul_nonneg (neg_nonneg.mpr (hle i y t ⟨ht.1.le, ht.2⟩))
        (div_nonneg ((D.isWeight i).nonneg y x) (D.meas_pos i x).le)
    have hstrict : 0 < boundaryOp D bk i (fun y ↦ u i y t) x := by
      cases hbk : bk i
      · simp only [boundaryOp_neumannInt _ hbk]
        exact Finset.sum_pos' (fun y _ ↦ hnonneg_term y) ⟨y₀, hy₀, hpos_term⟩
      · simp only [boundaryOp_neumannFull _ hbk]
        exact Finset.sum_pos' (fun y _ ↦ hnonneg_term y) ⟨y₀, Finset.mem_univ y₀, hpos_term⟩
      · exact absurd hbk hndir
    linarith

/-- **Theorem 2.2 (, strong `> 0` form)**: dual strong parabolic maximum principle. -/
theorem strong_max_principle_boundary_gt (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    {T : ℝ} (hT : 0 < T) {h : Fin m → Fin m → W → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → W → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On (D.interior : Set W) T (u k))
    (hineq : ∀ k, ∃ u' : W → ℝ → ℝ,
      (∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 ≤ parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t))
    (hinit : ∀ k x, 0 ≤ u k x 0)
    (hbc : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T, 0 ≤ boundaryOp D bk k (fun y ↦ u k y t) x)
    (i : Fin m) (hnontriv : ∃ x : W, u i x 0 ≠ 0) :
    ∀ x : W, ∀ t ∈ Ioc 0 T,
      (bk i = .dirichlet → x ∈ D.interior → 0 < u i x t) ∧
      (bk i ≠ .dirichlet → 0 < u i x t) := by
  have hbc_w : ∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      boundaryOp D bk k (fun y ↦ -u k y t) x ≤ 0 := fun k x hx t ht ↦ by
    have heq : (fun y ↦ -u k y t) = -(fun y ↦ u k y t) := rfl
    rw [heq, boundaryOp_neg]
    exact neg_nonpos.mpr (hbc k x hx t ht)
  obtain ⟨xn, hxn⟩ := hnontriv
  have hstr := strong_max_principle_boundary_lt D bk hT hbdd hoff
    (fun k ↦ isTimeC1On_neg (hreg k)) (neg_boundary_ineq_le D hineq)
    (fun k x ↦ neg_nonpos.mpr (hinit k x)) hbc_w i ⟨xn, neg_ne_zero.mpr hxn⟩
  intro x t ht
  exact ⟨fun hd hx ↦ neg_lt_zero.mp ((hstr x t ht).1 hd hx),
    fun hnd ↦ neg_lt_zero.mp ((hstr x t ht).2 hnd)⟩

/-- **Counterexample to the literal `\forall k` reading of `Theorem \ref{bj}`**
(`sy1019.tex:360`): on a two-vertex path `W = Fin 2` (`Ω = {0}`, `∂Ω = {1}`) with two decoupled
components (`h = 0`) and full-graph Neumann boundary conditions `\eqref{2,3}` (`bk = fun _ ↦
.neumannFull`), the stationary profile `u 0 x t = -1`, `u 1 x t = 0` satisfies all parabolic and
boundary inequalities of `Theorem \ref{bj}` with `u 0 0 0 = -1 ≠ 0`, yet `u 1 x t = 0` fails
`u 1 x t < 0` on the interior `Ω × (0, T]` (and hence on `\bar{Ω} × (0, T]`). This justifies
restricting the strong maximum principle conclusion in `strong_max_principle_boundary_lt` to the
nontrivial component `i`. -/
theorem counterexample_theorem_2_2_all_components :
    ∃ (D : BoundaryGraphData (Fin 2) 2)
      (h : Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ) (u : Fin 2 → Fin 2 → ℝ → ℝ),
      (∃ M : ℝ, ∀ k l, ∀ x ∈ D.interior, ∀ t ∈ Ioc (0 : ℝ) 1, |h k l x t| ≤ M) ∧
      (∀ k l, k ≠ l → ∀ x ∈ D.interior, ∀ t ∈ Ioc (0 : ℝ) 1, h k l x t ≤ 0) ∧
      (∀ k, IsTimeC1On (D.interior : Set (Fin 2)) 1 (u k)) ∧
      (∀ k, ∃ u' : Fin 2 → ℝ → ℝ,
        (∀ x ∈ D.interior, ∀ t ∈ Ioc (0 : ℝ) 1,
          HasDerivWithinAt (u k x) (u' x t) (Icc 0 1) t ∧
          parabolicBoundaryVal D k (u' x t) (fun y ↦ u k y t) x +
            ∑ l : Fin 2, h k l x t * u l x t ≤ 0)) ∧
      (∀ k x, u k x 0 ≤ 0) ∧
      (∀ k, ∀ x ∉ D.interior, ∀ t ∈ Icc (0 : ℝ) 1,
        boundaryOp D (fun _ ↦ .neumannFull) k (fun y ↦ u k y t) x ≤ 0) ∧
      (∃ i : Fin 2, ∃ x : Fin 2, u i x 0 ≠ 0) ∧
      ¬ (∀ k : Fin 2, ∀ x ∈ D.interior, ∀ t ∈ Ioc (0 : ℝ) 1, u k x t < 0) := by
  let w : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x ≠ y then 1 else 0
  have hw : WeightedGraph.IsGraphWeight w := by
    rw [WeightedGraph.isGraphWeight_finite_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> norm_num [w]
    · fin_cases x <;> fin_cases y <;> norm_num [w]
    · fin_cases x <;> norm_num [w]
  let intSet : Finset (Fin 2) := {0}
  have h0_int : (0 : Fin 2) ∈ intSet := by decide
  let D : BoundaryGraphData (Fin 2) 2 :=
    { interior := intSet
      interior_nonempty := ⟨0, h0_int⟩
      boundary_nonempty := ⟨1, by decide⟩
      weight := fun _ ↦ w
      meas := fun _ _ ↦ 1
      diff := fun _ ↦ 1
      isWeight := fun _ ↦ hw
      meas_pos := fun _ _ ↦ zero_lt_one
      diff_pos := fun _ ↦ zero_lt_one
      boundary_adj := fun _ z hz ↦ by
        fin_cases z
        · exact absurd h0_int hz
        · exact ⟨0, h0_int, by norm_num [w]⟩
      interior_connected := fun _ ↦ by
        have : Nonempty (intSet : Set (Fin 2)) := ⟨⟨0, h0_int⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        fin_cases a <;> fin_cases b <;> simp [intSet] at ha hb ⊢ }
  have h0D : (0 : Fin 2) ∈ D.interior := h0_int
  let u : Fin 2 → Fin 2 → ℝ → ℝ := fun k _ _ ↦ if k = 0 then -1 else 0
  refine ⟨D, fun _ _ _ _ ↦ 0, u, ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩,
    fun _ _ _ _ _ _ _ ↦ le_rfl,
    fun k ↦ ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩,
    fun k ↦ ⟨fun _ _ ↦ 0, fun x _ t _ ↦ ⟨hasDerivWithinAt_const _ _ _, ?_⟩⟩,
    fun k _ ↦ by fin_cases k <;> norm_num [u],
    fun k x _ t _ ↦ by rw [boundaryOp_const_neumann D (Or.inr rfl)],
    ⟨0, 0, by norm_num [u]⟩, fun hall ↦ ?_⟩
  · fin_cases k <;> simp [parabolicBoundaryVal_apply, interiorLaplacian_apply, u]
  · have hlt := hall 1 0 h0D 1 ⟨zero_lt_one, le_rfl⟩
    norm_num [u] at hlt

end BoundaryMaxPrinciple

/-! ### Maximum Principle on Whole Graphs (`Lemma \ref{23}`, `Theorem \ref{1.4}`) -/

section WholeMaxPrinciple

variable {V : Type*} [Fintype V] {m : ℕ}

/-- **Lemma 2.3 (, `< 0` form)**: strict parabolic maximum principle on whole finite
graphs `V_T` without boundary. -/
theorem strict_max_principle_whole_lt (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    {h : Fin m → Fin m → V → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x : V, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x : V, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → V → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On Set.univ T (u k))
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t < 0))
    (hinit : ∀ k x, u k x 0 < 0) :
    ∀ k x, ∀ t ∈ Icc 0 T, u k x t < 0 := by
  by_cases hm : m = 0
  · subst hm; intro k; exact Fin.elim0 k
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  obtain ⟨x_any⟩ := (D.connected ⟨0, hm_pos⟩).nonempty
  have hne_pair : (Finset.univ : Finset (Fin m × V)).Nonempty :=
    ⟨(⟨0, hm_pos⟩, x_any), Finset.mem_univ _⟩
  obtain ⟨M, hM⟩ := hbdd
  let α : ℝ := max M 0 + 1
  let v : Fin m → V → ℝ → ℝ := fun k x t ↦ u k x t * Real.exp (-α * t)
  have hv_cont : ∀ k x, ContinuousOn (v k x) (Icc 0 T) := fun k x ↦
    ((hreg k).1 x).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hv_init : ∀ k x, v k x 0 < 0 := fun k x ↦ by simpa [v] using hinit k x
  let A : Set ℝ := {t : ℝ | t ∈ Icc 0 T ∧ ∀ k x, ∀ s ∈ Icc 0 t, v k x s < 0}
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT.le⟩, fun k x s hs ↦ by
    rw [le_antisymm hs.2 hs.1]; exact hv_init k x⟩
  have hAbdd : BddAbove A := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup A
  have ht₀_le : t₀ ≤ T := csSup_le ⟨0, h0A⟩ fun _ ht ↦ ht.1.2
  have hδ : ∃ δ ∈ Ioc 0 T, ∀ k x, ∀ s ∈ Icc 0 δ, v k x s < 0 := by
    have hopen : ∀ k x, ∃ ε > 0, ∀ s ∈ Icc 0 T, s < ε → v k x s < 0 := by
      intro k x
      have hnh : ∀ᶠ s in 𝓝[Icc 0 T] 0, v k x s < 0 :=
        ((hv_cont k x).continuousWithinAt ⟨le_rfl, hT.le⟩).eventually
          (isOpen_Iio.mem_nhds (hv_init k x))
      rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball (Icc 0 T)).eventually_iff] at hnh
      obtain ⟨ε, hε, hball⟩ := hnh
      refine ⟨ε, hε, fun s hs hlt ↦ hball ⟨?_, hs⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hlt
    choose ε hε_pos hε_lt using hopen
    let εmin : ℝ := Finset.univ.inf' hne_pair
      (fun p : Fin m × V ↦ min (ε p.1 p.2) T)
    have hεmin_pos : 0 < εmin := by
      rw [Finset.lt_inf'_iff]; intro p _; exact lt_min (hε_pos p.1 p.2) hT
    refine ⟨εmin / 2, ⟨by linarith, ?_⟩, fun k x s hs ↦ ?_⟩
    · have hle : εmin ≤ min (ε ⟨0, hm_pos⟩ x_any) T :=
        Finset.inf'_le (fun p : Fin m × V ↦ min (ε p.1 p.2) T)
          (Finset.mem_univ ((⟨0, hm_pos⟩ : Fin m), x_any))
      linarith [min_le_right (ε ⟨0, hm_pos⟩ x_any) T]
    · have hle : εmin ≤ min (ε k x) T :=
        Finset.inf'_le (fun p : Fin m × V ↦ min (ε p.1 p.2) T) (Finset.mem_univ (k, x))
      exact hε_lt k x s ⟨hs.1, hs.2.trans (by linarith [min_le_right (ε k x) T])⟩
        (hs.2.trans_lt (by linarith [min_le_left (ε k x) T]))
  obtain ⟨δ, hδ_mem, hδ_lt⟩ := hδ
  have ht₀_pos : 0 < t₀ :=
    lt_of_lt_of_le hδ_mem.1 (le_csSup hAbdd ⟨⟨hδ_mem.1.le, hδ_mem.2⟩, hδ_lt⟩)
  have ht₀_mem : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_le⟩
  have hv_lt_Ico : ∀ k x, ∀ s ∈ Ico 0 t₀, v k x s < 0 := fun k x s hs ↦ by
    obtain ⟨t₁, ht₁A, hst₁⟩ := lt_csSup_iff hAbdd ⟨0, h0A⟩ |>.mp hs.2
    exact ht₁A.2 k x s ⟨hs.1, hst₁.le⟩
  have hv_le_t₀ : ∀ k x, v k x t₀ ≤ 0 := fun k x ↦ by
    have hcont : ContinuousWithinAt (v k x) (Ico 0 t₀) t₀ :=
      (hv_cont k x t₀ ⟨ht₀_pos.le, ht₀_le⟩).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_le))
    have := neBot_nhdsWithin_Ico ht₀_pos
    exact le_of_tendsto hcont.tendsto
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hv_lt_Ico k x s hs).le)
  have hv_lt_t₀ : ∀ k x, v k x t₀ < 0 := by
    intro k x
    by_contra hnot
    have h0 : v k x t₀ = 0 := le_antisymm (hv_le_t₀ k x) (not_lt.mp hnot)
    obtain ⟨u', hu'⟩ := hineq k
    obtain ⟨hud, huineq⟩ := hu' x t₀ ht₀_mem
    have hvd : HasDerivWithinAt (v k x) ((u' x t₀ - α * u k x t₀) * Real.exp (-α * t₀))
        (Icc 0 T) t₀ := by
      convert hasDerivWithinAt_mul_exp (α := -α) hud using 1; ring
    have hv'_nonneg : 0 ≤ (u' x t₀ - α * u k x t₀) * Real.exp (-α * t₀) :=
      derivWithin_nonneg_of_neg_on_Ico ht₀_mem hvd (hv_lt_Ico k x) h0
    have hlap_nonpos : D.diff k * wholeLaplacian D k (fun y ↦ v k y t₀) x ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (D.diff_pos k).le ?_
      rw [wholeLaplacian_apply]
      refine Finset.sum_nonpos fun y _ ↦ ?_
      have hdiff : v k y t₀ - v k x t₀ ≤ 0 := by rw [h0, sub_zero]; exact hv_le_t₀ k y
      exact mul_nonpos_of_nonpos_of_nonneg hdiff
        (div_nonneg (D.isWeight k |>.nonneg y x) (D.meas_pos k x).le)
    have hcoupling : 0 ≤ ∑ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) *
        v l x t₀ := by
      refine Finset.sum_nonneg fun l _ ↦ ?_
      by_cases hlk : l = k
      · subst hlk; simp [h0]
      · simp only [hlk, ↓reduceIte]
        exact mul_nonneg_of_nonpos_of_nonpos (hoff k l (Ne.symm hlk) x t₀ ht₀_mem) (hv_le_t₀ l x)
    have hsum_eq : (u' x t₀ - α * u k x t₀) * Real.exp (-α * t₀) -
        D.diff k * wholeLaplacian D k (fun y ↦ v k y t₀) x +
        ∑ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) * v l x t₀ =
        (parabolicWholeVal D k (u' x t₀) (fun y ↦ u k y t₀) x +
          ∑ l : Fin m, h k l x t₀ * u l x t₀) * Real.exp (-α * t₀) := by
      have hlap_scale : wholeLaplacian D k (fun y ↦ v k y t₀) x =
          wholeLaplacian D k (fun y ↦ u k y t₀) x * Real.exp (-α * t₀) := by
        simp only [wholeLaplacian_apply, v, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
      have hcoup_scale :
          ∑ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) * v l x t₀ =
          (∑ l : Fin m, h k l x t₀ * u l x t₀ + α * u k x t₀) * Real.exp (-α * t₀) := by
        have h1 : ∀ l : Fin m, (if l = k then h k k x t₀ + α else h k l x t₀) * v l x t₀ =
            h k l x t₀ * u l x t₀ * Real.exp (-α * t₀) +
            (if l = k then α * u k x t₀ * Real.exp (-α * t₀) else 0) := fun l ↦ by
          split_ifs with hlk <;> simp [v, hlk] <;> ring
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_mul]
        ring
      rw [hlap_scale, hcoup_scale, parabolicWholeVal_apply]; ring
    have hnonneg : 0 ≤ (parabolicWholeVal D k (u' x t₀) (fun y ↦ u k y t₀) x +
        ∑ l : Fin m, h k l x t₀ * u l x t₀) * Real.exp (-α * t₀) := by
      rw [← hsum_eq]; linarith
    have hneg := mul_neg_of_neg_of_pos huineq (Real.exp_pos (-α * t₀))
    linarith
  have ht₀_eq_T : t₀ = T := by
    by_contra hne
    have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le hne
    have hopen : ∀ k x, ∃ ε > 0, ∀ s ∈ Icc 0 T, |s - t₀| < ε → v k x s < 0 := by
      intro k x
      have hnh : ∀ᶠ s in 𝓝[Icc 0 T] t₀, v k x s < 0 :=
        ((hv_cont k x).continuousWithinAt ⟨ht₀_pos.le, ht₀_le⟩).eventually
          (isOpen_Iio.mem_nhds (hv_lt_t₀ k x))
      rw [(nhdsWithin_hasBasis Metric.nhds_basis_ball (Icc 0 T)).eventually_iff] at hnh
      obtain ⟨ε, hε, hball⟩ := hnh
      exact ⟨ε, hε, fun s hs hlt ↦ hball ⟨by simpa [Real.dist_eq] using hlt, hs⟩⟩
    choose ε hε_pos hε_lt using hopen
    let εmin : ℝ := Finset.univ.inf' hne_pair
      (fun p : Fin m × V ↦ min (ε p.1 p.2) (T - t₀))
    have hεmin_pos : 0 < εmin := by
      rw [Finset.lt_inf'_iff]; intro p _; exact lt_min (hε_pos p.1 p.2) (sub_pos.mpr ht₀_lt)
    let k₀ : Fin m := ⟨0, hm_pos⟩
    have ht₁_le_T : t₀ + εmin / 2 ≤ T := by
      have hle : εmin ≤ min (ε k₀ x_any) (T - t₀) :=
        Finset.inf'_le (fun p : Fin m × V ↦ min (ε p.1 p.2) (T - t₀))
          (Finset.mem_univ (k₀, x_any))
      have hmin : min (ε k₀ x_any) (T - t₀) ≤ T - t₀ := min_le_right _ _
      linarith
    have ht₁A : t₀ + εmin / 2 ∈ A := by
      refine ⟨⟨by linarith, ht₁_le_T⟩, fun k x s hs ↦ ?_⟩
      by_cases hst : s < t₀
      · exact hv_lt_Ico k x s ⟨hs.1, hst⟩
      · have hle_s : t₀ ≤ s := not_lt.mp hst
        by_cases hseq : s = t₀
        · rw [hseq]; exact hv_lt_t₀ k x
        · have hle : εmin ≤ min (ε k x) (T - t₀) :=
            Finset.inf'_le (fun p : Fin m × V ↦ min (ε p.1 p.2) (T - t₀)) (Finset.mem_univ (k, x))
          have hmin : min (ε k x) (T - t₀) ≤ ε k x := min_le_left _ _
          have hs_hi : s ≤ t₀ + εmin / 2 := hs.2
          have hdist : |s - t₀| < ε k x := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle_s)]
            linarith
          exact hε_lt k x s ⟨hs.1, hs.2.trans ht₁_le_T⟩ hdist
    have hlt : t₀ + εmin / 2 ≤ t₀ := le_csSup hAbdd ht₁A
    linarith
  intro k x t ht
  have hv_t : v k x t < 0 := by
    by_cases hlt : t < T
    · rw [← ht₀_eq_T] at hlt; exact hv_lt_Ico k x t ⟨ht.1, hlt⟩
    · rw [le_antisymm ht.2 (not_lt.mp hlt), ← ht₀_eq_T]; exact hv_lt_t₀ k x
  have hmul : v k x t * Real.exp (α * t) < 0 := mul_neg_of_neg_of_pos hv_t (Real.exp_pos _)
  have hu_eq : u k x t = v k x t * Real.exp (α * t) := by
    simp [v, mul_assoc, ← Real.exp_add]
  rwa [hu_eq]

/-- **Lemma 2.3 (, `> 0` form)**: dual strict maximum principle on `V_T`. -/
theorem strict_max_principle_whole_gt (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    {h : Fin m → Fin m → V → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x : V, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x : V, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → V → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On Set.univ T (u k))
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 < parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t))
    (hinit : ∀ k x, 0 < u k x 0) :
    ∀ k x, ∀ t ∈ Icc 0 T, 0 < u k x t := by
  have hlt := strict_max_principle_whole_lt D hT hbdd hoff
    (fun k ↦ isTimeC1On_neg (hreg k)) (neg_whole_ineq_lt D hineq)
    (fun k x ↦ neg_lt_zero.mpr (hinit k x))
  intro k x t ht
  exact neg_lt_zero.mp (hlt k x t ht)

/-- **Theorem 2.4 (, weak `≤ 0` form)**: weak parabolic maximum principle on `V_T`. -/
theorem weak_max_principle_whole_le (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    {h : Fin m → Fin m → V → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x : V, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x : V, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → V → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On Set.univ T (u k))
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t ≤ 0))
    (hinit : ∀ k x, u k x 0 ≤ 0) :
    ∀ k x, ∀ t ∈ Icc 0 T, u k x t ≤ 0 := by
  obtain ⟨M, hM⟩ := hbdd
  let β : ℝ := (m : ℝ) * max M 0 + 1
  have hβ_sum : ∀ k, ∀ x : V, ∀ t ∈ Ioc 0 T, 0 < β + ∑ l : Fin m, h k l x t := by
    intro k x t ht
    have hsum_le : ∑ l : Fin m, |h k l x t| ≤ (m : ℝ) * max M 0 := by
      calc ∑ l : Fin m, |h k l x t|
          ≤ ∑ _l : Fin m, max M 0 := Finset.sum_le_sum fun l _ ↦
            (hM k l x t ht).trans (le_max_left M 0)
        _ = (m : ℝ) * max M 0 := by simp
    have habs : -∑ l : Fin m, h k l x t ≤ ∑ l : Fin m, |h k l x t| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun l _ ↦ neg_le_abs _
    linarith
  have hpt : ∀ ε : ℝ, 0 < ε → ∀ k x, ∀ t ∈ Icc 0 T, u k x t ≤ ε * Real.exp (β * t) := by
    intro ε hε
    let v : Fin m → V → ℝ → ℝ := fun k x t ↦ u k x t - ε * Real.exp (β * t)
    have hreg_v : ∀ k, IsTimeC1On Set.univ T (v k) := fun k ↦ by
      refine ⟨fun x ↦ ((hreg k).1 x).sub
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn), ?_⟩
      obtain ⟨u', hu'cont, hu'd⟩ := (hreg k).2
      refine ⟨fun x t ↦ u' x t - ε * β * Real.exp (β * t), fun x hx ↦ ?_, fun x hx t ht ↦ ?_⟩
      · exact (hu'cont x hx).sub
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn)
      · exact (hu'd x hx t ht).sub hasDerivWithinAt_const_mul_exp
    have hineq_v : ∀ k, ∃ v' : V → ℝ → ℝ,
        (∀ x : V, ∀ t ∈ Ioc 0 T,
          HasDerivWithinAt (v k x) (v' x t) (Icc 0 T) t ∧
          parabolicWholeVal D k (v' x t) (fun y ↦ v k y t) x +
            ∑ l : Fin m, h k l x t * v l x t < 0) := by
      intro k
      obtain ⟨u', hu'⟩ := hineq k
      refine ⟨fun x t ↦ u' x t - ε * β * Real.exp (β * t), fun x t ht ↦ ?_⟩
      obtain ⟨hud, huineq⟩ := hu' x t ht
      refine ⟨hud.sub hasDerivWithinAt_const_mul_exp, ?_⟩
      have hlap : wholeLaplacian D k (fun y ↦ v k y t) x =
          wholeLaplacian D k (fun y ↦ u k y t) x := by
        simp only [wholeLaplacian_apply, v]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; ring
      have heq : parabolicWholeVal D k (u' x t - ε * β * Real.exp (β * t))
          (fun y ↦ v k y t) x + ∑ l : Fin m, h k l x t * v l x t =
          (parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
            ∑ l : Fin m, h k l x t * u l x t) -
          ε * Real.exp (β * t) * (β + ∑ l : Fin m, h k l x t) := by
        rw [parabolicWholeVal_apply, hlap, parabolicWholeVal_apply]
        have hsum : ∑ l : Fin m, h k l x t * v l x t =
            ∑ l : Fin m, h k l x t * u l x t -
              ε * Real.exp (β * t) * ∑ l : Fin m, h k l x t := by
          simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
        rw [hsum]; ring
      rw [heq]
      have hpos := mul_pos (mul_pos hε (Real.exp_pos (β * t))) (hβ_sum k x t ht)
      linarith
    have hlt := strict_max_principle_whole_lt D hT ⟨M, hM⟩ hoff hreg_v hineq_v
      (fun k x ↦ by simp only [v, mul_zero, Real.exp_zero, mul_one]; linarith [hinit k x])
    intro k x t ht
    exact sub_lt_zero.mp (hlt k x t ht) |>.le
  intro k x t ht
  by_contra hnot
  have hpos : 0 < u k x t := not_le.mp hnot
  have hle := hpt (u k x t / (2 * Real.exp (β * t)))
    (div_pos hpos (mul_pos two_pos (Real.exp_pos (β * t)))) k x t ht
  have heq : u k x t / (2 * Real.exp (β * t)) * Real.exp (β * t) = u k x t / 2 := by
    field_simp [(Real.exp_pos (β * t)).ne']
  rw [heq] at hle
  linarith

/-- **Theorem 2.4 (, weak `≥ 0` form)**: dual weak maximum principle on `V_T`. -/
theorem weak_max_principle_whole_ge (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    {h : Fin m → Fin m → V → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x : V, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x : V, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → V → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On Set.univ T (u k))
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 ≤ parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t))
    (hinit : ∀ k x, 0 ≤ u k x 0) :
    ∀ k x, ∀ t ∈ Icc 0 T, 0 ≤ u k x t := by
  have hle := weak_max_principle_whole_le D hT hbdd hoff
    (fun k ↦ isTimeC1On_neg (hreg k)) (neg_whole_ineq_le D hineq)
    (fun k x ↦ neg_nonpos.mpr (hinit k x))
  intro k x t ht
  exact neg_nonpos.mp (hle k x t ht)

/-- **Theorem 2.4 (, strong `< 0` form)**: if `u_i(·, 0) ≢ 0` on `V`, then `u_i < 0`
everywhere on `V_T`. -/
theorem strong_max_principle_whole_lt (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    {h : Fin m → Fin m → V → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x : V, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x : V, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → V → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On Set.univ T (u k))
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t ≤ 0))
    (hinit : ∀ k x, u k x 0 ≤ 0)
    (i : Fin m) (hnontriv : ∃ x : V, u i x 0 ≠ 0) :
    ∀ x : V, ∀ t ∈ Ioc 0 T, u i x t < 0 := by
  have hle := weak_max_principle_whole_le D hT hbdd hoff hreg hineq hinit
  obtain ⟨M, hM⟩ := hbdd
  have ⟨x_any, _⟩ := hnontriv
  let dmax : ℝ := Finset.univ.sup' ⟨x_any, Finset.mem_univ _⟩
    (fun x : V ↦ ∑ y : V, D.weight i y x / D.meas i x)
  let K : ℝ := max M 0 + D.diff i * max dmax 0 + 1
  obtain ⟨u', hu'⟩ := hineq i
  have hanti : ∀ x : V, AntitoneOn (fun t ↦ u i x t * Real.exp (K * t)) (Icc 0 T) := by
    intro x
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t ↦ (u' x t + K * u i x t) * Real.exp (K * t))
      (((hreg i).1 x).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
      ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hasDerivWithinAt_mul_exp (hu' x t ⟨ht.1, ht.2.le⟩).1).mono Ioo_subset_Icc_self
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_, hpar⟩ := hu' x t ⟨ht.1, ht.2.le⟩
      have hdiag_le : D.diff i * (∑ y : V, D.weight i y x / D.meas i x) + h i i x t ≤ K := by
        have h1 : h i i x t ≤ max M 0 :=
          (le_abs_self _).trans ((hM i i x t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _))
        have h2 : ∑ y : V, D.weight i y x / D.meas i x ≤ max dmax 0 :=
          (Finset.le_sup' (fun z : V ↦ ∑ y : V, D.weight i y z / D.meas i z)
            (Finset.mem_univ x)).trans (le_max_left _ _)
        linarith [mul_le_mul_of_nonneg_left h2 (D.diff_pos i).le]
      have hoff_nonpos : 0 ≤ ∑ l ∈ Finset.univ.erase i, h i l x t * u l x t :=
        Finset.sum_nonneg fun l hl ↦
          mul_nonneg_of_nonpos_of_nonpos
            (hoff i l (Finset.mem_erase.mp hl).1.symm x t ⟨ht.1, ht.2.le⟩)
            (hle l x t ⟨ht.1.le, ht.2.le⟩)
      have hscalar : u' x t - D.diff i * wholeLaplacian D i (fun y ↦ u i y t) x +
          h i i x t * u i x t ≤ 0 := by
        rw [parabolicWholeVal_apply] at hpar
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ h i l x t * u l x t) (Finset.mem_univ i)]
          at hpar
        linarith
      have hnbr_nonpos : D.diff i * ∑ y : V, u i y t * (D.weight i y x / D.meas i x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (D.diff_pos i).le <| Finset.sum_nonpos fun y _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hle i y t ⟨ht.1.le, ht.2.le⟩)
            (div_nonneg ((D.isWeight i).nonneg y x) (D.meas_pos i x).le)
      have hlap_split : wholeLaplacian D i (fun y ↦ u i y t) x =
          (∑ y : V, u i y t * (D.weight i y x / D.meas i x)) -
          u i x t * ∑ y : V, D.weight i y x / D.meas i x := by
        simp only [wholeLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hlap_split] at hscalar
      have hineq_deriv : u' x t + K * u i x t ≤
          (K - (D.diff i * ∑ y : V, D.weight i y x / D.meas i x + h i i x t)) * u i x t := by
        linarith
      have hrhs_nonpos :
          (K - (D.diff i * ∑ y : V, D.weight i y x / D.meas i x + h i i x t)) * u i x t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdiag_le) (hle i x t ⟨ht.1.le, ht.2.le⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (hineq_deriv.trans hrhs_nonpos) (Real.exp_pos _).le
  have hzero_up_to : ∀ t₀ ∈ Ioc 0 T, ∀ x : V, u i x t₀ = 0 →
      ∀ t ∈ Icc 0 t₀, u i x t = 0 := by
    intro t₀ ht₀ x hx0 t ht
    have hmono := (hanti x) ⟨ht.1, ht.2.trans ht₀.2⟩ ⟨ht₀.1.le, ht₀.2⟩ ht.2
    dsimp only at hmono
    rw [hx0, zero_mul] at hmono
    have hu_le : u i x t * Real.exp (K * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hle i x t ⟨ht.1, ht.2.trans ht₀.2⟩) (Real.exp_pos _).le
    exact (mul_eq_zero.mp (le_antisymm hu_le hmono)).resolve_right (Real.exp_pos _).ne'
  have hzero_nbr : ∀ t₀ ∈ Ioc 0 T, ∀ x : V, (∀ t ∈ Icc 0 t₀, u i x t = 0) →
      ∀ y : V, 0 < D.weight i y x → ∀ t ∈ Icc 0 t₀, u i y t = 0 := by
    intro t₀ ht₀ x hxzero y hyw
    have hderiv0 : ∀ t ∈ Ioc 0 t₀, u' x t = 0 := by
      intro t ht
      have hdx : HasDerivWithinAt (u i x) (u' x t) (Icc 0 t₀) t :=
        (hu' x t ⟨ht.1, ht.2.trans ht₀.2⟩).1.mono (Icc_subset_Icc_right ht₀.2)
      have hdx' : HasDerivWithinAt (u i x) 0 (Icc 0 t₀) t :=
        (hasDerivWithinAt_const t (Icc 0 t₀) 0).congr hxzero (hxzero t ⟨ht.1.le, ht.2⟩)
      exact (uniqueDiffOn_Icc ht₀.1 t ⟨ht.1.le, ht.2⟩).eq_deriv (Icc 0 t₀) hdx hdx'
    have hy_Ioc : ∀ t ∈ Ioc 0 t₀, u i y t = 0 := by
      intro t ht
      obtain ⟨_, hpar⟩ := hu' x t ⟨ht.1, ht.2.trans ht₀.2⟩
      rw [parabolicWholeVal_apply] at hpar
      have hxt : u i x t = 0 := hxzero t ⟨ht.1.le, ht.2⟩
      have hderivt : u' x t = 0 := hderiv0 t ht
      have hsum_nonpos : ∑ l : Fin m, h i l x t * u l x t ≥ 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ h i l x t * u l x t) (Finset.mem_univ i)]
        rw [hxt, mul_zero, zero_add]
        refine Finset.sum_nonneg fun l hl ↦ ?_
        exact mul_nonneg_of_nonpos_of_nonpos
          (hoff i l (Finset.mem_erase.mp hl).1.symm x t ⟨ht.1, ht.2.trans ht₀.2⟩)
          (hle l x t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
      have hlap_eq : wholeLaplacian D i (fun z ↦ u i z t) x =
          ∑ z : V, u i z t * (D.weight i z x / D.meas i x) := by
        simp only [wholeLaplacian_apply, hxt, sub_zero]
      have hdiff_nonneg : 0 ≤ D.diff i * ∑ z : V, u i z t * (D.weight i z x / D.meas i x) := by
        rw [hderivt, hlap_eq] at hpar
        linarith
      have hsum_nonneg : 0 ≤ ∑ z : V, u i z t * (D.weight i z x / D.meas i x) :=
        nonneg_of_mul_nonneg_right hdiff_nonneg (D.diff_pos i)
      have hsum_nonpos2 : ∑ z : V, u i z t * (D.weight i z x / D.meas i x) ≤ 0 :=
        Finset.sum_nonpos fun z _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hle i z t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
            (div_nonneg ((D.isWeight i).nonneg z x) (D.meas_pos i x).le)
      have hsum_zero : ∑ z : V, (-u i z t) * (D.weight i z x / D.meas i x) = 0 := by
        have heq : ∑ z : V, (-u i z t) * (D.weight i z x / D.meas i x) =
            -∑ z : V, u i z t * (D.weight i z x / D.meas i x) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq, le_antisymm hsum_nonpos2 hsum_nonneg, neg_zero]
      have hterm0 : (-u i y t) * (D.weight i y x / D.meas i x) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
          mul_nonneg (neg_nonneg.mpr (hle i z t ⟨ht.1.le, ht.2.trans ht₀.2⟩))
            (div_nonneg ((D.isWeight i).nonneg z x) (D.meas_pos i x).le)).mp hsum_zero y
          (Finset.mem_univ y)
      have hneg0 : -u i y t = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (div_pos hyw (D.meas_pos i x)).ne'
      linarith
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hcont : ContinuousWithinAt (u i y) (Ioc 0 t₀) 0 :=
        ((hreg i).1 y 0 ⟨le_rfl, hT.le⟩).mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht₀.2))
      have := neBot_nhdsWithin_Ioc ht₀.1
      exact tendsto_nhds_unique (hcont.tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact hy_Ioc s hs)) tendsto_const_nhds
    · exact hy_Ioc t ⟨htpos, ht.2⟩
  intro x t ht
  refine lt_of_le_of_ne (hle i x t ⟨ht.1.le, ht.2⟩) fun hx0 ↦ ?_
  obtain ⟨xw, hxw⟩ := hnontriv
  obtain ⟨w⟩ := (D.connected i) x xw
  have hind : ∀ {a b : V}, (WeightedGraph.supportGraph (D.weight i) (D.isWeight i)).Walk a b →
      (∀ s ∈ Icc 0 t, u i a s = 0) → ∀ s ∈ Icc 0 t, u i b s = 0 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hadj _ ih =>
      intro ha
      have hwa : 0 < D.weight i b a := by
        rw [(D.isWeight i).symm]
        exact (WeightedGraph.supportGraph_adj _ _ a b).mp hadj
      exact ih (hzero_nbr t ht a ha b hwa)
  exact hxw (hind w (hzero_up_to t ht x hx0) 0 ⟨le_rfl, ht.1.le⟩)

/-- **Theorem 2.4 (, strong `> 0` form)**: dual strong maximum principle on `V_T`. -/
theorem strong_max_principle_whole_gt (D : WholeGraphData V m) {T : ℝ} (hT : 0 < T)
    {h : Fin m → Fin m → V → ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k l, ∀ x : V, ∀ t ∈ Ioc 0 T, |h k l x t| ≤ M)
    (hoff : ∀ k l, k ≠ l → ∀ x : V, ∀ t ∈ Ioc 0 T, h k l x t ≤ 0)
    {u : Fin m → V → ℝ → ℝ} (hreg : ∀ k, IsTimeC1On Set.univ T (u k))
    (hineq : ∀ k, ∃ u' : V → ℝ → ℝ,
      (∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (u k x) (u' x t) (Icc 0 T) t ∧
        0 ≤ parabolicWholeVal D k (u' x t) (fun y ↦ u k y t) x +
          ∑ l : Fin m, h k l x t * u l x t))
    (hinit : ∀ k x, 0 ≤ u k x 0)
    (i : Fin m) (hnontriv : ∃ x : V, u i x 0 ≠ 0) :
    ∀ x : V, ∀ t ∈ Ioc 0 T, 0 < u i x t := by
  obtain ⟨xn, hxn⟩ := hnontriv
  have hlt := strong_max_principle_whole_lt D hT hbdd hoff
    (fun k ↦ isTimeC1On_neg (hreg k)) (neg_whole_ineq_le D hineq)
    (fun k x ↦ neg_nonpos.mpr (hinit k x)) i ⟨xn, neg_ne_zero.mpr hxn⟩
  intro x t ht
  exact neg_lt_zero.mp (hlt x t ht)

end WholeMaxPrinciple

end Papers.arxiv_2209_13327
