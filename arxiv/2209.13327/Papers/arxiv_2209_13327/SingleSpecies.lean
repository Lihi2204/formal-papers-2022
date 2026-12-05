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
public import Papers.arxiv_2209_13327.MaximumPrinciple
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Combinatorics.WeightedGraph.DirichletSpectrum

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Single-Species Parabolic Comparison and Logistic Equations on Finite Graphs

This module proves the single-species scalar parabolic comparison principles, principal Dirichlet
eigenvalue properties, and global well-posedness and long-time asymptotics for single-species
Neumann, whole-graph, and Dirichlet logistic equations on finite connected weighted graphs used in
Section 4 of Hu and Lei (`arXiv:2209.13327`).
## Formalization notes

Single-species Neumann (`existsUnique_neumannLogisticSol`) and Dirichlet
(`existsUnique_dirichletLogisticParabolicSol`) well-posedness theorems explicitly require `t = 0`
boundary compatibility (`B_k u_0 = 0` / `u_0 = 0` on `\partial \Omega`) inherited from
`Theorem \ref{sx}` (`sy1019.tex`, lines 584–590).
-/

public section

namespace Papers.arxiv_2209_13327

open Set Filter
open scoped Topology BigOperators NNReal

/-! ### Single-Species Graph Projections and Shift Helpers -/

section ProjectionsAndComparison

variable {W V : Type*} [Fintype W] [Fintype V] {m : ℕ}

/-- Projection of `BoundaryGraphData W m` onto a single species `k : Fin m`. -/
def BoundaryGraphData.single (D : BoundaryGraphData W m) (k : Fin m) :
    BoundaryGraphData W 1 where
  interior := D.interior
  interior_nonempty := D.interior_nonempty
  boundary_nonempty := D.boundary_nonempty
  weight := fun _ ↦ D.weight k
  meas := fun _ ↦ D.meas k
  diff := fun _ ↦ D.diff k
  isWeight := fun _ ↦ D.isWeight k
  meas_pos := fun _ ↦ D.meas_pos k
  diff_pos := fun _ ↦ D.diff_pos k
  boundary_adj := fun _ ↦ D.boundary_adj k
  interior_connected := fun _ ↦ D.interior_connected k

/-- Projection of `WholeGraphData V m` onto a single species `k : Fin m`. -/
def WholeGraphData.single (D : WholeGraphData V m) (k : Fin m) :
    WholeGraphData V 1 where
  weight := fun _ ↦ D.weight k
  meas := fun _ ↦ D.meas k
  diff := fun _ ↦ D.diff k
  isWeight := fun _ ↦ D.isWeight k
  meas_pos := fun _ ↦ D.meas_pos k
  diff_pos := fun _ ↦ D.diff_pos k
  connected := fun _ ↦ D.connected k

private lemma interiorLaplacian_single (D : BoundaryGraphData W m) (k : Fin m)
    (u : W → ℝ) (x : W) :
    interiorLaplacian (D.single k) 0 u x = interiorLaplacian D k u x := rfl

private lemma parabolicBoundaryVal_single (D : BoundaryGraphData W m) (k : Fin m)
    (ut : ℝ) (u : W → ℝ) (x : W) :
    parabolicBoundaryVal (D.single k) 0 ut u x = parabolicBoundaryVal D k ut u x := rfl

private lemma boundaryOp_single (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (k : Fin m) (u : W → ℝ) (x : W) :
    boundaryOp (D.single k) (fun _ ↦ bk k) 0 u x = boundaryOp D bk k u x := rfl

private lemma wholeLaplacian_single (D : WholeGraphData V m) (k : Fin m)
    (u : V → ℝ) (x : V) :
    wholeLaplacian (D.single k) 0 u x = wholeLaplacian D k u x := rfl

private lemma parabolicWholeVal_single (D : WholeGraphData V m) (k : Fin m)
    (ut : ℝ) (u : V → ℝ) (x : V) :
    parabolicWholeVal (D.single k) 0 ut u x = parabolicWholeVal D k ut u x := rfl

private lemma isTimeC1On_shift {α : Type*} {S : Set α} {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1On S T (fun x t ↦ u x (t₀ + t)) := by
  have hmap : MapsTo (fun t : ℝ ↦ t₀ + t) (Icc 0 T) (Ici 0) :=
    fun t ht ↦ mem_Ici.mpr (by linarith [ht.1])
  refine ⟨fun x ↦ (hreg.1 x).comp (continuous_const.add continuous_id).continuousOn hmap, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  have hmap' : MapsTo (fun t : ℝ ↦ t₀ + t) (Ioc 0 T) (Ioi 0) :=
    fun t ht ↦ mem_Ioi.mpr (by linarith [ht.1])
  refine ⟨fun x t ↦ u' x (t₀ + t),
    fun x hx ↦ (hu'c x hx).comp (continuous_const.add continuous_id).continuousOn hmap',
    fun x hx t ht ↦ ?_⟩
  have hd : HasDerivAt (fun τ ↦ u x (t₀ + τ)) (u' x (t₀ + t)) t := by
    simpa [Function.comp_def] using
      (hu'd x hx (t₀ + t) (hmap' ht)).comp t ((hasDerivAt_id t).const_add t₀)
  exact hd.hasDerivWithinAt

/-- Scalar parabolic comparison principle on `Ω_T = \bar{Ω} × [0, T]` (`[HL]` Theorem 4.1):
if `u_sub` is a subsolution and `u_sup` is a supersolution of `u_t - d_k Δ u = f(x, t, u)` with
Lipschitz comparison along `(u_sub, u_sup)`, ordered boundary operators on `∂Ω × [0, T]`, and
`u_sub(·, 0) ≤ u_sup(·, 0)` on `W`, then `u_sub ≤ u_sup` everywhere on `W × [0, T]`. -/
theorem scalar_comparison_boundary (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (k : Fin m) {T : ℝ} (hT : 0 < T) {f : W → ℝ → ℝ → ℝ} {u_sub u_sup : W → ℝ → ℝ}
    (hlip : ∃ L : ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      |f x t (u_sub x t) - f x t (u_sup x t)| ≤ L * |u_sub x t - u_sup x t|)
    (hreg_sub : IsTimeC1On (D.interior : Set W) T u_sub)
    (hreg_sup : IsTimeC1On (D.interior : Set W) T u_sup)
    (hineq_sub : ∃ u_sub' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u_sub x) (u_sub' x t) (Icc 0 T) t ∧
      parabolicBoundaryVal D k (u_sub' x t) (fun y ↦ u_sub y t) x ≤ f x t (u_sub x t))
    (hineq_sup : ∃ u_sup' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u_sup x) (u_sup' x t) (Icc 0 T) t ∧
      f x t (u_sup x t) ≤ parabolicBoundaryVal D k (u_sup' x t) (fun y ↦ u_sup y t) x)
    (hbc : ∀ x ∉ D.interior, ∀ t ∈ Icc 0 T,
      boundaryOp D bk k (fun y ↦ u_sub y t) x ≤ boundaryOp D bk k (fun y ↦ u_sup y t) x)
    (hinit : ∀ x : W, u_sub x 0 ≤ u_sup x 0) :
    ∀ x : W, ∀ t ∈ Icc 0 T, u_sub x t ≤ u_sup x t := by
  obtain ⟨L, hL⟩ := hlip
  let w : Fin 1 → W → ℝ → ℝ := fun _ x t ↦ u_sub x t - u_sup x t
  let h : Fin 1 → Fin 1 → W → ℝ → ℝ := fun _ _ x t ↦
    if u_sub x t = u_sup x t then 0
    else -(f x t (u_sub x t) - f x t (u_sup x t)) / (u_sub x t - u_sup x t)
  have hbdd : ∃ M : ℝ, ∀ i j : Fin 1, ∀ x ∈ (D.single k).interior, ∀ t ∈ Ioc 0 T,
      |h i j x t| ≤ M := by
    refine ⟨max L 0, fun _ _ x hx t ht ↦ ?_⟩
    dsimp only [h]
    split_ifs with heq
    · simp
    · have hne : u_sub x t - u_sup x t ≠ 0 := sub_ne_zero.mpr heq
      rw [abs_div, abs_neg]
      exact ((div_le_iff₀ (abs_pos.mpr hne)).mpr (hL x hx t ht)).trans (le_max_left L 0)
  have hoff : ∀ i j : Fin 1, i ≠ j → ∀ x ∈ (D.single k).interior, ∀ t ∈ Ioc 0 T,
      h i j x t ≤ 0 := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hreg_w : ∀ i : Fin 1, IsTimeC1On ((D.single k).interior : Set W) T (w i) := fun _ ↦ by
    refine ⟨fun x ↦ (hreg_sub.1 x).sub (hreg_sup.1 x), ?_⟩
    obtain ⟨u₁', hc₁, hd₁⟩ := hreg_sub.2
    obtain ⟨u₂', hc₂, hd₂⟩ := hreg_sup.2
    exact ⟨fun x t ↦ u₁' x t - u₂' x t, fun x hx ↦ (hc₁ x hx).sub (hc₂ x hx),
      fun x hx t ht ↦ (hd₁ x hx t ht).sub (hd₂ x hx t ht)⟩
  have hineq_w : ∀ i : Fin 1, ∃ w' : W → ℝ → ℝ,
      ∀ x ∈ (D.single k).interior, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (w i x) (w' x t) (Icc 0 T) t ∧
        parabolicBoundaryVal (D.single k) i (w' x t) (fun y ↦ w i y t) x +
          ∑ l : Fin 1, h i l x t * w l x t ≤ 0 := fun i ↦ by
    obtain ⟨u₁', hu₁⟩ := hineq_sub
    obtain ⟨u₂', hu₂⟩ := hineq_sup
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    refine ⟨fun x t ↦ u₁' x t - u₂' x t, fun x hx t ht ↦ ?_⟩
    obtain ⟨hd₁, hp₁⟩ := hu₁ x hx t ht
    obtain ⟨hd₂, hp₂⟩ := hu₂ x hx t ht
    refine ⟨hd₁.sub hd₂, ?_⟩
    rw [Fin.sum_univ_one, parabolicBoundaryVal_single]
    have hlap : interiorLaplacian D k (fun y ↦ u_sub y t - u_sup y t) x =
        interiorLaplacian D k (fun y ↦ u_sub y t) x -
          interiorLaplacian D k (fun y ↦ u_sup y t) x := by
      simp only [interiorLaplacian_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm : h 0 0 x t * (u_sub x t - u_sup x t) =
        -(f x t (u_sub x t) - f x t (u_sup x t)) := by
      dsimp only [h]
      split_ifs with heq
      · simp [heq]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)
    dsimp only [w]
    rw [parabolicBoundaryVal_apply, hlap, hterm]
    rw [parabolicBoundaryVal_apply] at hp₁ hp₂
    linarith
  have hbc_w : ∀ i : Fin 1, ∀ x ∉ (D.single k).interior, ∀ t ∈ Icc 0 T,
      boundaryOp (D.single k) (fun _ ↦ bk k) i (fun y ↦ w i y t) x ≤ 0 := fun i x hx t ht ↦ by
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [boundaryOp_single]
    have heq : (fun y ↦ w 0 y t) = (fun y ↦ u_sub y t) - (fun y ↦ u_sup y t) := rfl
    rw [heq, boundaryOp_sub]
    exact sub_nonpos.mpr (hbc x hx t ht)
  have hle := weak_max_principle_boundary_le (D.single k) (fun _ ↦ bk k) hT hbdd hoff hreg_w
    hineq_w (fun _ x ↦ sub_nonpos.mpr (hinit x)) hbc_w
  intro x t ht
  exact sub_nonpos.mp (hle 0 x t ht)

/-- Global-in-time scalar parabolic comparison on `W × [t₀, ∞)` (`t₀ ≥ 0`). -/
theorem scalar_comparison_boundary_Ici (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (k : Fin m) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {f : W → ℝ → ℝ → ℝ} {u_sub u_sup : W → ℝ → ℝ}
    (hlip : ∀ T > t₀, ∃ L : ℝ, ∀ x ∈ D.interior, ∀ t ∈ Ioc t₀ T,
      |f x t (u_sub x t) - f x t (u_sup x t)| ≤ L * |u_sub x t - u_sup x t|)
    (hreg_sub : IsTimeC1Ici (D.interior : Set W) u_sub)
    (hreg_sup : IsTimeC1Ici (D.interior : Set W) u_sup)
    (hineq_sub : ∃ u_sub' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t > t₀,
      HasDerivAt (u_sub x) (u_sub' x t) t ∧
      parabolicBoundaryVal D k (u_sub' x t) (fun y ↦ u_sub y t) x ≤ f x t (u_sub x t))
    (hineq_sup : ∃ u_sup' : W → ℝ → ℝ, ∀ x ∈ D.interior, ∀ t > t₀,
      HasDerivAt (u_sup x) (u_sup' x t) t ∧
      f x t (u_sup x t) ≤ parabolicBoundaryVal D k (u_sup' x t) (fun y ↦ u_sup y t) x)
    (hbc : ∀ x ∉ D.interior, ∀ t ≥ t₀,
      boundaryOp D bk k (fun y ↦ u_sub y t) x ≤ boundaryOp D bk k (fun y ↦ u_sup y t) x)
    (hinit : ∀ x : W, u_sub x t₀ ≤ u_sup x t₀) :
    ∀ x : W, ∀ t ≥ t₀, u_sub x t ≤ u_sup x t := by
  intro x t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hinit x
  · let T : ℝ := t - t₀
    have hT : 0 < T := sub_pos.mpr hlt
    obtain ⟨L, hL⟩ := hlip t hlt
    obtain ⟨u₁', hu₁⟩ := hineq_sub
    obtain ⟨u₂', hu₂⟩ := hineq_sup
    have hcmp := scalar_comparison_boundary D bk k hT
      (f := fun y τ s ↦ f y (t₀ + τ) s)
      (u_sub := fun y τ ↦ u_sub y (t₀ + τ))
      (u_sup := fun y τ ↦ u_sup y (t₀ + τ))
      ⟨L, fun y hy τ hτ ↦ hL y hy (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
      (isTimeC1On_shift ht₀ hreg_sub)
      (isTimeC1On_shift ht₀ hreg_sup)
      ⟨fun y τ ↦ u₁' y (t₀ + τ), fun y hy τ hτ ↦ by
        obtain ⟨hd, hp⟩ := hu₁ y hy (t₀ + τ) (by linarith [hτ.1])
        refine ⟨?_, hp⟩
        have hd' : HasDerivAt (fun s ↦ u_sub y (t₀ + s)) (u₁' y (t₀ + τ)) τ := by
          simpa [Function.comp_def] using hd.comp τ ((hasDerivAt_id τ).const_add t₀)
        exact hd'.hasDerivWithinAt⟩
      ⟨fun y τ ↦ u₂' y (t₀ + τ), fun y hy τ hτ ↦ by
        obtain ⟨hd, hp⟩ := hu₂ y hy (t₀ + τ) (by linarith [hτ.1])
        refine ⟨?_, hp⟩
        have hd' : HasDerivAt (fun s ↦ u_sup y (t₀ + s)) (u₂' y (t₀ + τ)) τ := by
          simpa [Function.comp_def] using hd.comp τ ((hasDerivAt_id τ).const_add t₀)
        exact hd'.hasDerivWithinAt⟩
      (fun y hy τ hτ ↦ hbc y hy (t₀ + τ) (by linarith [hτ.1]))
      (fun y ↦ by simpa using hinit y)
      x T ⟨hT.le, le_rfl⟩
    simpa [T] using hcmp

/-- Scalar parabolic comparison principle on whole finite graphs `V_T = V × [0, T]` (`[HL]`
Theorem 4.1 analog without boundary). -/
theorem scalar_comparison_whole (D : WholeGraphData V m) (k : Fin m) {T : ℝ} (hT : 0 < T)
    {f : V → ℝ → ℝ → ℝ} {u_sub u_sup : V → ℝ → ℝ}
    (hlip : ∃ L : ℝ, ∀ x : V, ∀ t ∈ Ioc 0 T,
      |f x t (u_sub x t) - f x t (u_sup x t)| ≤ L * |u_sub x t - u_sup x t|)
    (hreg_sub : IsTimeC1On Set.univ T u_sub)
    (hreg_sup : IsTimeC1On Set.univ T u_sup)
    (hineq_sub : ∃ u_sub' : V → ℝ → ℝ, ∀ x : V, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u_sub x) (u_sub' x t) (Icc 0 T) t ∧
      parabolicWholeVal D k (u_sub' x t) (fun y ↦ u_sub y t) x ≤ f x t (u_sub x t))
    (hineq_sup : ∃ u_sup' : V → ℝ → ℝ, ∀ x : V, ∀ t ∈ Ioc 0 T,
      HasDerivWithinAt (u_sup x) (u_sup' x t) (Icc 0 T) t ∧
      f x t (u_sup x t) ≤ parabolicWholeVal D k (u_sup' x t) (fun y ↦ u_sup y t) x)
    (hinit : ∀ x : V, u_sub x 0 ≤ u_sup x 0) :
    ∀ x : V, ∀ t ∈ Icc 0 T, u_sub x t ≤ u_sup x t := by
  obtain ⟨L, hL⟩ := hlip
  let w : Fin 1 → V → ℝ → ℝ := fun _ x t ↦ u_sub x t - u_sup x t
  let h : Fin 1 → Fin 1 → V → ℝ → ℝ := fun _ _ x t ↦
    if u_sub x t = u_sup x t then 0
    else -(f x t (u_sub x t) - f x t (u_sup x t)) / (u_sub x t - u_sup x t)
  have hbdd : ∃ M : ℝ, ∀ i j : Fin 1, ∀ x : V, ∀ t ∈ Ioc 0 T, |h i j x t| ≤ M := by
    refine ⟨max L 0, fun _ _ x t ht ↦ ?_⟩
    dsimp only [h]
    split_ifs with heq
    · simp
    · have hne : u_sub x t - u_sup x t ≠ 0 := sub_ne_zero.mpr heq
      rw [abs_div, abs_neg]
      exact ((div_le_iff₀ (abs_pos.mpr hne)).mpr (hL x t ht)).trans (le_max_left L 0)
  have hoff : ∀ i j : Fin 1, i ≠ j → ∀ x : V, ∀ t ∈ Ioc 0 T, h i j x t ≤ 0 :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hreg_w : ∀ i : Fin 1, IsTimeC1On Set.univ T (w i) := fun _ ↦ by
    refine ⟨fun x ↦ (hreg_sub.1 x).sub (hreg_sup.1 x), ?_⟩
    obtain ⟨u₁', hc₁, hd₁⟩ := hreg_sub.2
    obtain ⟨u₂', hc₂, hd₂⟩ := hreg_sup.2
    exact ⟨fun x t ↦ u₁' x t - u₂' x t, fun x hx ↦ (hc₁ x hx).sub (hc₂ x hx),
      fun x hx t ht ↦ (hd₁ x hx t ht).sub (hd₂ x hx t ht)⟩
  have hineq_w : ∀ i : Fin 1, ∃ w' : V → ℝ → ℝ,
      ∀ x : V, ∀ t ∈ Ioc 0 T,
        HasDerivWithinAt (w i x) (w' x t) (Icc 0 T) t ∧
        parabolicWholeVal (D.single k) i (w' x t) (fun y ↦ w i y t) x +
          ∑ l : Fin 1, h i l x t * w l x t ≤ 0 := fun i ↦ by
    obtain ⟨u₁', hu₁⟩ := hineq_sub
    obtain ⟨u₂', hu₂⟩ := hineq_sup
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    refine ⟨fun x t ↦ u₁' x t - u₂' x t, fun x t ht ↦ ?_⟩
    obtain ⟨hd₁, hp₁⟩ := hu₁ x t ht
    obtain ⟨hd₂, hp₂⟩ := hu₂ x t ht
    refine ⟨hd₁.sub hd₂, ?_⟩
    rw [Fin.sum_univ_one, parabolicWholeVal_single]
    have hlap : wholeLaplacian D k (fun y ↦ u_sub y t - u_sup y t) x =
        wholeLaplacian D k (fun y ↦ u_sub y t) x -
          wholeLaplacian D k (fun y ↦ u_sup y t) x := by
      simp only [wholeLaplacian_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm : h 0 0 x t * (u_sub x t - u_sup x t) =
        -(f x t (u_sub x t) - f x t (u_sup x t)) := by
      dsimp only [h]
      split_ifs with heq
      · simp [heq]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)
    dsimp only [w]
    rw [parabolicWholeVal_apply, hlap, hterm]
    rw [parabolicWholeVal_apply] at hp₁ hp₂
    linarith
  have hle := weak_max_principle_whole_le (D.single k) hT hbdd hoff hreg_w hineq_w
    (fun _ x ↦ sub_nonpos.mpr (hinit x))
  intro x t ht
  exact sub_nonpos.mp (hle 0 x t ht)

/-- Global-in-time scalar parabolic comparison on whole finite graphs `V × [t₀, ∞)` (`t₀ ≥ 0`). -/
theorem scalar_comparison_whole_Ici (D : WholeGraphData V m) (k : Fin m) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {f : V → ℝ → ℝ → ℝ} {u_sub u_sup : V → ℝ → ℝ}
    (hlip : ∀ T > t₀, ∃ L : ℝ, ∀ x : V, ∀ t ∈ Ioc t₀ T,
      |f x t (u_sub x t) - f x t (u_sup x t)| ≤ L * |u_sub x t - u_sup x t|)
    (hreg_sub : IsTimeC1Ici Set.univ u_sub)
    (hreg_sup : IsTimeC1Ici Set.univ u_sup)
    (hineq_sub : ∃ u_sub' : V → ℝ → ℝ, ∀ x : V, ∀ t > t₀,
      HasDerivAt (u_sub x) (u_sub' x t) t ∧
      parabolicWholeVal D k (u_sub' x t) (fun y ↦ u_sub y t) x ≤ f x t (u_sub x t))
    (hineq_sup : ∃ u_sup' : V → ℝ → ℝ, ∀ x : V, ∀ t > t₀,
      HasDerivAt (u_sup x) (u_sup' x t) t ∧
      f x t (u_sup x t) ≤ parabolicWholeVal D k (u_sup' x t) (fun y ↦ u_sup y t) x)
    (hinit : ∀ x : V, u_sub x t₀ ≤ u_sup x t₀) :
    ∀ x : V, ∀ t ≥ t₀, u_sub x t ≤ u_sup x t := by
  intro x t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hinit x
  · let T : ℝ := t - t₀
    have hT : 0 < T := sub_pos.mpr hlt
    obtain ⟨L, hL⟩ := hlip t hlt
    obtain ⟨u₁', hu₁⟩ := hineq_sub
    obtain ⟨u₂', hu₂⟩ := hineq_sup
    have hcmp := scalar_comparison_whole D k hT
      (f := fun y τ s ↦ f y (t₀ + τ) s)
      (u_sub := fun y τ ↦ u_sub y (t₀ + τ))
      (u_sup := fun y τ ↦ u_sup y (t₀ + τ))
      ⟨L, fun y τ hτ ↦ hL y (t₀ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
      (isTimeC1On_shift ht₀ hreg_sub)
      (isTimeC1On_shift ht₀ hreg_sup)
      ⟨fun y τ ↦ u₁' y (t₀ + τ), fun y τ hτ ↦ by
        obtain ⟨hd, hp⟩ := hu₁ y (t₀ + τ) (by linarith [hτ.1])
        refine ⟨?_, hp⟩
        have hd' : HasDerivAt (fun s ↦ u_sub y (t₀ + s)) (u₁' y (t₀ + τ)) τ := by
          simpa [Function.comp_def] using hd.comp τ ((hasDerivAt_id τ).const_add t₀)
        exact hd'.hasDerivWithinAt⟩
      ⟨fun y τ ↦ u₂' y (t₀ + τ), fun y τ hτ ↦ by
        obtain ⟨hd, hp⟩ := hu₂ y (t₀ + τ) (by linarith [hτ.1])
        refine ⟨?_, hp⟩
        have hd' : HasDerivAt (fun s ↦ u_sup y (t₀ + s)) (u₂' y (t₀ + τ)) τ := by
          simpa [Function.comp_def] using hd.comp τ ((hasDerivAt_id τ).const_add t₀)
        exact hd'.hasDerivWithinAt⟩
      (fun y ↦ by simpa using hinit y)
      x T ⟨hT.le, le_rfl⟩
    simpa [T] using hcmp

end ProjectionsAndComparison

/-! ### Global Autonomous Lipschitz ODE Gluing Helper -/

section ODEGluing

private lemma exists_global_ode_of_lipschitz {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → (ι → ℝ)} {L : ℝ≥0}
    (hF_lip : LipschitzWith L F) (x₀ : ι → ℝ) :
    ∃ x : ℝ → (ι → ℝ),
      ContinuousOn x (Ici 0) ∧ x 0 = x₀ ∧
      (∀ t > 0, HasDerivAt x (F (x t)) t) ∧
      ∀ T > 0, ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t := by
  have hsol : ∀ n : ℕ, ∃ y : ℝ → (ι → ℝ),
      ContinuousOn y (Icc 0 (n + 1 : ℝ)) ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 (n + 1 : ℝ), HasDerivWithinAt y (F (y t)) (Icc 0 (n + 1 : ℝ)) t) ∧
      (∀ t ∈ Ioo 0 (n + 1 : ℝ), HasDerivAt y (F (y t)) t) ∧
      ∀ z : ℝ → (ι → ℝ), ContinuousOn z (Icc 0 (n + 1 : ℝ)) → z 0 = x₀ →
        (∀ t ∈ Ioo 0 (n + 1 : ℝ), HasDerivAt z (F (z t)) t) →
        EqOn z y (Icc 0 (n + 1 : ℝ)) := fun n ↦ by
    obtain ⟨y, hc, h0, hdIcc, hdIoo, -, huniq⟩ :=
      ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ F)
        (a := 0) (b := (n + 1 : ℝ)) (by positivity)
        (fun _ ↦ continuousOn_const) (fun _ _ ↦ hF_lip) x₀
    exact ⟨y, hc, h0, hdIcc, hdIoo, huniq⟩
  choose y hy_cont hy_0 hy_dIcc hy_dIoo hy_uniq using hsol
  have hy_agree : ∀ {m n : ℕ}, m ≤ n → EqOn (y n) (y m) (Icc 0 (m + 1 : ℝ)) := by
    intro m n hmn
    have hsub : Icc 0 (m + 1 : ℝ) ⊆ Icc 0 (n + 1 : ℝ) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact hy_uniq m (y n) ((hy_cont n).mono hsub) (hy_0 n)
      (fun t ht ↦ hy_dIoo n t ⟨ht.1, ht.2.trans_le (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩)
  let x : ℝ → (ι → ℝ) := fun t ↦ y ⌊max t 0⌋₊ t
  have hx_eq : ∀ (n : ℕ), ∀ t ∈ Icc 0 (n + 1 : ℝ), x t = y n t := by
    intro n t ht
    dsimp only [x]
    rw [max_eq_left ht.1]
    set k := ⌊t⌋₊
    have ht_k : t ∈ Icc 0 (k + 1 : ℝ) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    rcases le_total k n with hkn | hnk
    · exact (hy_agree hkn ht_k).symm
    · exact hy_agree hnk ht
  have hx_cont : ContinuousOn x (Ici 0) := by
    intro t (ht : 0 ≤ t)
    set n := ⌊t⌋₊ + 1
    have ht_lt : t < (n + 1 : ℝ) := by
      dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one t]
    have hmem : ∀ᶠ s in 𝓝[Ici 0] t, x s = y n s := by
      have h1 : Iio (n + 1 : ℝ) ∈ 𝓝[Ici 0] t :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_lt)
      filter_upwards [self_mem_nhdsWithin, h1] with s hs0 hs1
      exact hx_eq n s ⟨hs0, hs1.le⟩
    have hc : ContinuousWithinAt (y n) (Ici 0) t := by
      have hc' : ContinuousWithinAt (y n) (Icc 0 (n + 1 : ℝ)) t := hy_cont n t ⟨ht, ht_lt.le⟩
      exact hc'.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (n + 1 : ℝ), isOpen_Iio.mem_nhds ht_lt, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩)
    exact hc.congr_of_eventuallyEq hmem (hx_eq n t ⟨ht, ht_lt.le⟩)
  have hx_0 : x 0 = x₀ := by
    rw [hx_eq 0 0 ⟨le_rfl, by norm_num⟩, hy_0 0]
  have hx_deriv : ∀ t > 0, HasDerivAt x (F (x t)) t := by
    intro t ht
    set n := ⌊t⌋₊ + 1
    have ht_lt : t < (n + 1 : ℝ) := by
      dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one t]
    have hmem : x =ᶠ[𝓝 t] y n := by
      filter_upwards [Ioo_mem_nhds ht ht_lt] with s hs
      exact hx_eq n s ⟨hs.1.le, hs.2.le⟩
    rw [hx_eq n t ⟨ht.le, ht_lt.le⟩]
    exact (hy_dIoo n t ⟨ht, ht_lt⟩).congr_of_eventuallyEq hmem
  refine ⟨x, hx_cont, hx_0, hx_deriv, fun T hT t ht ↦ ?_⟩
  set n := ⌊T⌋₊ + 1
  have hT_le : T ≤ (n + 1 : ℝ) := by
    dsimp only [n]; push_cast; linarith [Nat.lt_floor_add_one T]
  have hsub : Icc 0 T ⊆ Icc 0 (n + 1 : ℝ) := Icc_subset_Icc_right hT_le
  have hd : HasDerivWithinAt (y n) (F (y n t)) (Icc 0 T) t :=
    (hy_dIcc n t (hsub ht)).mono hsub
  rw [hx_eq n t (hsub ht)]
  exact hd.congr (fun s hs ↦ hx_eq n s (hsub hs)) (hx_eq n t (hsub ht))

end ODEGluing

/-! ### Spatially Homogeneous Scalar Logistic ODE -/

section LogisticODE

/-- Explicit solution `(a * y₀) / (β * y₀ + (a - β * y₀) * exp (-a * t))` of the scalar logistic
ODE `y'(t) = y(t) * (a - β * y(t))` with initial value `y(0) = y₀ > 0`. -/
noncomputable def logisticODESol (a β y₀ t : ℝ) : ℝ :=
  (a * y₀) / (β * y₀ + (a - β * y₀) * Real.exp (-a * t))

theorem logisticODESol_def (a β y₀ t : ℝ) :
    logisticODESol a β y₀ t = (a * y₀) / (β * y₀ + (a - β * y₀) * Real.exp (-a * t)) := (rfl)

private lemma logisticODEDenom_pos {a β y₀ t : ℝ} (ha : 0 < a) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (ht : 0 ≤ t) :
    0 < β * y₀ + (a - β * y₀) * Real.exp (-a * t) := by
  have hexp_pos : 0 < Real.exp (-a * t) := Real.exp_pos _
  have hexp_le : Real.exp (-a * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht
  have heq : β * y₀ + (a - β * y₀) * Real.exp (-a * t) =
      β * y₀ * (1 - Real.exp (-a * t)) + a * Real.exp (-a * t) := by ring
  rw [heq]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_pos hβ hy₀).le (sub_nonneg.mpr hexp_le))
    (mul_pos ha hexp_pos)

/-- Initial value of `logisticODESol` at `t = 0`. -/
@[simp]
theorem logisticODESol_zero {a β : ℝ} (ha : a ≠ 0) (y₀ : ℝ) :
    logisticODESol a β y₀ 0 = y₀ := by
  rw [logisticODESol_def, mul_zero, Real.exp_zero, mul_one]
  have : β * y₀ + (a - β * y₀) = a := by ring
  rw [this, mul_div_cancel_left₀ y₀ ha]

/-- Positivity of `logisticODESol` on `[0, ∞)` when `a, β, y₀ > 0`. -/
theorem logisticODESol_pos {a β y₀ t : ℝ} (ha : 0 < a) (hβ : 0 < β) (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    0 < logisticODESol a β y₀ t :=
  div_pos (mul_pos ha hy₀) (logisticODEDenom_pos ha hβ hy₀ ht)

/-- Upper bound `logisticODESol a β y₀ t ≤ max y₀ (a / β)` for `t ≥ 0`. -/
theorem logisticODESol_le_max {a β y₀ t : ℝ} (ha : 0 < a) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (ht : 0 ≤ t) :
    logisticODESol a β y₀ t ≤ max y₀ (a / β) := by
  have hden := logisticODEDenom_pos ha hβ hy₀ ht
  rw [logisticODESol_def, div_le_iff₀ hden]
  have hexp_nn : 0 ≤ Real.exp (-a * t) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-a * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht
  have hy₀_le : 0 ≤ max y₀ (a / β) - y₀ := sub_nonneg.mpr (le_max_left _ _)
  have hab_le : 0 ≤ max y₀ (a / β) * β - a :=
    sub_nonneg.mpr ((div_le_iff₀ hβ).mp (le_max_right y₀ (a / β)))
  have h1 : 0 ≤ (max y₀ (a / β) * β - a) * y₀ * (1 - Real.exp (-a * t)) :=
    mul_nonneg (mul_nonneg hab_le hy₀.le) (sub_nonneg.mpr hexp_le)
  have h2 : 0 ≤ a * (max y₀ (a / β) - y₀) * Real.exp (-a * t) :=
    mul_nonneg (mul_nonneg ha.le hy₀_le) hexp_nn
  linarith

/-- Time derivative of `logisticODESol` on `[0, ∞)`. -/
theorem hasDerivAt_logisticODESol {a β y₀ t : ℝ} (ha : 0 < a) (hβ : 0 < β) (hy₀ : 0 < y₀)
    (ht : 0 ≤ t) :
    HasDerivAt (logisticODESol a β y₀)
      (logisticODESol a β y₀ t * (a - β * logisticODESol a β y₀ t)) t := by
  let D : ℝ → ℝ := fun τ ↦ β * y₀ + (a - β * y₀) * Real.exp (-a * τ)
  have hd_ne : D t ≠ 0 := (logisticODEDenom_pos ha hβ hy₀ ht).ne'
  have hlin : HasDerivAt (fun τ ↦ -a * τ) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  have hexp : HasDerivAt (fun τ ↦ Real.exp (-a * τ)) (Real.exp (-a * t) * (-a)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-a * t)).comp t hlin
  have hden : HasDerivAt D ((a - β * y₀) * (Real.exp (-a * t) * (-a))) t := by
    simpa [D] using (hexp.const_mul (a - β * y₀)).const_add (β * y₀)
  have hquot : HasDerivAt (fun τ ↦ a * y₀ * (D τ)⁻¹)
      (a * y₀ * (-((a - β * y₀) * (Real.exp (-a * t) * (-a))) / (D t) ^ 2)) t :=
    (hden.inv hd_ne).const_mul (a * y₀)
  have hfun : (fun τ ↦ a * y₀ * (D τ)⁻¹) = logisticODESol a β y₀ := by
    ext τ; simp [logisticODESol_def, D, div_eq_mul_inv]
  rw [hfun] at hquot
  convert hquot using 1
  rw [logisticODESol_def]
  change a * y₀ / D t * (a - β * (a * y₀ / D t)) =
    a * y₀ * (-((a - β * y₀) * (Real.exp (-a * t) * -a)) / D t ^ 2)
  have halg : a * y₀ / D t * (a - β * (a * y₀ / D t)) =
      a * y₀ * ((a * D t - β * a * y₀) / D t ^ 2) := by
    field_simp [hd_ne]
  rw [halg]
  congr 2
  dsimp only [D]
  ring

/-- Continuity of `logisticODESol` on `[0, ∞)`. -/
theorem continuousOn_logisticODESol {a β y₀ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hy₀ : 0 < y₀) :
    ContinuousOn (logisticODESol a β y₀) (Ici 0) := by
  intro t ht
  exact (hasDerivAt_logisticODESol ha hβ hy₀ ht).continuousAt.continuousWithinAt

/-- Long-time convergence `logisticODESol a β y₀ t → a / β` as `t → ∞`. -/
theorem tendsto_logisticODESol_atTop {a β y₀ : ℝ} (ha : 0 < a) (hβ : 0 < β) (hy₀ : 0 < y₀) :
    Tendsto (logisticODESol a β y₀) atTop (𝓝 (a / β)) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ a * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    simpa [Function.comp_def, neg_mul] using h2.comp h1
  have hden : Tendsto (fun t : ℝ ↦ β * y₀ + (a - β * y₀) * Real.exp (-a * t))
      atTop (𝓝 (β * y₀)) := by
    simpa using (hexp0.const_mul (a - β * y₀)).const_add (β * y₀)
  have hquot := tendsto_const_nhds (x := a * y₀) |>.div hden (mul_pos hβ hy₀).ne'
  have heq : (a * y₀) / (β * y₀) = a / β := mul_div_mul_right a β hy₀.ne'
  rwa [heq] at hquot

private lemma logisticReaction_lipschitz_le {a β M u v : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    |u * (a - β * u) - v * (a - β * v)| ≤ (a + 2 * β * M) * |u - v| := by
  have hfact : u * (a - β * u) - v * (a - β * v) = (a - β * (u + v)) * (u - v) := by ring
  rw [hfact, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hsum_nn : 0 ≤ u + v := add_nonneg hu0 hv0
  have hsum_le : u + v ≤ 2 * M := by linarith
  have h1 : |a - β * (u + v)| ≤ a + β * (u + v) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hβ hsum_nn)]
  exact h1.trans (by nlinarith)

end LogisticODE

/-! ### Single-Species Neumann and Whole-Graph Logistic Equations (`[HL]` Theorems 5.6 & 5.7) -/

section NeumannAndWholeLogistic

variable {W V : Type*} [Fintype W] [Fintype V] {m : ℕ}

/-- Solution predicate for the single-species Neumann logistic problem `\eqref{2}` on
`\bar{Ω} × [0, ∞)` (with interior-summed Neumann condition `\eqref{1,4}`, i.e. `bk k = .neumannInt`,
or full-graph Neumann condition when `bk k = .neumannFull`). -/
def IsNeumannLogisticSol (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind) (k : Fin m)
    (a β : ℝ) (u₀ : W → ℝ) (U : W → ℝ → ℝ) : Prop :=
  IsTimeC1Ici (D.interior : Set W) U ∧
  (∀ x ∈ D.interior, ∀ t > 0,
    HasDerivAt (U x)
      (D.diff k * interiorLaplacian D k (fun y ↦ U y t) x +
        U x t * (a - β * U x t)) t) ∧
  (∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ U y t) x = 0) ∧
  (∀ x : W, U x 0 = u₀ x)

theorem isNeumannLogisticSol_def (D : BoundaryGraphData W m) (bk : Fin m → BoundaryKind)
    (k : Fin m) (a β : ℝ) (u₀ : W → ℝ) (U : W → ℝ → ℝ) :
    IsNeumannLogisticSol D bk k a β u₀ U =
      (IsTimeC1Ici (D.interior : Set W) U ∧
      (∀ x ∈ D.interior, ∀ t > 0,
        HasDerivAt (U x)
          (D.diff k * interiorLaplacian D k (fun y ↦ U y t) x +
            U x t * (a - β * U x t)) t) ∧
      (∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ U y t) x = 0) ∧
      (∀ x : W, U x 0 = u₀ x)) := (rfl)

@[simp, grind =]
theorem isNeumannLogisticSol_iff {D : BoundaryGraphData W m} {bk : Fin m → BoundaryKind}
    {k : Fin m} {a β : ℝ} {u₀ : W → ℝ} {U : W → ℝ → ℝ} :
    IsNeumannLogisticSol D bk k a β u₀ U ↔
      IsTimeC1Ici (D.interior : Set W) U ∧
      (∀ x ∈ D.interior, ∀ t > 0,
        HasDerivAt (U x)
          (D.diff k * interiorLaplacian D k (fun y ↦ U y t) x +
            U x t * (a - β * U x t)) t) ∧
      (∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ U y t) x = 0) ∧
      (∀ x : W, U x 0 = u₀ x) := Iff.rfl

/-- Solution predicate for the single-species whole-graph logistic problem `\eqref{22}` on
`V × [0, ∞)`. -/
def IsWholeLogisticSol (D : WholeGraphData V m) (k : Fin m) (a β : ℝ) (u₀ : V → ℝ)
    (U : V → ℝ → ℝ) : Prop :=
  IsTimeC1Ici Set.univ U ∧
  (∀ x : V, ∀ t > 0,
    HasDerivAt (U x)
      (D.diff k * wholeLaplacian D k (fun y ↦ U y t) x +
        U x t * (a - β * U x t)) t) ∧
  (∀ x : V, U x 0 = u₀ x)

theorem isWholeLogisticSol_def (D : WholeGraphData V m) (k : Fin m) (a β : ℝ) (u₀ : V → ℝ)
    (U : V → ℝ → ℝ) :
    IsWholeLogisticSol D k a β u₀ U =
      (IsTimeC1Ici Set.univ U ∧
      (∀ x : V, ∀ t > 0,
        HasDerivAt (U x)
          (D.diff k * wholeLaplacian D k (fun y ↦ U y t) x +
            U x t * (a - β * U x t)) t) ∧
      (∀ x : V, U x 0 = u₀ x)) := (rfl)

@[simp, grind =]
theorem isWholeLogisticSol_iff {D : WholeGraphData V m} {k : Fin m} {a β : ℝ} {u₀ : V → ℝ}
    {U : V → ℝ → ℝ} :
    IsWholeLogisticSol D k a β u₀ U ↔
      IsTimeC1Ici Set.univ U ∧
      (∀ x : V, ∀ t > 0,
        HasDerivAt (U x)
          (D.diff k * wholeLaplacian D k (fun y ↦ U y t) x +
            U x t * (a - β * U x t)) t) ∧
      (∀ x : V, U x 0 = u₀ x) := Iff.rfl

private noncomputable def neumannExtend (D : BoundaryGraphData W m) (k : Fin m)
    (v : D.interior → ℝ) (x : W) : ℝ := by
  classical
  exact if hx : x ∈ D.interior then v ⟨x, hx⟩
    else (∑ y : D.interior, v y * (D.weight k y.1 x / D.meas k x)) /
      (∑ y : D.interior, D.weight k y.1 x / D.meas k x)

private lemma neumannIntWeightSum_pos (D : BoundaryGraphData W m) (k : Fin m) {z : W}
    (hz : z ∉ D.interior) :
    0 < ∑ y : D.interior, D.weight k y.1 z / D.meas k z := by
  obtain ⟨y₀, hy₀, hwy₀⟩ := D.boundary_adj k z hz
  have hwy₀' : 0 < D.weight k y₀ z := by rw [(D.isWeight k).symm]; exact hwy₀
  exact Finset.sum_pos'
    (fun y _ ↦ div_nonneg ((D.isWeight k).nonneg y.1 z) (D.meas_pos k z).le)
    ⟨⟨y₀, hy₀⟩, Finset.mem_univ _, div_pos hwy₀' (D.meas_pos k z)⟩

private lemma neumannExtend_in (D : BoundaryGraphData W m) (k : Fin m)
    (v : D.interior → ℝ) (x : D.interior) :
    neumannExtend D k v x.1 = v x := by
  classical
  simp [neumannExtend, x.2]

private lemma neumannExtend_boundaryOp (D : BoundaryGraphData W m) {bk : Fin m → BoundaryKind}
    {k : Fin m} (hbk : bk k = .neumannInt) (v : D.interior → ℝ) {z : W} (hz : z ∉ D.interior) :
    boundaryOp D bk k (neumannExtend D k v) z = 0 := by
  classical
  rw [boundaryOp_neumannInt D hbk]
  have hz_out : neumannExtend D k v z =
      (∑ y : D.interior, v y * (D.weight k y.1 z / D.meas k z)) /
        (∑ y : D.interior, D.weight k y.1 z / D.meas k z) := by
    simp [neumannExtend, hz]
  have hsum_coe : ∑ y ∈ D.interior,
      (neumannExtend D k v z - neumannExtend D k v y) * (D.weight k y z / D.meas k z) =
      ∑ y : D.interior,
        (neumannExtend D k v z - v y) * (D.weight k y.1 z / D.meas k z) := by
    rw [← Finset.sum_coe_sort D.interior]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [neumannExtend_in]
  rw [hsum_coe]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hz_out, div_mul_cancel₀ _ (neumannIntWeightSum_pos D k hz).ne', sub_self]

private lemma eq_neumannExtend_of_boundaryOp_zero (D : BoundaryGraphData W m)
    {bk : Fin m → BoundaryKind} {k : Fin m} (hbk : bk k = .neumannInt)
    {u : W → ℝ} (hbc : ∀ z ∉ D.interior, boundaryOp D bk k u z = 0) :
    neumannExtend D k (fun y : D.interior ↦ u y.1) = u := by
  classical
  ext x
  by_cases hx : x ∈ D.interior
  · exact neumannExtend_in D k (fun y : D.interior ↦ u y.1) ⟨x, hx⟩
  · have h0 := hbc x hx
    rw [boundaryOp_neumannInt D hbk, ← Finset.sum_coe_sort D.interior] at h0
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
    have heq : u x * ∑ y : D.interior, D.weight k y.1 x / D.meas k x =
        ∑ y : D.interior, u y.1 * (D.weight k y.1 x / D.meas k x) := sub_eq_zero.mp h0
    simp only [neumannExtend, hx, ↓reduceDIte]
    exact (eq_div_iff (neumannIntWeightSum_pos D k hx).ne').mpr heq |>.symm

private lemma neumannExtend_sub (D : BoundaryGraphData W m) (k : Fin m)
    (v₁ v₂ : D.interior → ℝ) (x : W) :
    neumannExtend D k v₁ x - neumannExtend D k v₂ x = neumannExtend D k (v₁ - v₂) x := by
  classical
  by_cases hx : x ∈ D.interior
  · simp [neumannExtend, hx]
  · simp only [neumannExtend, hx, ↓reduceDIte, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      sub_div]

private lemma abs_neumannExtend_le (D : BoundaryGraphData W m) (k : Fin m)
    (v : D.interior → ℝ) (x : W) :
    |neumannExtend D k v x| ≤ ∑ y : D.interior, |v y| := by
  classical
  by_cases hx : x ∈ D.interior
  · rw [neumannExtend_in D k v ⟨x, hx⟩]
    exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (v y)) (Finset.mem_univ (⟨x, hx⟩ : D.interior))
  · simp only [neumannExtend, hx, ↓reduceDIte]
    have hden := neumannIntWeightSum_pos D k hx
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    calc |∑ y : D.interior, v y * (D.weight k y.1 x / D.meas k x)|
      _ ≤ ∑ y : D.interior, |v y| * (D.weight k y.1 x / D.meas k x) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg
            (div_nonneg ((D.isWeight k).nonneg y.1 x) (D.meas_pos k x).le)]
      _ ≤ ∑ y : D.interior, (∑ z : D.interior, |v z|) * (D.weight k y.1 x / D.meas k x) :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun z _ ↦ abs_nonneg (v z)) (Finset.mem_univ y))
            (div_nonneg ((D.isWeight k).nonneg y.1 x) (D.meas_pos k x).le)
      _ = (∑ z : D.interior, |v z|) * ∑ y : D.interior, D.weight k y.1 x / D.meas k x := by
          rw [← Finset.mul_sum]

private lemma isTimeC1On_of_isTimeC1Ici {α : Type*} {S : Set α} {T : ℝ}
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1On S T u := by
  refine ⟨fun x ↦ (hreg.1 x).mono Icc_subset_Ici_self, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  refine ⟨u', fun x hx ↦ (hu'c x hx).mono Ioc_subset_Ioi_self,
    fun x hx t ht ↦ (hu'd x hx t ht.1).hasDerivWithinAt⟩

private lemma isTimeC1Ici_shift {α : Type*} {S : Set α} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {u : α → ℝ → ℝ} (hreg : IsTimeC1Ici S u) :
    IsTimeC1Ici S (fun x τ ↦ u x (t₀ + τ)) := by
  have hmap : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ici 0) (Ici 0) :=
    fun τ hτ ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hτ])
  refine ⟨fun x ↦ (hreg.1 x).comp (continuous_const.add continuous_id).continuousOn hmap, ?_⟩
  obtain ⟨u', hu'c, hu'd⟩ := hreg.2
  have hmap' : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ioi 0) (Ioi 0) :=
    fun τ hτ ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hτ])
  refine ⟨fun x τ ↦ u' x (t₀ + τ),
    fun x hx ↦ (hu'c x hx).comp (continuous_const.add continuous_id).continuousOn hmap',
    fun x hx τ hτ ↦ ?_⟩
  simpa [Function.comp_def] using
    (hu'd x hx (t₀ + τ) (hmap' hτ)).comp τ ((hasDerivAt_id τ).const_add t₀)

private lemma isTimeC1Ici_const_logisticODESol {α : Type*} (S : Set α) {a β c : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hc : 0 < c) :
    IsTimeC1Ici S (fun (_ : α) (t : ℝ) ↦ logisticODESol a β c t) := by
  refine ⟨fun _ ↦ continuousOn_logisticODESol ha hβ hc, ?_⟩
  refine ⟨fun _ t ↦ logisticODESol a β c t * (a - β * logisticODESol a β c t),
    fun _ _ ↦ ?_,
    fun _ _ t ht ↦ hasDerivAt_logisticODESol ha hβ hc (mem_Ioi.mp ht).le⟩
  have hc0 := (continuousOn_logisticODESol ha hβ hc).mono Ioi_subset_Ici_self
  exact hc0.mul (continuousOn_const.sub (continuousOn_const.mul hc0))

private lemma eventually_lt_div_add_of_logisticODESol {a β c ε : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ t in atTop, logisticODESol a β c t < a / β + ε :=
  (tendsto_logisticODESol_atTop ha hβ hc).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))

private lemma tendsto_shift_atTop_iff {f : ℝ → ℝ} {L : ℝ} (c : ℝ) :
    Tendsto (fun τ ↦ f (c + τ)) atTop (𝓝 L) ↔ Tendsto f atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_const_nhds.add_atTop tendsto_id)⟩
  have h1 := h.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)))
  simpa [Function.comp_def, add_neg_cancel_comm_assoc] using h1

private def clamp0M (M s : ℝ) : ℝ := max 0 (min s M)

private lemma clamp0M_mem {M s : ℝ} (hM : 0 ≤ M) :
    0 ≤ clamp0M M s ∧ clamp0M M s ≤ M :=
  ⟨le_max_left 0 _, max_le hM (min_le_right s M)⟩

private lemma clamp0M_eq_self {M s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    clamp0M M s = s := by
  simp only [clamp0M, min_eq_left hsM, max_eq_right hs0]

private lemma abs_clamp0M_sub_le (M s₁ s₂ : ℝ) :
    |clamp0M M s₁ - clamp0M M s₂| ≤ |s₁ - s₂| := by
  dsimp only [clamp0M]
  refine (abs_max_sub_max_le_max 0 (min s₁ M) 0 (min s₂ M)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max s₁ M s₂ M).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

private def clampedLogisticRHS (a β M s : ℝ) : ℝ :=
  let c := clamp0M M s
  c * (a - β * c)

private lemma clampedLogisticRHS_lipschitz {a β M : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (s₁ s₂ : ℝ) :
    |clampedLogisticRHS a β M s₁ - clampedLogisticRHS a β M s₂| ≤
      (a + 2 * β * M) * |s₁ - s₂| := by
  have hc₁ := clamp0M_mem (s := s₁) hM
  have hc₂ := clamp0M_mem (s := s₂) hM
  exact (logisticReaction_lipschitz_le ha hβ hc₁.1 hc₁.2 hc₂.1 hc₂.2).trans
    (mul_le_mul_of_nonneg_left (abs_clamp0M_sub_le M s₁ s₂) (by positivity))

private lemma clampedLogisticRHS_eq {a β M s : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    clampedLogisticRHS a β M s = s * (a - β * s) := by
  simp only [clampedLogisticRHS, clamp0M_eq_self hs0 hsM]

private lemma exists_bound_on_Icc {α : Type*} [Finite α] [Nonempty α] {T : ℝ} (hT : 0 ≤ T)
    {u : α → ℝ → ℝ} (hcont : ∀ x : α, ContinuousOn (u x) (Icc 0 T)) :
    ∃ M > 0, ∀ x : α, ∀ t ∈ Icc 0 T, |u x t| ≤ M := by
  have := Fintype.ofFinite α
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  have hx : ∀ x : α, ∃ C : ℝ, ∀ t ∈ Icc 0 T, |u x t| ≤ C := fun x ↦
    isCompact_Icc.exists_bound_of_continuousOn (hcont x)
  choose C hC using hx
  refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty C),
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun x t ht ↦ ?_⟩
  exact (hC x t ht).trans ((Finset.le_sup' C (Finset.mem_univ x)).trans (le_max_right 1 _))

/-- Global existence, uniqueness, and uniform bounds for the single-species Neumann logistic
problem `\eqref{2}` (`bk k = .neumannInt`, or `.neumannFull` when boundary-boundary weights
vanish) (`[HL]` Theorem 5.6, well-posedness). -/
theorem existsUnique_neumannLogisticSol (D : BoundaryGraphData W m)
    (bk : Fin m → BoundaryKind) (k : Fin m)
    (hbk : bk k = .neumannInt ∨
      (bk k = .neumannFull ∧ ∀ x ∉ D.interior, ∀ y ∉ D.interior, D.weight k x y = 0))
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u₀ : W → ℝ} (hu₀_nn : ∀ x : W, 0 ≤ u₀ x)
    (hu₀_bc : ∀ x ∉ D.interior, boundaryOp D bk k u₀ x = 0) :
    ∃ U : W → ℝ → ℝ,
      IsNeumannLogisticSol D bk k a β u₀ U ∧
      (∀ x : W, ∀ t ≥ 0, 0 ≤ U x t) ∧
      (∃ M > 0, ∀ x : W, ∀ t ≥ 0, U x t ≤ M) ∧
      ∀ V : W → ℝ → ℝ, IsNeumannLogisticSol D bk k a β u₀ V →
        (∀ x : W, ∀ t ≥ 0, 0 ≤ V x t) →
        ∀ x : W, ∀ t ≥ 0, V x t = U x t := by
  classical
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  let bkInt : Fin m → BoundaryKind := fun _ ↦ .neumannInt
  have hbk_int : ∀ (u : W → ℝ) (z : W), z ∉ D.interior →
      boundaryOp D bk k u z = boundaryOp D bkInt k u z := by
    intro u z hz
    rcases hbk with h | ⟨hf, hdisj⟩
    · rw [boundaryOp_neumannInt D (rfl : bkInt k = .neumannInt),
        boundaryOp_neumannInt D h]
    · rw [boundaryOp_neumannFull D hf,
        boundaryOp_neumannInt D (rfl : bkInt k = .neumannInt)]
      exact (Finset.sum_subset (Finset.subset_univ D.interior) fun y _ hy ↦ by
        rw [hdisj y hy z hz, zero_div, mul_zero]).symm
  let M : ℝ := max (a / β) (Finset.univ.sup' Finset.univ_nonempty u₀)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos ha hβ) (le_max_left _ _)
  have hu₀_le_M : ∀ x : W, u₀ x ≤ M := fun x ↦
    (Finset.le_sup' u₀ (Finset.mem_univ x)).trans (le_max_right _ _)
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun x : W ↦ ∑ y : W, D.weight k y x / D.meas k x)
  have hdmax_nn : 0 ≤ dmax :=
    (Finset.sum_nonneg fun y _ ↦
      div_nonneg ((D.isWeight k).nonneg y x_any) (D.meas_pos k x_any).le).trans
      (Finset.le_sup' (fun x : W ↦ ∑ y : W, D.weight k y x / D.meas k x)
        (Finset.mem_univ x_any))
  let L_real : ℝ :=
    D.diff k * (2 * (Fintype.card D.interior : ℝ) * dmax) + (a + 2 * β * M)
  have hL_nn : 0 ≤ L_real := by
    have := (D.diff_pos k).le
    positivity
  let L : ℝ≥0 := ⟨L_real, hL_nn⟩
  let F : (D.interior → ℝ) → (D.interior → ℝ) := fun v x ↦
    D.diff k * interiorLaplacian D k (neumannExtend D k v) x.1 + clampedLogisticRHS a β M (v x)
  have hF_lip : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    have hL_nn' : 0 ≤ (L : ℝ) := hL_nn
    rw [dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn' (norm_nonneg _))]
    intro x
    have hlap : |interiorLaplacian D k (neumannExtend D k v₁) x.1 -
        interiorLaplacian D k (neumannExtend D k v₂) x.1| ≤
        (2 * (Fintype.card D.interior : ℝ) * dmax) * ‖v₁ - v₂‖ := by
      have hdiff_eq : interiorLaplacian D k (neumannExtend D k v₁) x.1 -
          interiorLaplacian D k (neumannExtend D k v₂) x.1 =
          ∑ y : W, neumannExtend D k (v₁ - v₂) y * (D.weight k y x.1 / D.meas k x.1) -
          neumannExtend D k (v₁ - v₂) x.1 * ∑ y : W, D.weight k y x.1 / D.meas k x.1 := by
        simp only [interiorLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun y _ ↦ ?_) ?_
        · rw [← sub_mul, neumannExtend_sub]
        · rw [← sub_mul, neumannExtend_sub]
      have hsum_v : ∑ z : D.interior, |(v₁ - v₂) z| ≤
          (Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖ := by
        calc ∑ z : D.interior, |(v₁ - v₂) z|
          _ ≤ ∑ _z : D.interior, ‖v₁ - v₂‖ :=
              Finset.sum_le_sum fun z _ ↦ norm_le_pi_norm (v₁ - v₂) z
          _ = (Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖ := by simp
      have hdeg : ∑ y : W, D.weight k y x.1 / D.meas k x.1 ≤ dmax :=
        Finset.le_sup' (fun z : W ↦ ∑ y : W, D.weight k y z / D.meas k z) (Finset.mem_univ x.1)
      have h1 : |∑ y : W, neumannExtend D k (v₁ - v₂) y * (D.weight k y x.1 / D.meas k x.1)| ≤
          ((Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖) * dmax := by
        calc |∑ y : W, neumannExtend D k (v₁ - v₂) y * (D.weight k y x.1 / D.meas k x.1)|
          _ ≤ ∑ y : W, |neumannExtend D k (v₁ - v₂) y| *
                (D.weight k y x.1 / D.meas k x.1) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
              rw [abs_mul, abs_of_nonneg
                (div_nonneg ((D.isWeight k).nonneg y x.1) (D.meas_pos k x.1).le)]
          _ ≤ ∑ y : W, ((Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖) *
                (D.weight k y x.1 / D.meas k x.1) :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
                ((abs_neumannExtend_le D k (v₁ - v₂) y).trans hsum_v)
                (div_nonneg ((D.isWeight k).nonneg y x.1) (D.meas_pos k x.1).le)
          _ = ((Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖) *
                ∑ y : W, D.weight k y x.1 / D.meas k x.1 := by rw [← Finset.mul_sum]
          _ ≤ ((Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖) * dmax :=
              mul_le_mul_of_nonneg_left hdeg (by positivity)
      have h2 : |neumannExtend D k (v₁ - v₂) x.1 * ∑ y : W, D.weight k y x.1 / D.meas k x.1| ≤
          ((Fintype.card D.interior : ℝ) * ‖v₁ - v₂‖) * dmax := by
        rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun y _ ↦
          div_nonneg ((D.isWeight k).nonneg y x.1) (D.meas_pos k x.1).le)]
        exact mul_le_mul ((abs_neumannExtend_le D k (v₁ - v₂) x.1).trans hsum_v) hdeg
          (Finset.sum_nonneg fun y _ ↦
            div_nonneg ((D.isWeight k).nonneg y x.1) (D.meas_pos k x.1).le) (by positivity)
      rw [hdiff_eq]
      exact (abs_sub _ _).trans (by linarith)
    have hreac : |clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x)| ≤
        (a + 2 * β * M) * ‖v₁ - v₂‖ :=
      (clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le (v₁ x) (v₂ x)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v₁ - v₂) x) (by positivity))
    have hsplit : (F v₁ - F v₂) x =
        D.diff k * (interiorLaplacian D k (neumannExtend D k v₁) x.1 -
          interiorLaplacian D k (neumannExtend D k v₂) x.1) +
        (clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x)) := by
      simp only [Pi.sub_apply, F]; ring
    have hL_eq : (L : ℝ) = L_real := rfl
    rw [Real.norm_eq_abs, hsplit, hL_eq]
    calc |D.diff k * (interiorLaplacian D k (neumannExtend D k v₁) x.1 -
            interiorLaplacian D k (neumannExtend D k v₂) x.1) +
          (clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x))|
      _ ≤ D.diff k * |interiorLaplacian D k (neumannExtend D k v₁) x.1 -
            interiorLaplacian D k (neumannExtend D k v₂) x.1| +
          |clampedLogisticRHS a β M (v₁ x) - clampedLogisticRHS a β M (v₂ x)| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_pos (D.diff_pos k)]
      _ ≤ D.diff k * ((2 * (Fintype.card D.interior : ℝ) * dmax) * ‖v₁ - v₂‖) +
            (a + 2 * β * M) * ‖v₁ - v₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hlap (D.diff_pos k).le) hreac
      _ = L_real * ‖v₁ - v₂‖ := by dsimp only [L_real]; ring
  obtain ⟨v, hv_cont, hv_0, hv_deriv, hv_dIcc⟩ :=
    exists_global_ode_of_lipschitz hF_lip (fun x : D.interior ↦ u₀ x.1)
  let U : W → ℝ → ℝ := fun x t ↦ neumannExtend D k (v t) x
  have hU_0 : ∀ x : W, U x 0 = u₀ x := fun x ↦ by
    dsimp only [U]
    rw [hv_0]
    exact congrFun (eq_neumannExtend_of_boundaryOp_zero D (rfl : bkInt k = .neumannInt)
      (fun z hz ↦ by rw [← hbk_int u₀ z hz]; exact hu₀_bc z hz)) x
  have hU_bc : ∀ x ∉ D.interior, ∀ t ≥ 0, boundaryOp D bk k (fun y ↦ U y t) x = 0 := by
    intro x hx t _
    rw [hbk_int _ x hx]
    exact neumannExtend_boundaryOp D (rfl : bkInt k = .neumannInt) (v t) hx
  have hU_reg : IsTimeC1Ici (D.interior : Set W) U := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ D.interior
      · have heq : U x = fun t ↦ v t ⟨x, hx⟩ := funext fun t ↦ neumannExtend_in D k (v t) ⟨x, hx⟩
        rw [heq]
        exact (continuous_apply (⟨x, hx⟩ : D.interior)).comp_continuousOn hv_cont
      · have heq : U x = fun t ↦
            (∑ y : D.interior, v t y * (D.weight k y.1 x / D.meas k x)) /
              (∑ y : D.interior, D.weight k y.1 x / D.meas k x) := by
          ext t; simp [U, neumannExtend, hx]
        rw [heq]
        refine ContinuousOn.div_const ?_ _
        have hterm (y : D.interior) : ContinuousOn
            (fun t ↦ v t y * (D.weight k y.1 x / D.meas k x)) (Ici 0) :=
          ((continuous_apply y).comp_continuousOn hv_cont).mul continuousOn_const
        fun_prop
    · refine ⟨fun x t ↦ if hx : x ∈ D.interior then F (v t) ⟨x, hx⟩ else 0, ?_, ?_⟩
      · intro x hx
        have heq : (fun t ↦ if hx' : x ∈ D.interior then F (v t) ⟨x, hx'⟩ else 0) =
            fun t ↦ F (v t) ⟨x, hx⟩ := funext fun t ↦ dite_eq_left_of_eq_true (eq_true hx)
        change ContinuousOn (fun t ↦ if hx' : x ∈ D.interior then F (v t) ⟨x, hx'⟩ else 0) (Ioi 0)
        rw [heq]
        exact ((continuous_apply (⟨x, hx⟩ : D.interior)).comp hF_lip.continuous).comp_continuousOn
          (hv_cont.mono Ioi_subset_Ici_self)
      · intro x hx t ht
        have hx' : x ∈ D.interior := hx
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hx')]
        have heq : U x = fun τ ↦ v τ ⟨x, hx'⟩ := funext fun τ ↦ neumannExtend_in D k (v τ) ⟨x, hx'⟩
        rw [heq]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
          ⟨x, hx'⟩).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht))
  have hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_0]; exact hu₀_nn x
    · have hcmp := scalar_comparison_boundary D bkInt k hpos
        (f := fun _ _ s ↦ clampedLogisticRHS a β M s)
        (u_sub := fun _ _ ↦ 0) (u_sup := U)
        ⟨a + 2 * β * M, fun _ _ _ _ ↦ clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le _ _⟩
        ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
          fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩
        (isTimeC1On_of_isTimeC1Ici hU_reg)
        ⟨fun _ _ ↦ 0, fun y _ τ _ ↦ ⟨hasDerivWithinAt_const _ _ _, by
          simp [parabolicBoundaryVal_apply, clampedLogisticRHS, clamp0M]⟩⟩
        ⟨fun y τ ↦ if hy : y ∈ D.interior then F (v τ) ⟨y, hy⟩ else 0, fun y hy τ hτ ↦ by
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hy)]
          have heq : U y = fun s ↦ v s ⟨y, hy⟩ := funext fun s ↦ neumannExtend_in D k (v s) ⟨y, hy⟩
          refine ⟨?_, ?_⟩
          · rw [heq]
            exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
              ⟨y, hy⟩).hasFDerivAt.comp_hasDerivWithinAt τ
              (hv_dIcc t hpos τ (Ioc_subset_Icc_self hτ)))
          · rw [parabolicBoundaryVal_apply]
            have hUy : U y τ = v τ ⟨y, hy⟩ := neumannExtend_in D k (v τ) ⟨y, hy⟩
            rw [hUy]
            linarith⟩
        (fun z hz τ _ ↦ by
          rw [boundaryOp_const_neumann D (Or.inl rfl)]
          exact (neumannExtend_boundaryOp D (rfl : bkInt k = .neumannInt) (v τ) hz).ge)
        (fun y ↦ by rw [hU_0]; exact hu₀_nn y)
        x t ⟨hpos.le, le_rfl⟩
      exact hcmp
  have hU_le_M : ∀ x : W, ∀ t ≥ 0, U x t ≤ M := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hU_0]; exact hu₀_le_M x
    · have hcmp := scalar_comparison_boundary D bkInt k hpos
        (f := fun _ _ s ↦ clampedLogisticRHS a β M s)
        (u_sub := U) (u_sup := fun _ _ ↦ M)
        ⟨a + 2 * β * M, fun _ _ _ _ ↦ clampedLogisticRHS_lipschitz ha.le hβ.le hM_pos.le _ _⟩
        (isTimeC1On_of_isTimeC1Ici hU_reg)
        ⟨fun _ ↦ continuousOn_const, ⟨fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const,
          fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩⟩
        ⟨fun y τ ↦ if hy : y ∈ D.interior then F (v τ) ⟨y, hy⟩ else 0, fun y hy τ hτ ↦ by
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true hy)]
          have heq : U y = fun s ↦ v s ⟨y, hy⟩ := funext fun s ↦ neumannExtend_in D k (v s) ⟨y, hy⟩
          refine ⟨?_, ?_⟩
          · rw [heq]
            exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
              ⟨y, hy⟩).hasFDerivAt.comp_hasDerivWithinAt τ
              (hv_dIcc t hpos τ (Ioc_subset_Icc_self hτ)))
          · rw [parabolicBoundaryVal_apply]
            have hUy : U y τ = v τ ⟨y, hy⟩ := neumannExtend_in D k (v τ) ⟨y, hy⟩
            rw [hUy]
            linarith⟩
        ⟨fun _ _ ↦ 0, fun y _ _ _ ↦ ⟨hasDerivWithinAt_const _ _ _, by
          rw [parabolicBoundaryVal_apply, clampedLogisticRHS_eq hM_pos.le le_rfl]
          have hlap : interiorLaplacian D k (fun _ ↦ M) y = 0 := by simp
          rw [hlap, mul_zero, sub_zero]
          have hab : a - β * M ≤ 0 := by
            have := (div_le_iff₀ hβ).mp (le_max_left (a / β)
              (Finset.univ.sup' Finset.univ_nonempty u₀))
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le hab⟩⟩
        (fun z hz τ _ ↦ by
          rw [boundaryOp_const_neumann D (Or.inl rfl),
            neumannExtend_boundaryOp D (rfl : bkInt k = .neumannInt) (v τ) hz])
        (fun y ↦ by rw [hU_0]; exact hu₀_le_M y)
        x t ⟨hpos.le, le_rfl⟩
      exact hcmp
  have hU_sol : IsNeumannLogisticSol D bk k a β u₀ U := by
    refine ⟨hU_reg, fun x hx t ht ↦ ?_, hU_bc, hU_0⟩
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.interior ↦ ℝ)
      ⟨x, hx⟩).hasFDerivAt.comp_hasDerivAt t (hv_deriv t ht)
    have heq : U x = fun τ ↦ v τ ⟨x, hx⟩ := funext fun τ ↦ neumannExtend_in D k (v τ) ⟨x, hx⟩
    rw [heq]
    refine hd.congr_deriv ?_
    have hUx : U x t = v t ⟨x, hx⟩ := neumannExtend_in D k (v t) ⟨x, hx⟩
    dsimp only
    rw [ContinuousLinearMap.proj_apply]
    dsimp only [F]
    rw [← hUx, clampedLogisticRHS_eq (hU_nn x t ht.le) (hU_le_M x t ht.le)]
  refine ⟨U, hU_sol, hU_nn, ⟨M, hM_pos, hU_le_M⟩, fun V hV hV_nn x t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hV.2.2.2 x, hU_0 x]
  · obtain ⟨MV, hMV_pos, hMV⟩ :=
      exists_bound_on_Icc hpos.le (fun y ↦ (hV.1.1 y).mono Icc_subset_Ici_self)
    let Mtot := max M MV
    have hMtot_pos : 0 < Mtot := lt_of_lt_of_le hM_pos (le_max_left M MV)
    have hV_le_tot : ∀ y : W, ∀ τ ∈ Ioc 0 t, V y τ ≤ Mtot := fun y τ hτ ↦
      ((le_abs_self _).trans (hMV y τ (Ioc_subset_Icc_self hτ))).trans (le_max_right M MV)
    have hU_le_tot : ∀ y : W, ∀ τ ∈ Ioc 0 t, U y τ ≤ Mtot := fun y τ hτ ↦
      (hU_le_M y τ hτ.1.le).trans (le_max_left M MV)
    let uV' : W → ℝ → ℝ := fun y τ ↦
      D.diff k * interiorLaplacian D k (fun z ↦ V z τ) y + V y τ * (a - β * V y τ)
    let uU' : W → ℝ → ℝ := fun y τ ↦
      D.diff k * interiorLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
    have hVU := scalar_comparison_boundary D bkInt k hpos
      (f := fun _ _ s ↦ s * (a - β * s)) (u_sub := V) (u_sup := U)
      ⟨a + 2 * β * Mtot, fun y _ τ hτ ↦ logisticReaction_lipschitz_le ha.le hβ.le
        (hV_nn y τ hτ.1.le) (hV_le_tot y τ hτ) (hU_nn y τ hτ.1.le) (hU_le_tot y τ hτ)⟩
      (isTimeC1On_of_isTimeC1Ici hV.1) (isTimeC1On_of_isTimeC1Ici hU_sol.1)
      ⟨uV', fun y hy τ hτ ↦ ⟨(hV.2.1 y hy τ hτ.1).hasDerivWithinAt,
        by rw [parabolicBoundaryVal_apply]; dsimp only [uV']; linarith⟩⟩
      ⟨uU', fun y hy τ hτ ↦ ⟨(hU_sol.2.1 y hy τ hτ.1).hasDerivWithinAt,
        by rw [parabolicBoundaryVal_apply]; dsimp only [uU']; linarith⟩⟩
      (fun z hz τ hτ ↦ by
        rw [← hbk_int _ z hz, ← hbk_int _ z hz, hV.2.2.1 z hz τ hτ.1, hU_sol.2.2.1 z hz τ hτ.1])
      (fun y ↦ by rw [hV.2.2.2 y, hU_sol.2.2.2 y])
      x t ⟨hpos.le, le_rfl⟩
    have hUV := scalar_comparison_boundary D bkInt k hpos
      (f := fun _ _ s ↦ s * (a - β * s)) (u_sub := U) (u_sup := V)
      ⟨a + 2 * β * Mtot, fun y _ τ hτ ↦ logisticReaction_lipschitz_le ha.le hβ.le
        (hU_nn y τ hτ.1.le) (hU_le_tot y τ hτ) (hV_nn y τ hτ.1.le) (hV_le_tot y τ hτ)⟩
      (isTimeC1On_of_isTimeC1Ici hU_sol.1) (isTimeC1On_of_isTimeC1Ici hV.1)
      ⟨uU', fun y hy τ hτ ↦ ⟨(hU_sol.2.1 y hy τ hτ.1).hasDerivWithinAt,
        by rw [parabolicBoundaryVal_apply]; dsimp only [uU']; linarith⟩⟩
      ⟨uV', fun y hy τ hτ ↦ ⟨(hV.2.1 y hy τ hτ.1).hasDerivWithinAt,
        by rw [parabolicBoundaryVal_apply]; dsimp only [uV']; linarith⟩⟩
      (fun z hz τ hτ ↦ by
        rw [← hbk_int _ z hz, ← hbk_int _ z hz, hU_sol.2.2.1 z hz τ hτ.1, hV.2.2.1 z hz τ hτ.1])
      (fun y ↦ by rw [hU_sol.2.2.2 y, hV.2.2.2 y])
      x t ⟨hpos.le, le_rfl⟩
    exact le_antisymm hVU hUV

/-- Global asymptotic convergence `U(x, t) → a / β` as `t → ∞` for nontrivial nonnegative
solutions of the single-species Neumann logistic problem `\eqref{2}` (`[HL]` Theorem 5.6,
`\eqref{20220922-3}`). -/
theorem tendsto_neumannLogisticSol_atTop (D : BoundaryGraphData W m)
    (bk : Fin m → BoundaryKind) (k : Fin m)
    (hbk : bk k = .neumannInt ∨ bk k = .neumannFull)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {u₀ : W → ℝ} (hu₀_nn : ∀ x : W, 0 ≤ u₀ x) (hu₀_nt : ∃ x : W, u₀ x ≠ 0)
    {U : W → ℝ → ℝ} (hU : IsNeumannLogisticSol D bk k a β u₀ U)
    (hU_nn : ∀ x : W, ∀ t ≥ 0, 0 ≤ U x t) :
    ∀ x : W, Tendsto (U x) atTop (𝓝 (a / β)) := by
  classical
  obtain ⟨x_any, _⟩ := D.interior_nonempty
  have : Nonempty W := ⟨x_any⟩
  obtain ⟨M₁_bnd, _, hM₁_bnd⟩ :=
    exists_bound_on_Icc zero_le_one (fun y ↦ (hU.1.1 y).mono Icc_subset_Ici_self)
  let uU' : W → ℝ → ℝ := fun y τ ↦
    D.diff k * interiorLaplacian D k (fun z ↦ U z τ) y + U y τ * (a - β * U y τ)
  have hpos1 : ∀ x : W, 0 < U x 1 := by
    have hstr := strong_max_principle_boundary_gt (D.single k) (fun _ ↦ bk k) zero_lt_one
      (h := fun _ _ y τ ↦ -(a - β * U y τ))
      ⟨a + β * M₁_bnd, fun _ _ y _ τ hτ ↦ by
        have hle := hM₁_bnd y τ (Ioc_subset_Icc_self hτ)
        have h1 : |-(a - β * U y τ)| ≤ a + β * |U y τ| := by
          rw [abs_neg]; exact (abs_sub _ _).trans (by rw [abs_of_pos ha, abs_mul, abs_of_pos hβ])
        exact h1.trans (by nlinarith)⟩
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (fun _ ↦ isTimeC1On_of_isTimeC1Ici hU.1)
      (fun i ↦ by
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        refine ⟨uU', fun y hy τ hτ ↦ ⟨(hU.2.1 y hy τ hτ.1).hasDerivWithinAt, ?_⟩⟩
        rw [Fin.sum_univ_one, parabolicBoundaryVal_single, parabolicBoundaryVal_apply]
        dsimp only [uU']
        linarith)
      (fun _ y ↦ by rw [hU.2.2.2 y]; exact hu₀_nn y)
      (fun i z hz τ hτ ↦ by
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [boundaryOp_single]
        exact (hU.2.2.1 z hz τ hτ.1).ge)
      0 ⟨hu₀_nt.choose, by rw [hU.2.2.2]; exact hu₀_nt.choose_spec⟩
    have hndir : (fun _ : Fin 1 ↦ bk k) 0 ≠ .dirichlet := by
      rcases hbk with h | h <;> simp [h]
    exact fun x ↦ (hstr x 1 ⟨zero_lt_one, le_rfl⟩).2 hndir
  let m₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : W ↦ U x 1)
  let M₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : W ↦ U x 1)
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hpos1 x
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (hpos1 x_any)
    (Finset.le_sup' (fun x : W ↦ U x 1) (Finset.mem_univ x_any))
  have hm₁_le : ∀ x : W, m₁ ≤ U x 1 := fun x ↦
    Finset.inf'_le (fun y : W ↦ U y 1) (Finset.mem_univ x)
  have hM₁_ge : ∀ x : W, U x 1 ≤ M₁ := fun x ↦
    Finset.le_sup' (fun y : W ↦ U y 1) (Finset.mem_univ x)
  let uU_shift' : W → ℝ → ℝ := fun y s ↦
    D.diff k * interiorLaplacian D k (fun z ↦ U z (1 + s)) y + U y (1 + s) * (a - β * U y (1 + s))
  have hshift_cmp : ∀ (c : ℝ) (hc : 0 < c),
      (∀ x : W, c ≤ U x 1) → ∀ x : W, ∀ τ ≥ 0, logisticODESol a β c τ ≤ U x (1 + τ) := by
    intro c hc hc_le x τ hτ
    refine scalar_comparison_boundary_Ici D bk k le_rfl
      (f := fun _ _ s ↦ s * (a - β * s))
      (u_sub := fun _ s ↦ logisticODESol a β c s)
      (u_sup := fun y s ↦ U y (1 + s))
      (fun T hT ↦ ?_)
      (isTimeC1Ici_const_logisticODESol (D.interior : Set W) ha hβ hc)
      (isTimeC1Ici_shift zero_le_one hU.1)
      ⟨fun _ s ↦ logisticODESol a β c s * (a - β * logisticODESol a β c s),
        fun y _ s hs ↦ ⟨hasDerivAt_logisticODESol ha hβ hc (mem_Ioi.mp hs).le, by
          have hlap : interiorLaplacian D k (fun _ ↦ logisticODESol a β c s) y = 0 := by simp
          rw [parabolicBoundaryVal_apply, hlap, mul_zero, sub_zero]⟩⟩
      ⟨uU_shift',
        fun y hy s hs ↦ ⟨by
          simpa [Function.comp_def, uU_shift'] using
            (hU.2.1 y hy (1 + s) (by linarith)).comp s ((hasDerivAt_id s).const_add 1), by
          rw [parabolicBoundaryVal_apply]; dsimp only [uU_shift']; linarith⟩⟩
      (fun z hz s _ ↦ by
        rw [boundaryOp_const_neumann D hbk, hU.2.2.1 z hz (1 + s) (by linarith)])
      (fun y ↦ by simpa [logisticODESol_zero ha.ne'] using hc_le y)
      x τ hτ
    · obtain ⟨MT, _, hMT⟩ := exists_bound_on_Icc (show 0 ≤ 1 + T by linarith)
        (fun y ↦ (hU.1.1 y).mono Icc_subset_Ici_self)
      let Mtot := max (max c (a / β)) MT
      refine ⟨a + 2 * β * Mtot, fun y _ s hs ↦ logisticReaction_lipschitz_le ha.le hβ.le
        (logisticODESol_pos ha hβ hc hs.1.le).le
        ((logisticODESol_le_max ha hβ hc hs.1.le).trans (le_max_left _ _))
        (hU_nn y (1 + s) (by linarith [hs.1]))
        (((le_abs_self _).trans (hMT y (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)).trans
          (le_max_right _ _))⟩
  have hshift_cmp_hi : ∀ (c : ℝ) (hc : 0 < c),
      (∀ x : W, U x 1 ≤ c) → ∀ x : W, ∀ τ ≥ 0, U x (1 + τ) ≤ logisticODESol a β c τ := by
    intro c hc hc_ge x τ hτ
    refine scalar_comparison_boundary_Ici D bk k le_rfl
      (f := fun _ _ s ↦ s * (a - β * s))
      (u_sub := fun y s ↦ U y (1 + s))
      (u_sup := fun _ s ↦ logisticODESol a β c s)
      (fun T hT ↦ ?_)
      (isTimeC1Ici_shift zero_le_one hU.1)
      (isTimeC1Ici_const_logisticODESol (D.interior : Set W) ha hβ hc)
      ⟨uU_shift',
        fun y hy s hs ↦ ⟨by
          simpa [Function.comp_def, uU_shift'] using
            (hU.2.1 y hy (1 + s) (by linarith)).comp s ((hasDerivAt_id s).const_add 1), by
          rw [parabolicBoundaryVal_apply]; dsimp only [uU_shift']; linarith⟩⟩
      ⟨fun _ s ↦ logisticODESol a β c s * (a - β * logisticODESol a β c s),
        fun y _ s hs ↦ ⟨hasDerivAt_logisticODESol ha hβ hc (mem_Ioi.mp hs).le, by
          have hlap : interiorLaplacian D k (fun _ ↦ logisticODESol a β c s) y = 0 := by simp
          rw [parabolicBoundaryVal_apply, hlap, mul_zero, sub_zero]⟩⟩
      (fun z hz s _ ↦ by
        rw [boundaryOp_const_neumann D hbk, hU.2.2.1 z hz (1 + s) (by linarith)])
      (fun y ↦ by simpa [logisticODESol_zero ha.ne'] using hc_ge y)
      x τ hτ
    · obtain ⟨MT, _, hMT⟩ := exists_bound_on_Icc (show 0 ≤ 1 + T by linarith)
        (fun y ↦ (hU.1.1 y).mono Icc_subset_Ici_self)
      let Mtot := max (max c (a / β)) MT
      refine ⟨a + 2 * β * Mtot, fun y _ s hs ↦ logisticReaction_lipschitz_le ha.le hβ.le
        (hU_nn y (1 + s) (by linarith [hs.1]))
        (((le_abs_self _).trans (hMT y (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)).trans
          (le_max_right _ _))
        (logisticODESol_pos ha hβ hc hs.1.le).le
        ((logisticODESol_le_max ha hβ hc hs.1.le).trans (le_max_left _ _))⟩
  intro x
  rw [← tendsto_shift_atTop_iff (1 : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_logisticODESol_atTop ha hβ hm₁_pos)
    (tendsto_logisticODESol_atTop ha hβ hM₁_pos) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact hshift_cmp m₁ hm₁_pos hm₁_le x τ hτ
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact hshift_cmp_hi M₁ hM₁_pos hM₁_ge x τ hτ

end NeumannAndWholeLogistic

end Papers.arxiv_2209_13327
