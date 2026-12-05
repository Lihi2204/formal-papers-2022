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

import PaperLib.Combinatorics.WeightedGraph.DirichletSpectrum
import Papers.arxiv_2209_13327.DirichletDynamics
import Papers.arxiv_2209_13327.GlobalWellPosedness
import Papers.arxiv_2209_13327.NeumannDynamics
import Papers.arxiv_2209_13327.WholeDynamics

/-!
# Section 5 Examples and Joint Non-Vacuity Witnesses

This module formalizes the concrete graph examples from Section 5 of Hu and Lei
(`arXiv:2209.13327`):
- `example_5_1_*` (`Example \ref{e1}`): 5-vertex graph `\bar{Ω}` with `Ω = {x₁, x₂, x₃}` and
  `∂Ω = {x₄, x₅}`, demonstrating all regimes of `Theorem \ref{m}` (`theorem_1_2_neumann_dynamics`).
- `example_5_2_*` (`Example \ref{61}`): complete graph `K_3` without boundary, demonstrating all
  regimes of `Theorem \ref{m2}` (`theorem_1_5_whole_dynamics`).
- `dirichlet_coexistence_witness`: unconditional finite-graph witness satisfying all hypotheses of
  `Theorem \ref{m1}` part `(iii)` (`theorem_1_3_dirichlet_dynamics`), including `\eqref{k1}`,
  `\eqref{d}`, and `\eqref{tj}`.

## Source correspondence

Corresponds to `sy1019.tex` (`arXiv:2209.13327`):
- Section 5 (`Example \ref{e1}`, lines 1342–1424; `Example \ref{61}`, lines 1426–1509).

## Formalization notes

In Section 5 of `sy1019.tex` (`arXiv:2209.13327v1`):
1. `Example \ref{e1}` (lines 1367, 1417, 1421) lists initial data only on the interior
   `Ω = {x₁, x₂, x₃}`; `example51Graph` extends `u₀, v₀` to `∂Ω = {x₄, x₅}` by the unique
   values satisfying the zero-Neumann boundary condition (`u₀(x₄) = u₀(x₁)`, `u₀(x₅) = u₀(x₃)`).
2. `Example \ref{61}` (lines 1456–1506) refers to `Theorem \ref{m1}` and `\eqref{20220904-3}`
   (the Dirichlet boundary problem) instead of `Theorem \ref{m2}` and `\eqref{41}` (the whole-graph
   problem without boundary) and reuses `th24.eps` for both subfigures of `Figure \ref{fig5}`
   (lines 1494–1495); `example_5_2_case1`–`case4` apply `theorem_1_5_whole_dynamics`.
-/

public section

namespace Papers.arxiv_2209_13327

open Filter Set
open scoped Topology

/-! ### Example 5.1: 5-Vertex Neumann Graph -/

section Example51

private def example51Weight (x y : Fin 5) : ℝ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
     (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
     (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
     (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨
     (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) then 1 else 0

private lemma isWeight_example51 : WeightedGraph.IsGraphWeight example51Weight := by
  rw [WeightedGraph.isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [example51Weight]
  · fin_cases i <;> fin_cases j <;> norm_num [example51Weight]
  · fin_cases i <;> norm_num [example51Weight]

/-- The 5-vertex graph-with-boundary `\bar{Ω}` of `Example \ref{e1}`: `Ω = {x₁, x₂, x₃}`
(`0, 1, 2`), `∂Ω = {x₄, x₅}` (`3, 4`), unit weights on `{x₁x₂, x₂x₃, x₁x₃, x₁x₄, x₃x₅}`, degree
measure `μ`, and `d₁ = d₂ = 1`. -/
noncomputable def example51Graph : BoundaryGraphData (Fin 5) 2 where
  interior := {0, 1, 2}
  interior_nonempty := ⟨0, by decide⟩
  boundary_nonempty := ⟨3, by decide⟩
  weight := fun _ ↦ example51Weight
  meas := fun _ x ↦ if x = 0 ∨ x = 2 then 3 else if x = 1 then 2 else 1
  diff := fun _ ↦ 1
  isWeight := fun _ ↦ isWeight_example51
  meas_pos := fun _ x ↦ by fin_cases x <;> norm_num
  diff_pos := fun _ ↦ one_pos
  boundary_adj := fun _ z hz ↦ by
    fin_cases z
    · simp at hz
    · simp at hz
    · simp at hz
    · exact ⟨0, by decide, by norm_num [example51Weight]⟩
    · exact ⟨2, by decide, by norm_num [example51Weight]⟩
  interior_connected := fun _ ↦ by
    let x₀ : ({0, 1, 2} : Finset (Fin 5)) := ⟨0, by decide⟩
    have hreach : ∀ b : ({0, 1, 2} : Finset (Fin 5)),
        ((WeightedGraph.supportGraph example51Weight isWeight_example51).induce
          (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5))).Reachable x₀ b := by
      rintro ⟨b, hb⟩
      fin_cases b
      · exact SimpleGraph.Reachable.refl x₀
      · exact SimpleGraph.Adj.reachable
          ((WeightedGraph.supportGraph_adj example51Weight isWeight_example51 0 1).mpr
            (by norm_num [example51Weight]))
      · exact SimpleGraph.Adj.reachable
          ((WeightedGraph.supportGraph_adj example51Weight isWeight_example51 0 2).mpr
            (by norm_num [example51Weight]))
      · simp at hb
      · simp at hb
    exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩

private lemma example51_neumann_compat {u₀ v₀ : Fin 5 → ℝ}
    (hu3 : u₀ 3 = u₀ 0) (hu4 : u₀ 4 = u₀ 2) (hv3 : v₀ 3 = v₀ 0) (hv4 : v₀ 4 = v₀ 2) :
    ∀ x ∉ example51Graph.interior,
      boundaryOp example51Graph (fun _ ↦ .neumannInt) 0 u₀ x = 0 ∧
      boundaryOp example51Graph (fun _ ↦ .neumannInt) 1 v₀ x = 0 := by
  intro x hx
  have hx' : x = 3 ∨ x = 4 := by fin_cases x <;> simp_all [example51Graph]
  rcases hx' with rfl | rfl
  · simp [boundaryOp_neumannInt, example51Graph, example51Weight, hu3, hv3]
  · simp [boundaryOp_neumannInt, example51Graph, example51Weight, hu4, hv4]

/-- Initial density profile `u₀` for `Example \ref{e1}` cases `(i)`–`(iii)`. -/
def example51_u0Base : Fin 5 → ℝ := ![7, 6, 5, 7, 5]

/-- Initial density profile `v₀` for `Example \ref{e1}` cases `(i)`–`(iii)`. -/
def example51_v0Base : Fin 5 → ℝ := ![4, 3, 2, 4, 2]

private lemma example51_u0Base_nn : ∀ x : Fin 5, 0 ≤ example51_u0Base x := fun x ↦ by
  fin_cases x <;> norm_num [example51_u0Base]

private lemma example51_v0Base_nn : ∀ x : Fin 5, 0 ≤ example51_v0Base x := fun x ↦ by
  fin_cases x <;> norm_num [example51_v0Base]

private lemma example51_base_sol (p : LVParams) :
    ∃ u v : Fin 5 → ℝ → ℝ,
      IsLVBoundarySol example51Graph .neumannInt p example51_u0Base example51_v0Base u v ∧
      (∀ x : Fin 5, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ((p.a₁ / p.a₂ < p.b₁ / p.b₂ → p.a₁ / p.a₂ < p.c₁ / p.c₂ →
        ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂))) ∧
       (p.b₁ / p.b₂ < p.a₁ / p.a₂ → p.c₁ / p.c₂ < p.a₁ / p.a₂ →
        ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
       (p.c₁ / p.c₂ < p.a₁ / p.a₂ → p.a₁ / p.a₂ < p.b₁ / p.b₂ →
        ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 (lvXi p)) ∧ Tendsto (v x) atTop (𝓝 (lvEta p)))) := by
  obtain ⟨u, v, hsol, hnn, _, _⟩ := existsUnique_lvBoundarySol example51Graph .neumannInt
    (Or.inl rfl) p example51_u0Base_nn example51_v0Base_nn
    (example51_neumann_compat rfl rfl rfl rfl)
  have hdyn := theorem_1_2_neumann_dynamics example51Graph p hsol
    example51_u0Base_nn example51_v0Base_nn
    ⟨0, by norm_num [example51_u0Base]⟩ ⟨0, by norm_num [example51_v0Base]⟩
  exact ⟨u, v, hsol, hnn, hdyn.1, hdyn.2.1, hdyn.2.2.1⟩

/-- **Example 5.1(i)**: for `a₁=1, b₁=2, c₁=2, a₂=1, b₂=1, c₂=1`, the unique
solution converges to `(0, 1)`. -/
theorem example_5_1_case1 :
    let p : LVParams := ⟨1, 2, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ u v : Fin 5 → ℝ → ℝ,
      IsLVBoundarySol example51Graph .neumannInt p example51_u0Base example51_v0Base u v ∧
      (∀ x : Fin 5, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 1) := by
  intro p
  obtain ⟨u, v, hsol, hnn, h1, _, _⟩ := example51_base_sol p
  exact ⟨u, v, hsol, hnn, fun x ↦ by simpa [p] using h1 (by norm_num [p]) (by norm_num [p]) x⟩

/-- **Example 5.1(ii)**: for `a₁=2, b₁=1, c₁=1, a₂=1, b₂=1, c₂=2`, the unique
solution converges to `(2, 0)`. -/
theorem example_5_1_case2 :
    let p : LVParams := ⟨2, 1, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ u v : Fin 5 → ℝ → ℝ,
      IsLVBoundarySol example51Graph .neumannInt p example51_u0Base example51_v0Base u v ∧
      (∀ x : Fin 5, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 2) ∧ Tendsto (v x) atTop (𝓝 0) := by
  intro p
  obtain ⟨u, v, hsol, hnn, _, h2, _⟩ := example51_base_sol p
  exact ⟨u, v, hsol, hnn, fun x ↦ by simpa [p] using h2 (by norm_num [p]) (by norm_num [p]) x⟩

/-- **Example 5.1(iii)**: for `a₁=2, b₁=1, c₁=1, a₂=3, b₂=1, c₂=2`, `(ξ, η) = (1, 1)`
and the unique solution converges to `(1, 1)`. -/
theorem example_5_1_case3 :
    let p : LVParams := ⟨2, 1, 1, 3, 1, 2, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ u v : Fin 5 → ℝ → ℝ,
      IsLVBoundarySol example51Graph .neumannInt p example51_u0Base example51_v0Base u v ∧
      (∀ x : Fin 5, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 1) ∧ Tendsto (v x) atTop (𝓝 1) := by
  intro p
  obtain ⟨u, v, hsol, hnn, _, _, h3⟩ := example51_base_sol p
  have hxi : lvXi p = 1 := by simp only [lvXi_def, lvDet_def, p]; norm_num
  have heta : lvEta p = 1 := by simp only [lvEta_def, lvDet_def, p]; norm_num
  exact ⟨u, v, hsol, hnn, fun x ↦ by
    simpa [hxi, heta] using h3 (by norm_num [p]) (by norm_num [p]) x⟩

/-- **Example 5.1(iv)**: in the bistable regime `a₁=2, b₁=1, c₁=3, a₂=1, b₂=1, c₂=1`
(`ξ = η = 1/2`), initial state `(0.6, 1.1, 1.8), (0.1, 0.3, 0.45)` converges to `(2, 0)` while
`(0.1, 0.3, 0.4), (0.6, 0.78, 0.9)` converges to `(0, 1)`. -/
theorem example_5_1_case4 :
    let p : LVParams := ⟨2, 1, 3, 1, 1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let u₀a : Fin 5 → ℝ := ![0.6, 1.1, 1.8, 0.6, 1.8]
    let v₀a : Fin 5 → ℝ := ![0.1, 0.3, 0.45, 0.1, 0.45]
    let u₀b : Fin 5 → ℝ := ![0.1, 0.3, 0.4, 0.1, 0.4]
    let v₀b : Fin 5 → ℝ := ![0.6, 0.78, 0.9, 0.6, 0.9]
    (∃ u v : Fin 5 → ℝ → ℝ,
      IsLVBoundarySol example51Graph .neumannInt p u₀a v₀a u v ∧
      (∀ x : Fin 5, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 2) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    (∃ u v : Fin 5 → ℝ → ℝ,
      IsLVBoundarySol example51Graph .neumannInt p u₀b v₀b u v ∧
      (∀ x : Fin 5, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 5, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 1)) := by
  intro p u₀a v₀a u₀b v₀b
  have hxi : lvXi p = 1 / 2 := by simp only [lvXi_def, lvDet_def, p]; norm_num
  have heta : lvEta p = 1 / 2 := by simp only [lvEta_def, lvDet_def, p]; norm_num
  refine ⟨?_, ?_⟩
  · have hu_nn : ∀ x : Fin 5, 0 ≤ u₀a x := fun x ↦ by fin_cases x <;> norm_num [u₀a]
    have hv_nn : ∀ x : Fin 5, 0 ≤ v₀a x := fun x ↦ by fin_cases x <;> norm_num [v₀a]
    obtain ⟨u, v, hsol, hnn, _, _⟩ := existsUnique_lvBoundarySol example51Graph .neumannInt
      (Or.inl rfl) p hu_nn hv_nn (example51_neumann_compat rfl rfl rfl rfl)
    have hlim := ((theorem_1_2_neumann_dynamics example51Graph p hsol hu_nn hv_nn
      ⟨0, by norm_num [u₀a]⟩ ⟨0, by norm_num [v₀a]⟩).2.2.2
      (by norm_num [p]) (by norm_num [p])).1
      (fun x ↦ by rw [hxi]; fin_cases x <;> norm_num [u₀a, p])
      (fun x ↦ by rw [heta]; fin_cases x <;> norm_num [v₀a])
    refine ⟨u, v, hsol, hnn, fun x ↦ ?_⟩
    simpa [p] using hlim x
  · have hu_nn : ∀ x : Fin 5, 0 ≤ u₀b x := fun x ↦ by fin_cases x <;> norm_num [u₀b]
    have hv_nn : ∀ x : Fin 5, 0 ≤ v₀b x := fun x ↦ by fin_cases x <;> norm_num [v₀b]
    obtain ⟨u, v, hsol, hnn, _, _⟩ := existsUnique_lvBoundarySol example51Graph .neumannInt
      (Or.inl rfl) p hu_nn hv_nn (example51_neumann_compat rfl rfl rfl rfl)
    have hlim := ((theorem_1_2_neumann_dynamics example51Graph p hsol hu_nn hv_nn
      ⟨0, by norm_num [u₀b]⟩ ⟨0, by norm_num [v₀b]⟩).2.2.2
      (by norm_num [p]) (by norm_num [p])).2
      (fun x ↦ by rw [hxi]; fin_cases x <;> norm_num [u₀b])
      (fun x ↦ by rw [heta]; fin_cases x <;> norm_num [v₀b, p])
    refine ⟨u, v, hsol, hnn, fun x ↦ ?_⟩
    simpa [p] using hlim x

end Example51

/-! ### Example 5.2: Complete Graph `K_3` Without Boundary -/

section Example52

private def example52Weight (x y : Fin 3) : ℝ := if x = y then 0 else 1

private lemma isWeight_example52 : WeightedGraph.IsGraphWeight example52Weight := by
  rw [WeightedGraph.isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [example52Weight]
  · fin_cases i <;> fin_cases j <;> norm_num [example52Weight]
  · fin_cases i <;> norm_num [example52Weight]

/-- The complete 3-vertex graph `K_3` of `Example \ref{61}` without boundary, unit off-diagonal
weights, `μ ≡ 2`, and `d₁ = d₂ = 1`. -/
noncomputable def example52Graph : WholeGraphData (Fin 3) 2 where
  weight := fun _ ↦ example52Weight
  meas := fun _ _ ↦ 2
  diff := fun _ ↦ 1
  isWeight := fun _ ↦ isWeight_example52
  meas_pos := fun _ _ ↦ by norm_num
  diff_pos := fun _ ↦ one_pos
  connected := fun _ ↦ by
    have hreach : ∀ b : Fin 3,
        (WeightedGraph.supportGraph example52Weight isWeight_example52).Reachable 0 b := by
      intro b; fin_cases b
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable
          ((WeightedGraph.supportGraph_adj example52Weight isWeight_example52 0 1).mpr
            (by norm_num [example52Weight]))
      · exact SimpleGraph.Adj.reachable
          ((WeightedGraph.supportGraph_adj example52Weight isWeight_example52 0 2).mpr
            (by norm_num [example52Weight]))
    exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩

/-- Initial density profile `u₀` for `Example \ref{61}` cases `(i)`–`(iii)`. -/
def example52_u0Base : Fin 3 → ℝ := ![7, 6, 5]

/-- Initial density profile `v₀` for `Example \ref{61}` cases `(i)`–`(iii)`. -/
def example52_v0Base : Fin 3 → ℝ := ![4, 3, 2]

private lemma example52_u0Base_nn : ∀ x : Fin 3, 0 ≤ example52_u0Base x := fun x ↦ by
  fin_cases x <;> norm_num [example52_u0Base]

private lemma example52_v0Base_nn : ∀ x : Fin 3, 0 ≤ example52_v0Base x := fun x ↦ by
  fin_cases x <;> norm_num [example52_v0Base]

private lemma example52_base_sol (p : LVParams) :
    ∃ u v : Fin 3 → ℝ → ℝ,
      IsLVWholeSol example52Graph p example52_u0Base example52_v0Base u v ∧
      (∀ x : Fin 3, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ((p.a₁ / p.a₂ < p.b₁ / p.b₂ → p.a₁ / p.a₂ < p.c₁ / p.c₂ →
        ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 (p.a₂ / p.c₂))) ∧
       (p.b₁ / p.b₂ < p.a₁ / p.a₂ → p.c₁ / p.c₂ < p.a₁ / p.a₂ →
        ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 (p.a₁ / p.b₁)) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
       (p.c₁ / p.c₂ < p.a₁ / p.a₂ → p.a₁ / p.a₂ < p.b₁ / p.b₂ →
        ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 (lvXi p)) ∧ Tendsto (v x) atTop (𝓝 (lvEta p)))) := by
  obtain ⟨u, v, hsol, hnn, _, _⟩ :=
    existsUnique_lvWholeSol example52Graph p example52_u0Base_nn example52_v0Base_nn
  have hdyn := theorem_1_5_whole_dynamics example52Graph p hsol
    example52_u0Base_nn example52_v0Base_nn
    ⟨0, by norm_num [example52_u0Base]⟩ ⟨0, by norm_num [example52_v0Base]⟩
  exact ⟨u, v, hsol, hnn, hdyn.1, hdyn.2.1, hdyn.2.2.1⟩

/-- **Example 5.2(i)**: for `a₁=1, b₁=2, c₁=2, a₂=1, b₂=1, c₂=1` on `K_3`, the
unique solution converges to `(0, 1)`. -/
theorem example_5_2_case1 :
    let p : LVParams := ⟨1, 2, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ u v : Fin 3 → ℝ → ℝ,
      IsLVWholeSol example52Graph p example52_u0Base example52_v0Base u v ∧
      (∀ x : Fin 3, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 1) := by
  intro p
  obtain ⟨u, v, hsol, hnn, h1, _, _⟩ := example52_base_sol p
  exact ⟨u, v, hsol, hnn, fun x ↦ by simpa [p] using h1 (by norm_num [p]) (by norm_num [p]) x⟩

/-- **Example 5.2(ii)**: for `a₁=2, b₁=1, c₁=1, a₂=1, b₂=1, c₂=2` on `K_3`, the
unique solution converges to `(2, 0)`. -/
theorem example_5_2_case2 :
    let p : LVParams := ⟨2, 1, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ u v : Fin 3 → ℝ → ℝ,
      IsLVWholeSol example52Graph p example52_u0Base example52_v0Base u v ∧
      (∀ x : Fin 3, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 2) ∧ Tendsto (v x) atTop (𝓝 0) := by
  intro p
  obtain ⟨u, v, hsol, hnn, _, h2, _⟩ := example52_base_sol p
  exact ⟨u, v, hsol, hnn, fun x ↦ by simpa [p] using h2 (by norm_num [p]) (by norm_num [p]) x⟩

/-- **Example 5.2(iii)**: for `a₁=2, b₁=1, c₁=1, a₂=3, b₂=1, c₂=2` on `K_3`,
`(ξ, η) = (1, 1)` and the unique solution converges to `(1, 1)`. -/
theorem example_5_2_case3 :
    let p : LVParams := ⟨2, 1, 1, 3, 1, 2, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    ∃ u v : Fin 3 → ℝ → ℝ,
      IsLVWholeSol example52Graph p example52_u0Base example52_v0Base u v ∧
      (∀ x : Fin 3, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 1) ∧ Tendsto (v x) atTop (𝓝 1) := by
  intro p
  obtain ⟨u, v, hsol, hnn, _, _, h3⟩ := example52_base_sol p
  have hxi : lvXi p = 1 := by simp only [lvXi_def, lvDet_def, p]; norm_num
  have heta : lvEta p = 1 := by simp only [lvEta_def, lvDet_def, p]; norm_num
  exact ⟨u, v, hsol, hnn, fun x ↦ by
    simpa [hxi, heta] using h3 (by norm_num [p]) (by norm_num [p]) x⟩

/-- **Example 5.2(iv)**: in the bistable regime on `K_3`, initial state
`(0.6, 1.1, 1.8), (0.1, 0.3, 0.45)` converges to `(2, 0)` while `(0.1, 0.3, 0.4), (0.6, 0.78, 0.9)`
converges to `(0, 1)`. -/
theorem example_5_2_case4 :
    let p : LVParams := ⟨2, 1, 3, 1, 1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let u₀a : Fin 3 → ℝ := ![0.6, 1.1, 1.8]
    let v₀a : Fin 3 → ℝ := ![0.1, 0.3, 0.45]
    let u₀b : Fin 3 → ℝ := ![0.1, 0.3, 0.4]
    let v₀b : Fin 3 → ℝ := ![0.6, 0.78, 0.9]
    (∃ u v : Fin 3 → ℝ → ℝ,
      IsLVWholeSol example52Graph p u₀a v₀a u v ∧
      (∀ x : Fin 3, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 2) ∧ Tendsto (v x) atTop (𝓝 0)) ∧
    (∃ u v : Fin 3 → ℝ → ℝ,
      IsLVWholeSol example52Graph p u₀b v₀b u v ∧
      (∀ x : Fin 3, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∀ x : Fin 3, Tendsto (u x) atTop (𝓝 0) ∧ Tendsto (v x) atTop (𝓝 1)) := by
  intro p u₀a v₀a u₀b v₀b
  have hxi : lvXi p = 1 / 2 := by simp only [lvXi_def, lvDet_def, p]; norm_num
  have heta : lvEta p = 1 / 2 := by simp only [lvEta_def, lvDet_def, p]; norm_num
  refine ⟨?_, ?_⟩
  · have hu_nn : ∀ x : Fin 3, 0 ≤ u₀a x := fun x ↦ by fin_cases x <;> norm_num [u₀a]
    have hv_nn : ∀ x : Fin 3, 0 ≤ v₀a x := fun x ↦ by fin_cases x <;> norm_num [v₀a]
    obtain ⟨u, v, hsol, hnn, _, _⟩ := existsUnique_lvWholeSol example52Graph p hu_nn hv_nn
    have hlim := ((theorem_1_5_whole_dynamics example52Graph p hsol hu_nn hv_nn
      ⟨0, by norm_num [u₀a]⟩ ⟨0, by norm_num [v₀a]⟩).2.2.2
      (by norm_num [p]) (by norm_num [p])).1
      (fun x ↦ by rw [hxi]; fin_cases x <;> norm_num [u₀a, p])
      (fun x ↦ by rw [heta]; fin_cases x <;> norm_num [v₀a])
    refine ⟨u, v, hsol, hnn, fun x ↦ ?_⟩
    simpa [p] using hlim x
  · have hu_nn : ∀ x : Fin 3, 0 ≤ u₀b x := fun x ↦ by fin_cases x <;> norm_num [u₀b]
    have hv_nn : ∀ x : Fin 3, 0 ≤ v₀b x := fun x ↦ by fin_cases x <;> norm_num [v₀b]
    obtain ⟨u, v, hsol, hnn, _, _⟩ := existsUnique_lvWholeSol example52Graph p hu_nn hv_nn
    have hlim := ((theorem_1_5_whole_dynamics example52Graph p hsol hu_nn hv_nn
      ⟨0, by norm_num [u₀b]⟩ ⟨0, by norm_num [v₀b]⟩).2.2.2
      (by norm_num [p]) (by norm_num [p])).2
      (fun x ↦ by rw [hxi]; fin_cases x <;> norm_num [u₀b])
      (fun x ↦ by rw [heta]; fin_cases x <;> norm_num [v₀b, p])
    refine ⟨u, v, hsol, hnn, fun x ↦ ?_⟩
    simpa [p] using hlim x

end Example52

/-! ### Unconditional Joint Non-Vacuity Witness for `Theorem \ref{m1}` `(iii)` -/

section DirichletWitness

private def dirWitnessWeight (x y : Fin 2) : ℝ := if x = y then 0 else 1

private lemma isWeight_dirWitness : WeightedGraph.IsGraphWeight dirWitnessWeight := by
  rw [WeightedGraph.isGraphWeight_finite_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [dirWitnessWeight]
  · fin_cases i <;> fin_cases j <;> norm_num [dirWitnessWeight]
  · fin_cases i <;> norm_num [dirWitnessWeight]

/-- Two-vertex Dirichlet witness graph (`Ω = {0}`, `∂Ω = {1}`, `ω(0,1) = 1`, `μ ≡ 1`,
`d₁ = d₂ = 1`). -/
noncomputable def dirWitnessGraph : BoundaryGraphData (Fin 2) 2 where
  interior := {0}
  interior_nonempty := ⟨0, by decide⟩
  boundary_nonempty := ⟨1, by decide⟩
  weight := fun _ ↦ dirWitnessWeight
  meas := fun _ _ ↦ 1
  diff := fun _ ↦ 1
  isWeight := fun _ ↦ isWeight_dirWitness
  meas_pos := fun _ _ ↦ one_pos
  diff_pos := fun _ ↦ one_pos
  boundary_adj := fun _ z hz ↦ by
    fin_cases z
    · simp at hz
    · exact ⟨0, by decide, by norm_num [dirWitnessWeight]⟩
  interior_connected := fun _ ↦ by
    have : Nonempty ({0} : Finset (Fin 2)) := ⟨⟨0, by decide⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;> simp at ha hb ⊢

/-- Joint non-vacuity witness for `theorem_1_3_dirichlet_dynamics` part `(iii)`: on
`dirWitnessGraph` with `a₁ = a₂ = 3`, `b₁ = c₂ = 1`, `c₁ = b₂ = 1 / 2`, all hypotheses of
`Theorem \ref{m1}` `(iii)`—including `\eqref{k1}`, `\eqref{d}`, and `\eqref{tj}`—hold
unconditionally, yielding convergence to the unique positive coexistence steady state. -/
theorem dirichlet_coexistence_witness :
    let p : LVParams := ⟨3, 1, 1 / 2, 3, 1 / 2, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    let φ : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else 0
    ∃ u v : Fin 2 → ℝ → ℝ,
      IsLVBoundarySol dirWitnessGraph .dirichlet p φ φ u v ∧
      (∀ x : Fin 2, ∀ t ≥ 0, 0 ≤ u x t ∧ 0 ≤ v x t) ∧
      ∃ sBar rUnder sUnder rBar : Fin 2 → ℝ,
        IsLVBoundarySteadyState dirWitnessGraph .dirichlet p sBar rUnder ∧
        IsLVBoundarySteadyState dirWitnessGraph .dirichlet p sUnder rBar ∧
        sBar = sUnder ∧ rBar = rUnder ∧
        ∀ x : Fin 2, Tendsto (u x) atTop (𝓝 (sBar x)) ∧ Tendsto (v x) atTop (𝓝 (rBar x)) := by
  intro p φ
  have hφ_ne : φ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [φ] at this
  have hφ_out : ∀ x ∉ dirWitnessGraph.interior, φ x = 0 := fun x hx ↦ by
    fin_cases x <;> simp_all [dirWitnessGraph, φ]
  have hφ_in : ∀ x ∈ dirWitnessGraph.interior, 0 < φ x := fun x hx ↦ by
    fin_cases x <;> simp_all [dirWitnessGraph, φ]
  have heig : WeightedGraph.IsDirichletEigenpair (dirWitnessGraph.weight 0)
      (dirWitnessGraph.meas 0) dirWitnessGraph.interior 1 φ := by
    refine ⟨hφ_ne, hφ_out, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := by fin_cases x <;> simp_all [dirWitnessGraph]
    subst hx0
    simp [WeightedGraph.measureLaplacian_eq_inv_mul_sum, dirWitnessGraph, dirWitnessWeight, φ]
  have hnn0 : ∀ x : Fin 2, 0 ≤ φ x := fun x ↦ by fin_cases x <;> norm_num [φ]
  obtain ⟨u, v, hsol, hnn, _, _⟩ := existsUnique_lvBoundarySol dirWitnessGraph .dirichlet
    (Or.inr rfl) p hnn0 hnn0 fun x hx ↦ by
      simp [boundaryOp_dirichlet, hφ_out x hx]
  obtain ⟨sBar, rUnder, sUnder, rBar, hss1, hss2, hord, hout, _, huniq⟩ :=
    (theorem_1_3_dirichlet_dynamics dirWitnessGraph p heig hφ_in heig hφ_in
      hsol hnn0 hnn0 hφ_out hφ_out).2.2
      (by norm_num [dirWitnessGraph, p]) (by norm_num [dirWitnessGraph, p])
      (by norm_num [dirWitnessGraph, p]) (by norm_num [dirWitnessGraph, p])
      ⟨0, by norm_num [φ]⟩ ⟨0, by norm_num [φ]⟩
  have htj : ∀ x ∈ dirWitnessGraph.interior,
      p.a₁ - 1 * dirWitnessGraph.diff 0 < 2 * p.b₁ * sUnder x ∧
      p.a₂ - 1 * dirWitnessGraph.diff 1 < 2 * p.c₂ * rUnder x := by
    intro x hx
    have hx0 : x = 0 := by fin_cases x <;> simp_all [dirWitnessGraph]
    subst hx0
    have h0in : (0 : Fin 2) ∈ dirWitnessGraph.interior := by decide
    have h1out : (1 : Fin 2) ∉ dirWitnessGraph.interior := by decide
    obtain ⟨hs_pos, _, hr_pos, _⟩ := hord 0 h0in
    obtain ⟨hsU1, hsB1, hrU1, hrB1⟩ := hout 1 h1out
    have hss2_u := (hss2.1 0 h0in).1
    have hss2_v := (hss2.1 0 h0in).2
    have hss1_u := (hss1.1 0 h0in).1
    have hss1_v := (hss1.1 0 h0in).2
    simp only [interiorLaplacian_apply, Fin.sum_univ_two, dirWitnessGraph, dirWitnessWeight,
      sub_self, zero_mul, zero_add, hsU1, zero_sub, hrB1, hsB1, hrU1] at hss2_u hss2_v hss1_u hss1_v
    norm_num [p] at hss2_u hss2_v hss1_u hss1_v
    have hrB_pos : 0 < rBar 0 := lt_of_lt_of_le hr_pos (hord 0 h0in).2.2.2
    have hsB_pos : 0 < sBar 0 := lt_of_lt_of_le hs_pos (hord 0 h0in).2.1
    have h_sU : sUnder 0 + 1 / 2 * rBar 0 = 2 := by nlinarith
    have h_rB : rBar 0 + 1 / 2 * sUnder 0 = 2 := by nlinarith
    have h_sB : sBar 0 + 1 / 2 * rUnder 0 = 2 := by nlinarith
    have h_rU : rUnder 0 + 1 / 2 * sBar 0 = 2 := by nlinarith
    have hrB_lt : rBar 0 < 2 := by linarith
    have hsB_lt : sBar 0 < 2 := by linarith
    norm_num [dirWitnessGraph, p]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hs_eq, hr_eq, hlim⟩ := huniq rfl rfl htj
  exact ⟨u, v, hsol, hnn, sBar, rUnder, sUnder, rBar, hss1, hss2, hs_eq, hr_eq, hlim⟩

end DirichletWitness

end Papers.arxiv_2209_13327
