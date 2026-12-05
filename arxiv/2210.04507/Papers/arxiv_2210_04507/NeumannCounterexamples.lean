module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, Chengxia Lei, "Prey-Predator
   models on graphs", arXiv:2210.04507, https://arxiv.org/abs/2210.04507. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04507.ParabolicSystems
public import Papers.arxiv_2210_04507.LyapunovAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic

/-!
# Counterexamples Documenting Subtle Boundary Hypotheses for the Subgraph Neumann System

This module formalizes under standard Lean axioms three counterexamples on the three-vertex
path graph `SimpleGraph.pathGraph 3` with interior `Ω = {0, 1}` and vertex boundary `∂Ω = {2}`,
justifying the sharp hypotheses added in the Lean formalization relative to `arXiv:2210.04507`:

1. `erratum_neumann_compat_counterexample`: nonnegative initial data violating the homogeneous
   Neumann boundary compatibility condition `(∂u₀ / ∂_Ω n) = 0` on `∂Ω` admit no solution
   continuous up to `t = 0` on all of `barΩ = Ω ∪ ∂Ω` (`IsNeumannSolution`).
2. `erratum_neumann_boundary_support_counterexample`: nonnegative initial prey data supported
   purely on the boundary `∂Ω` (`u₀ ≢ 0` on `barΩ`, `u₀|_Ω ≡ 0`) yield `u₃(x, t) = 0` for all
   `t > 0` and `x ∈ barΩ`, refuting both strict positivity (`\ref{thm20221014-1}`) and
   convergence to `eqPrey` (`\ref{22}`) unless `u₀` and `v₀` are not identically zero on `Ω`.
3. `erratum_neumann_pde_on_boundary_counterexample`: even for strictly positive Neumann-compatible
   initial data, the unique globally continuous solution `(u₃, u₄)` cannot satisfy the interior
   prey reaction-diffusion PDE on `∂Ω` for all `t > 0`, explaining why the energy dissipation
   argument of Section 3 (`\ref{22}`) must integrate over `Ω` rather than all of `barΩ`.

## Source correspondence

- Yuanyang Hu and Chengxia Lei, *Prey-Predator models on graphs*, `arXiv:2210.04507`:
  - System `\eqref{n}` and Theorem `\ref{thm20221014-1}` (lines 107–113, 144–151).
  - Theorem `\ref{22}` and Section 3 proof (lines 180–184, 347–362).
-/

@[expose] public section

namespace Papers.arxiv_2210_04507

private abbrev path3 : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
private abbrev path3Omega : Set (Fin 3) := {0, 1}

private lemma mem_path3Omega_zero : (0 : Fin 3) ∈ path3Omega := by simp [path3Omega]
private lemma mem_path3Omega_one : (1 : Fin 3) ∈ path3Omega := by simp [path3Omega]
private lemma notMem_path3Omega_two : (2 : Fin 3) ∉ path3Omega := by simp [path3Omega]

private lemma mem_path3Boundary_two : (2 : Fin 3) ∈ vertexBoundary path3 path3Omega :=
  ⟨notMem_path3Omega_two,
    ⟨1, mem_path3Omega_one, SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩⟩

private abbrev path3V0 : closureVertices path3 path3Omega := ⟨0, Or.inl mem_path3Omega_zero⟩
private abbrev path3V1 : closureVertices path3 path3Omega := ⟨1, Or.inl mem_path3Omega_one⟩
private abbrev path3V2 : closureVertices path3 path3Omega := ⟨2, Or.inr mem_path3Boundary_two⟩

private lemma normalDeriv_path3V2 (u : closureVertices path3 path3Omega → ℝ) :
    normalDeriv path3 path3Omega (fun _ _ ↦ 1) (fun _ ↦ 1) u path3V2 =
      u path3V2 - u path3V1 := by
  classical
  have : Fintype path3Omega := Fintype.ofFinite path3Omega
  rw [normalDeriv_eq_sum_interior]
  have hfilt : Finset.univ.filter (fun y : path3Omega ↦ path3.Adj path3V2.1 y.1) =
      {⟨1, mem_path3Omega_one⟩} := by
    ext ⟨y, hy⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Subtype.mk.injEq]
    fin_cases y <;> simp [path3, SimpleGraph.pathGraph_adj]
  rw [hfilt, Finset.sum_singleton]
  have h1 : (⟨1, Or.inl mem_path3Omega_one⟩ : closureVertices path3 path3Omega) = path3V1 := rfl
  rw [h1]
  ring

private lemma subgraphLaplacian_path3V1 (u : closureVertices path3 path3Omega → ℝ) :
    subgraphLaplacian path3 path3Omega (fun _ _ ↦ 1) (fun _ ↦ 1) u path3V1 =
      (u path3V0 - u path3V1) + (u path3V2 - u path3V1) := by
  classical
  have : Fintype (closureVertices path3 path3Omega) := Fintype.ofFinite _
  rw [subgraphLaplacian_eq_sum]
  have hfilt : (closureGraph path3 path3Omega).neighborFinset path3V1 = {path3V0, path3V2} := by
    ext ⟨y, hy⟩
    simp only [SimpleGraph.mem_neighborFinset, closureGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    fin_cases y <;> simp [path3, path3Omega, SimpleGraph.pathGraph_adj]
  have hne : path3V0 ≠ path3V2 := by simp [Subtype.ext_iff]
  rw [hfilt, Finset.sum_pair hne]
  ring

private lemma closureGraph_path3_connected :
    (closureGraph path3 path3Omega).Connected := by
  have h01 : (closureGraph path3 path3Omega).Adj path3V0 path3V1 :=
    ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), Or.inl mem_path3Omega_zero⟩
  have h12 : (closureGraph path3 path3Omega).Adj path3V1 path3V2 :=
    ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), Or.inl mem_path3Omega_one⟩
  have : Nonempty (closureVertices path3 path3Omega) := ⟨path3V0⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- Counterexample showing that if initial data `(u₀, v₀) ≥ (0, 0)` violate the homogeneous
Neumann boundary condition `(∂u₀ / ∂_Ω n) = 0` on `∂Ω`, no globally continuous solution
(`IsNeumannSolution`) exists on `barΩ × [0, ∞)` (`\eqref{n}` and `\ref{thm20221014-1}`). -/
theorem erratum_neumann_compat_counterexample :
    let G := SimpleGraph.pathGraph 3
    let Ω : Set (Fin 3) := {0, 1}
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let u₀ : closureVertices G Ω → ℝ :=
      fun x ↦ if x.1 = 0 then 2 else if x.1 = 1 then 1 else 0
    let v₀ : closureVertices G Ω → ℝ := fun _ ↦ 1
    let v0 : closureVertices G Ω := ⟨0, Or.inl (by simp [Ω])⟩
    (closureGraph G Ω).Connected ∧
      (∀ x : closureVertices G Ω, 0 ≤ u₀ x ∧ 0 ≤ v₀ x) ∧
      (u₀ v0 ≠ 0 ∧ v₀ v0 ≠ 0) ∧
      ¬ ∃ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
        IsNeumannSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₃ u₄ := by
  intro G Ω w μ u₀ v₀ v0
  refine ⟨closureGraph_path3_connected, fun x ↦ ?_, ⟨by simp [u₀, v0], by simp [v₀]⟩, ?_⟩
  · dsimp only [u₀, v₀]
    split_ifs <;> norm_num
  · rintro ⟨u₃, u₄, hsol⟩
    have hnd := (normalDeriv_init_eq_zero_of_isNeumannSolution hsol path3V2
      mem_path3Boundary_two).1
    rw [normalDeriv_path3V2] at hnd
    simp [u₀] at hnd

/-- Counterexample showing that nonnegative initial data `(u₀, v₀) ≢ (0, 0)` on `barΩ` with `u₀`
supported solely on `∂Ω` (`u₀|_Ω ≡ 0`, `u₀(2) = 1`) yield `u₃(x, t) = 0` for all `t > 0` and
`x ∈ barΩ` in the unique interior-continuous Neumann solution, so neither strict positivity
(`\ref{thm20221014-1}`) nor convergence to `eqPrey = 1/2` (`\ref{22}`) holds without nonvanishing
on `Ω`. -/
theorem erratum_neumann_boundary_support_counterexample :
    let G := SimpleGraph.pathGraph 3
    let Ω : Set (Fin 3) := {0, 1}
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let u₀ : closureVertices G Ω → ℝ := fun x ↦ if x.1 = 2 then 1 else 0
    let v₀ : closureVertices G Ω → ℝ := fun _ ↦ 1
    let v0 : closureVertices G Ω := ⟨0, Or.inl (by simp [Ω])⟩
    let v2 : closureVertices G Ω :=
      ⟨2, Or.inr ⟨by simp [Ω], ⟨1, by simp [Ω], SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩⟩⟩
    (closureGraph G Ω).Connected ∧
      (∀ x : closureVertices G Ω, 0 ≤ u₀ x ∧ 0 ≤ v₀ x) ∧
      (u₀ v2 ≠ 0 ∧ v₀ v0 ≠ 0) ∧
      0 < eqPrey 2 1 1 1 1 1 ∧
      (∃ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
        IsNeumannInteriorSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₃ u₄) ∧
      (∀ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
        IsNeumannInteriorSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₃ u₄ →
        (∀ t > 0, ∀ x : closureVertices G Ω, u₃ t x = 0 ∧ u₄ t x = 1) ∧
        ∀ x : closureVertices G Ω,
          ¬ Filter.Tendsto (fun t ↦ u₃ t x) Filter.atTop (nhds (eqPrey 2 1 1 1 1 1))) := by
  intro G Ω w μ u₀ v₀ v0 v2
  have hu₀_int : ∀ x : closureVertices G Ω, x.1 ∈ Ω → u₀ x = 0 := by
    rintro ⟨x, hx⟩ hxΩ
    fin_cases x <;> simp_all [Ω, u₀]
  have hu₀_nn : ∀ x : closureVertices G Ω, 0 ≤ u₀ x := fun x ↦ by
    dsimp only [u₀]; split_ifs <;> norm_num
  have hv₀_nn : ∀ x : closureVertices G Ω, 0 ≤ v₀ x := fun _ ↦ zero_le_one
  have heq_pos : 0 < eqPrey 2 1 1 1 1 1 := by
    rw [eqPrey_def]; norm_num
  let u₃ : ℝ → closureVertices G Ω → ℝ := fun t x ↦ if t = 0 then u₀ x else 0
  let u₄ : ℝ → closureVertices G Ω → ℝ := fun _ _ ↦ 1
  have hsol : IsNeumannInteriorSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₃ u₄ :=
    { continuousOn_prey := fun x hx ↦ by
        have heq : (fun t ↦ u₃ t x) = fun _ ↦ 0 := by
          ext t; dsimp only [u₃]; split_ifs <;> simp [hu₀_int x hx]
        rw [heq]; exact continuousOn_const
      continuousOn_pred := fun _ _ ↦ continuousOn_const
      hasDerivAt_prey := fun t ht x hx ↦ by
        have heq : (fun s ↦ u₃ s x) = fun _ ↦ 0 := by
          ext s; dsimp only [u₃]; split_ifs <;> simp [hu₀_int x hx]
        have hu₃_t : u₃ t = fun _ ↦ 0 := by
          ext y; dsimp only [u₃]; split_ifs with h0
          · exact absurd h0 ht.ne'
          · rfl
        rw [heq, hu₃_t, subgraphLaplacian_const]
        norm_num
        exact hasDerivAt_const t (0 : ℝ)
      hasDerivAt_pred := fun t ht x _ ↦ by
        have hu₃_t : u₃ t = fun _ ↦ 0 := by
          ext y; dsimp only [u₃]; split_ifs with h0
          · exact absurd h0 ht.ne'
          · rfl
        rw [hu₃_t]
        have hconst : u₄ t = fun _ ↦ 1 := rfl
        rw [hconst, subgraphLaplacian_const]
        norm_num
        exact hasDerivAt_const t (1 : ℝ)
      init_prey := fun x ↦ by dsimp only [u₃]; simp
      init_pred := fun _ ↦ rfl
      neumann_prey := fun t ht z _ ↦ by
        have hu₃_t : u₃ t = fun _ ↦ 0 := by
          ext y; dsimp only [u₃]; split_ifs with h0
          · exact absurd h0 ht.ne'
          · rfl
        rw [hu₃_t, normalDeriv_const]
      neumann_pred := fun t _ z _ ↦ normalDeriv_const G Ω w μ 1 z }
  refine ⟨closureGraph_path3_connected, fun x ↦ ⟨hu₀_nn x, hv₀_nn x⟩,
    ⟨by simp [u₀, v2], by simp [v₀]⟩, heq_pos, ⟨u₃, u₄, hsol⟩, fun u₃' u₄' hsol' ↦ ?_⟩
  have huniq := neumannParabolic_unique_interior (G := G) (Ω := Ω)
    (w := w) (μ := μ) (fun _ _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    hu₀_nn hv₀_nn hsol' hsol
  have hval : ∀ t > 0, ∀ x : closureVertices G Ω, u₃' t x = 0 ∧ u₄' t x = 1 := by
    intro t ht x
    obtain ⟨h1, h2⟩ := huniq t ht.le x
    have hu₃_tx : u₃ t x = 0 := by
      dsimp only [u₃]; split_ifs with h0
      · exact absurd h0 ht.ne'
      · rfl
    exact ⟨h1.trans hu₃_tx, h2⟩
  refine ⟨hval, fun x htend ↦ ?_⟩
  have htend0 : Filter.Tendsto (fun t ↦ u₃' t x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
      (hval t ht x).1.symm)
  have heq0 : eqPrey 2 1 1 1 1 1 = 0 := tendsto_nhds_unique htend htend0
  linarith

/-- Counterexample showing that even for strictly positive, Neumann-compatible initial data, the
unique globally continuous solution `(u₃, u₄)` of `\eqref{n}` cannot satisfy the interior prey
reaction-diffusion equation at a boundary vertex `z ∈ ∂Ω` for all `t > 0`, justifying integrating
the Lyapunov energy and deviation over `Ω` rather than `barΩ` in Section 3 (`\ref{22}`). -/
theorem erratum_neumann_pde_on_boundary_counterexample :
    let G := SimpleGraph.pathGraph 3
    let Ω : Set (Fin 3) := {0, 1}
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    let u₀ : closureVertices G Ω → ℝ := fun x ↦ if x.1 = 0 then 2 else 1
    let v₀ : closureVertices G Ω → ℝ := fun _ ↦ 1
    let v2 : closureVertices G Ω :=
      ⟨2, Or.inr ⟨by simp [Ω], ⟨1, by simp [Ω], SimpleGraph.pathGraph_adj.mpr (Or.inr rfl)⟩⟩⟩
    (closureGraph G Ω).Connected ∧
      (∀ x : closureVertices G Ω, 0 < u₀ x ∧ 0 < v₀ x) ∧
      (∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
        normalDeriv G Ω w μ u₀ z = 0 ∧ normalDeriv G Ω w μ v₀ z = 0) ∧
      (∃ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
        IsNeumannSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₃ u₄) ∧
      (∀ u₃ u₄ : ℝ → closureVertices G Ω → ℝ,
        IsNeumannSolution G Ω w μ 1 1 2 1 1 1 1 1 u₀ v₀ u₃ u₄ →
        ¬ ∀ t > 0, HasDerivAt (fun s ↦ u₃ s v2)
          (1 * subgraphLaplacian G Ω w μ (u₃ t) v2 +
            u₃ t v2 * (2 - 1 * u₃ t v2 - 1 * u₄ t v2)) t) := by
  intro G Ω w μ u₀ v₀ v2
  have hu₀_pos : ∀ x : closureVertices G Ω, 0 < u₀ x := fun x ↦ by
    dsimp only [u₀]; split_ifs <;> norm_num
  have hv₀_pos : ∀ x : closureVertices G Ω, 0 < v₀ x := fun _ ↦ zero_lt_one
  have hcompat : ∀ z : closureVertices G Ω, z.1 ∈ vertexBoundary G Ω →
      normalDeriv G Ω w μ u₀ z = 0 ∧ normalDeriv G Ω w μ v₀ z = 0 := by
    intro z hz
    have hz2 : z = path3V2 := by
      rcases hz with ⟨hz_not, _, _, _⟩
      rcases z with ⟨z, _⟩
      fin_cases z
      · exact absurd mem_path3Omega_zero hz_not
      · exact absurd mem_path3Omega_one hz_not
      · rfl
    rw [hz2, normalDeriv_path3V2, normalDeriv_path3V2]
    simp [u₀, v₀]
  obtain ⟨u₃, u₄, hsol, _, _⟩ := neumannParabolic_existsUnique_compatible
    (G := G) (Ω := Ω) (w := w) (μ := μ)
    (fun _ _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    zero_lt_one zero_lt_one two_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (fun x ↦ (hu₀_pos x).le) (fun x ↦ (hv₀_pos x).le)
    (fun z hz ↦ (hcompat z hz).1) (fun z hz ↦ (hcompat z hz).2)
  refine ⟨closureGraph_path3_connected, fun x ↦ ⟨hu₀_pos x, hv₀_pos x⟩, hcompat,
    ⟨u₃, u₄, hsol⟩, fun u₃' u₄' hsol' hpde ↦ ?_⟩
  have hv2_eq : v2 = path3V2 := rfl
  have hu₃_eq : ∀ t > 0, u₃' t path3V2 = u₃' t path3V1 := by
    intro t ht
    have hnd := hsol'.neumann_prey t ht path3V2 mem_path3Boundary_two
    rw [normalDeriv_path3V2] at hnd
    linarith
  have hu₄_eq : ∀ t > 0, u₄' t path3V2 = u₄' t path3V1 := by
    intro t ht
    have hnd := hsol'.neumann_pred t ht path3V2 mem_path3Boundary_two
    rw [normalDeriv_path3V2] at hnd
    linarith
  have hu₃_01 : ∀ t > 0, u₃' t path3V0 = u₃' t path3V1 := by
    intro t ht
    have hev : (fun s ↦ u₃' s path3V2) =ᶠ[nhds t] fun s ↦ u₃' s path3V1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hu₃_eq s hs
    have hd2 := hpde t ht
    rw [hv2_eq] at hd2
    have hd1 : HasDerivAt (fun s ↦ u₃' s path3V1)
        (1 * subgraphLaplacian path3 path3Omega w μ (u₃' t) path3V2 +
          u₃' t path3V2 * (2 - 1 * u₃' t path3V2 - 1 * u₄' t path3V2)) t :=
      hd2.congr_of_eventuallyEq hev.symm
    have hd1' := hsol'.hasDerivAt_prey t ht path3V1 mem_path3Omega_one
    have hderiv_eq := hd1.unique hd1'
    have hlap2 : subgraphLaplacian path3 path3Omega w μ (u₃' t) path3V2 = 0 := by
      rw [subgraphLaplacian_eq_neg_normalDeriv path3 path3Omega w μ (fun _ _ _ ↦ rfl) (u₃' t)
        path3V2 mem_path3Boundary_two, hsol'.neumann_prey t ht path3V2 mem_path3Boundary_two,
        neg_zero]
    have hlap1 := subgraphLaplacian_path3V1 (u₃' t)
    rw [hlap2, hlap1, hu₃_eq t ht, hu₄_eq t ht] at hderiv_eq
    linarith
  have hc0 : ContinuousWithinAt (fun t ↦ u₃' t path3V0) (Set.Ioi 0) 0 :=
    (hsol'.continuousOn_prey path3V0 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hc1 : ContinuousWithinAt (fun t ↦ u₃' t path3V1) (Set.Ioi 0) 0 :=
    (hsol'.continuousOn_prey path3V1 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hlim1 : Filter.Tendsto (fun t ↦ u₃' t path3V0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (u₃' 0 path3V1)) :=
    hc1.tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hu₃_01 t ht).symm)
  have h01 : u₃' 0 path3V0 = u₃' 0 path3V1 := tendsto_nhds_unique hc0.tendsto hlim1
  rw [hsol'.init_prey path3V0, hsol'.init_prey path3V1] at h01
  simp [u₀] at h01

end Papers.arxiv_2210_04507
