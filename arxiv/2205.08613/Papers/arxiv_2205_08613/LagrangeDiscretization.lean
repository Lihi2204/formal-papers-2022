module

/- Source paper attribution (adapted work):
   Adapted from: Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan,
   Yuanbo Nie, Ian McInerney, and Paola Falugi, "Fast and accurate method for computing
   non-smooth solutions to constrained control problems", arXiv:2205.08613 (v1),
   https://arxiv.org/abs/2205.08613 (DOI: 10.23919/ECC55457.2022.9838569).
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Constrained Dynamic Feasibility, Integrated Residuals, and Piecewise Lagrange Discretization

This module formalizes the continuous-time constrained dynamic feasibility problem, the normalized
integrated squared residual objective, the continuous/polynomial approximation barrier across
interior jump discontinuities, and the piecewise Lagrange polynomial discretization with nodal
continuity conditions following Nita et al. (`arXiv:2205.08613v1`).

## Main declarations

* `Papers.arxiv_2205_08613.IsFeasibleTrajectory`,
  `Papers.arxiv_2205_08613.IsPiecewiseFeasibleTrajectory`,
  `Papers.arxiv_2205_08613.exists_smooth_problem_nonunique_and_discontinuous_control`,
  `Papers.arxiv_2205_08613.exists_smooth_problem_nonsmooth_corner_state`: classical and piecewise
  dynamic feasibility on `[t₀, tf]`, together with non-unique smooth, discontinuous-control, and
  corner-state solutions for `C^∞` problem functions.
* `Papers.arxiv_2205_08613.integratedResidual`,
  `Papers.arxiv_2205_08613.exists_mem_submodule_integratedResidual_eq_zero_iff`: normalized
  integrated squared residual `ε_R` and a.e., continuous, and trial-subspace zero-residual
  characterizations.
* `Papers.arxiv_2205_08613.norm_jump_div_two_le_sup_of_continuousOn`,
  `Papers.arxiv_2205_08613.integral_norm_step_sub_sq_pos_of_continuousOn`,
  `Papers.arxiv_2205_08613.integral_norm_step_sub_nodalReconstruct_sq_pos`: uniform and `L²`
  approximation barriers across interior jump discontinuities.
* `Papers.arxiv_2205_08613.localLagrangePoly`, `Papers.arxiv_2205_08613.localLagrangeDeriv`,
  `Papers.arxiv_2205_08613.piecewiseLagrange`,
  `Papers.arxiv_2205_08613.piecewiseLagrange_eval_support`,
  `Papers.arxiv_2205_08613.IsContinuousAtNodes`,
  `Papers.arxiv_2205_08613.MatchesBoundaryValues`,
  `Papers.arxiv_2205_08613.HasBoundarySupports`, `Papers.arxiv_2205_08613.SharesBoundaryNodes`:
  piecewise Lagrange basis reconstructions, derivatives, nodal interpolation, global continuity,
  and shared boundary-node equivalence.

## Source correspondence

* `Problem/de.tex`, , , ,
  ,  (Eq. 1a–1e), line 21: `IsFeasibleTrajectory`,
  `IsPiecewiseFeasibleTrajectory`, `IsFeasibleTrajectory.continuousOn_state`,
  `IsFeasibleTrajectory.toPiecewise`,
  `exists_smooth_problem_nonunique_and_discontinuous_control`,
  `exists_smooth_problem_nonsmooth_corner_state`.
* `Problem/numsol.tex`,  (Eq. 2), lines 7, 11–13: `integratedResidual`,
  `integratedResidual_nonneg`, `integratedResidual_eq_zero_of_isFeasibleTrajectory`,
  `integratedResidual_eq_zero_of_isPiecewiseFeasibleTrajectory`,
  `integratedResidual_eq_zero_iff_ae`, `integratedResidual_eq_zero_iff_forall_of_continuousOn`,
  `exists_mem_submodule_integratedResidual_eq_zero_iff`.
* `QuasiFlexibleMesh/quasiFlexibleMesh.tex`, line 5: `norm_jump_div_two_le_sup_of_continuousOn`,
  `integral_norm_step_sub_sq_pos_of_continuousOn`,
  `integral_norm_step_sub_nodalReconstruct_sq_pos`.
* `Problem/numsol.tex`, , ,  (Eqs. 3–6),
  line 92: `localLagrangePoly`, `localLagrangePoly_eq_nodalReconstruct`,
  `localLagrangePoly_eq_sum_prod`, `localLagrangePoly_eval_support`,
  `localLagrangeDeriv`, `hasDerivAt_localLagrangePoly`, `piecewiseLagrange`, `IsContinuousAtNodes`,
  `MatchesBoundaryValues`, `HasBoundarySupports`, `SharesBoundaryNodes`,
  `piecewiseLagrange_eq_local_on_Ioo`, `piecewiseLagrange_eq_local_on_Icc`,
  `piecewiseLagrange_eval_support`, `continuousOn_piecewiseLagrange`,
  `hasDerivWithinAt_piecewiseLagrange_on_Ioo`, `derivWithin_piecewiseLagrange_eq_on_Ioo`,
  `isContinuousAtNodes_iff_sharesBoundaryNodes`,
  `matchesBoundaryValues_iff_of_hasBoundarySupports`, `hasBoundarySupports_equidistant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08613

open scoped Polynomial ContDiff

/-! ### Constrained dynamic feasibility problem -/

section FeasibilityDefs

variable {Nx Nu NF Ng NE NI : ℕ} (t₀ tf : ℝ)
  (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin NF))
  (G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ))
  (ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ))
  (ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ))

/-- Classical constrained dynamic feasibility on `[t₀, tf]`: `x` is differentiable on `[t₀, tf]`,
satisfies the differential-algebraic equality `F(x'(t), x(t), u(t), t) = 0` and path inequality
`G(x'(t), x(t), u(t), t) ≤ 0` at every `t ∈ [t₀, tf]`, and satisfies the boundary constraints
`ΨE(x(t₀), x(tf), t₀, tf) = 0` and `ΨI(x(t₀), x(tf), t₀, tf) ≤ 0`. -/
def IsFeasibleTrajectory (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (u : ℝ → Fin Nu → ℝ) : Prop :=
  DifferentiableOn ℝ x (Set.Icc t₀ tf) ∧
    (∀ t ∈ Set.Icc t₀ tf, F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0) ∧
    (∀ t ∈ Set.Icc t₀ tf, G (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t ≤ 0) ∧
    ΨE (x t₀) (x tf) t₀ tf = 0 ∧
    ΨI (x t₀) (x tf) t₀ tf ≤ 0

theorem isFeasibleTrajectory_def (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (u : ℝ → Fin Nu → ℝ) :
    IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u =
      (DifferentiableOn ℝ x (Set.Icc t₀ tf) ∧
        (∀ t ∈ Set.Icc t₀ tf, F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0) ∧
        (∀ t ∈ Set.Icc t₀ tf, G (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t ≤ 0) ∧
        ΨE (x t₀) (x tf) t₀ tf = 0 ∧ ΨI (x t₀) (x tf) t₀ tf ≤ 0) := rfl

@[simp, grind =]
theorem isFeasibleTrajectory_iff (x : ℝ → EuclideanSpace ℝ (Fin Nx)) (u : ℝ → Fin Nu → ℝ) :
    IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u ↔
      DifferentiableOn ℝ x (Set.Icc t₀ tf) ∧
        (∀ t ∈ Set.Icc t₀ tf, F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0) ∧
        (∀ t ∈ Set.Icc t₀ tf, G (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t ≤ 0) ∧
        ΨE (x t₀) (x tf) t₀ tf = 0 ∧ ΨI (x t₀) (x tf) t₀ tf ≤ 0 := Iff.rfl

/-- Piecewise-differentiable dynamic feasibility on `[t₀, tf]` outside a finite switching set `S`:
`x` is continuous on `[t₀, tf]`, differentiable with `F = 0` and `G ≤ 0` on `[t₀, tf] \ S`, and
satisfies the boundary conditions `ΨE = 0` and `ΨI ≤ 0`. -/
def IsPiecewiseFeasibleTrajectory (S : Finset ℝ) (x : ℝ → EuclideanSpace ℝ (Fin Nx))
    (u : ℝ → Fin Nu → ℝ) : Prop :=
  ContinuousOn x (Set.Icc t₀ tf) ∧
    (∀ t ∈ Set.Icc t₀ tf \ (S : Set ℝ), DifferentiableWithinAt ℝ x (Set.Icc t₀ tf) t ∧
      F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0 ∧
      G (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t ≤ 0) ∧
    ΨE (x t₀) (x tf) t₀ tf = 0 ∧ ΨI (x t₀) (x tf) t₀ tf ≤ 0

theorem isPiecewiseFeasibleTrajectory_def (S : Finset ℝ) (x : ℝ → EuclideanSpace ℝ (Fin Nx))
    (u : ℝ → Fin Nu → ℝ) :
    IsPiecewiseFeasibleTrajectory t₀ tf F G ΨE ΨI S x u =
      (ContinuousOn x (Set.Icc t₀ tf) ∧
        (∀ t ∈ Set.Icc t₀ tf \ (S : Set ℝ), DifferentiableWithinAt ℝ x (Set.Icc t₀ tf) t ∧
          F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0 ∧
          G (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t ≤ 0) ∧
        ΨE (x t₀) (x tf) t₀ tf = 0 ∧ ΨI (x t₀) (x tf) t₀ tf ≤ 0) := rfl

@[simp, grind =]
theorem isPiecewiseFeasibleTrajectory_iff (S : Finset ℝ) (x : ℝ → EuclideanSpace ℝ (Fin Nx))
    (u : ℝ → Fin Nu → ℝ) :
    IsPiecewiseFeasibleTrajectory t₀ tf F G ΨE ΨI S x u ↔
      ContinuousOn x (Set.Icc t₀ tf) ∧
        (∀ t ∈ Set.Icc t₀ tf \ (S : Set ℝ), DifferentiableWithinAt ℝ x (Set.Icc t₀ tf) t ∧
          F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0 ∧
          G (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t ≤ 0) ∧
        ΨE (x t₀) (x tf) t₀ tf = 0 ∧ ΨI (x t₀) (x tf) t₀ tf ≤ 0 := Iff.rfl

end FeasibilityDefs

section FeasibilityLemmas

variable {Nx Nu NF Ng NE NI : ℕ} {t₀ tf : ℝ}
  {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin NF)}
  {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
  {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
  {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}
  {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {u : ℝ → Fin Nu → ℝ}

/-- Every classical feasible trajectory has a continuous state trajectory on `[t₀, tf]`. -/
theorem IsFeasibleTrajectory.continuousOn_state
    (h : IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u) :
    ContinuousOn x (Set.Icc t₀ tf) :=
  h.1.continuousOn

/-- Every classical feasible trajectory is piecewise feasible with empty switching set `∅`. -/
theorem IsFeasibleTrajectory.toPiecewise
    (h : IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u) :
    IsPiecewiseFeasibleTrajectory t₀ tf F G ΨE ΨI ∅ x u :=
  ⟨h.continuousOn_state, fun t ht ↦ ⟨h.1 t ht.1, h.2.1 t ht.1, h.2.2.1 t ht.1⟩,
    h.2.2.2.1, h.2.2.2.2⟩

end FeasibilityLemmas

/-! ### Non-uniqueness and non-smoothness for smooth constrained problems -/

private noncomputable def e1Unit : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private noncomputable def e1Coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).toContinuousLinearMap

private theorem e1Coord_smul_unit (c : ℝ) : e1Coord (c • e1Unit) = c := by simp [e1Coord, e1Unit]

private theorem contDiff_ctrl0 : ContDiff ℝ ⊤ (fun p :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) × ℝ ↦ p.2.2.1 0) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))

private def tent : ℝ → ℝ := fun t ↦ min t (1 - t)

private theorem not_differentiableAt_tent : ¬ DifferentiableAt ℝ tent (1 / 2) := by
  intro hd
  have hhd := hd.hasDerivAt
  have hleft : HasDerivWithinAt tent 1 (Set.Iic (1 / 2)) (1 / 2) :=
    (hasDerivAt_id (1 / 2)).hasDerivWithinAt.congr
      (fun t ht ↦ min_eq_left (by linarith [Set.mem_Iic.mp ht])) (min_eq_left (by norm_num))
  have hright_base : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Ici (1 / 2)) (1 / 2) := by
    simpa using ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub
      (hasDerivAt_id (1 / 2))).hasDerivWithinAt
  have hright : HasDerivWithinAt tent (-1) (Set.Ici (1 / 2)) (1 / 2) :=
    hright_base.congr (fun t ht ↦ min_eq_right (by linarith [Set.mem_Ici.mp ht]))
      (min_eq_right (by norm_num))
  have hu_L := uniqueDiffOn_Iic (1 / 2 : ℝ) (1 / 2) le_rfl
  have hu_R := uniqueDiffOn_Ici (1 / 2 : ℝ) (1 / 2) le_rfl
  linarith [(hhd.hasDerivWithinAt.derivWithin hu_L).symm.trans (hleft.derivWithin hu_L),
    (hhd.hasDerivWithinAt.derivWithin hu_R).symm.trans (hright.derivWithin hu_R)]

private theorem isPiecewiseFeasible_signed_tent (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    IsPiecewiseFeasibleTrajectory 0 1
      (fun xdot _ (u : Fin 1 → ℝ) _ ↦ (e1Coord xdot - u 0) • e1Unit)
      (fun _ _ u _ (_ : Fin 1) ↦ (u 0) ^ 2 - 1)
      (fun x₀ xf _ _ (i : Fin 2) ↦ if i = 0 then e1Coord x₀ else e1Coord xf)
      (fun _ _ _ _ (_ : Fin 1) ↦ 0)
      {1 / 2} (fun t ↦ (sgn * tent t) • e1Unit)
      (fun t _ ↦ if t < (1 / 2 : ℝ) then sgn else -sgn) := by
  have htent_cont : Continuous tent := continuous_id.min (continuous_const.sub continuous_id)
  have hu_unique : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine ⟨((continuous_const.mul htent_cont).smul continuous_const).continuousOn,
    fun t ht ↦ ?_, ?_, fun _ ↦ le_rfl⟩
  · have ht_ne : t ≠ 1 / 2 := by simpa using ht.2
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have h_ev : (fun s ↦ (sgn * tent s) • e1Unit) =ᶠ[nhds t] fun s ↦ s • (sgn • e1Unit) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
          simp [tent, min_eq_left (by linarith [Set.mem_Iio.mp hs] : s ≤ 1 - s),
            mul_comm sgn s, mul_smul]
      have hlin : HasDerivAt (fun s : ℝ ↦ s • (sgn • e1Unit)) (sgn • e1Unit) t := by
        simpa using (hasDerivAt_id t).smul_const (sgn • e1Unit)
      have hdwa := (hlin.congr_of_eventuallyEq h_ev).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      have hdw := hdwa.derivWithin (hu_unique t ht.1)
      refine ⟨hdwa.differentiableWithinAt, ?_, fun _ ↦ ?_⟩
      · dsimp only; rw [hdw, e1Coord_smul_unit]; simp only [hlt, ↓reduceIte, sub_self, zero_smul]
      · dsimp only; simp only [hlt, ↓reduceIte, hsgn, sub_self, Pi.zero_apply, le_rfl]
    · have h_ev : (fun s ↦ (sgn * tent s) • e1Unit) =ᶠ[nhds t] fun s ↦ (1 - s) • (sgn • e1Unit) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          simp [tent, min_eq_right (by linarith [Set.mem_Ioi.mp hs] : 1 - s ≤ s),
            mul_comm sgn (1 - s), mul_smul]
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) • (sgn • e1Unit)) ((-sgn) • e1Unit) t := by
        simpa [neg_smul] using hsub.smul_const (sgn • e1Unit)
      have hdwa := (hlin.congr_of_eventuallyEq h_ev).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      have hdw := hdwa.derivWithin (hu_unique t ht.1)
      have hnot_lt : ¬ t < (1 / 2 : ℝ) := not_lt.mpr hgt.le
      refine ⟨hdwa.differentiableWithinAt, ?_, fun _ ↦ ?_⟩
      · dsimp only; rw [hdw, e1Coord_smul_unit]
        simp only [hnot_lt, ↓reduceIte, sub_self, zero_smul]
      · dsimp only; simp only [hnot_lt, ↓reduceIte, neg_sq, hsgn, sub_self, Pi.zero_apply, le_rfl]
  · ext i; fin_cases i <;> simp [tent]

/-- Smooth functions `F, G, ΨE, ΨI` (`C^∞`) on `[0, 1]` with `Nx = Nu = NF = Ng = NE = NI = 1` can
admit distinct smooth feasible trajectories `(x, u₁) ≠ (x, u₂)` and a discontinuous-control
feasible trajectory `(x, u_disc)` on `[0, 1]`. -/
theorem exists_smooth_problem_nonunique_and_discontinuous_control :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → ℝ →
          EuclideanSpace ℝ (Fin 1))
      (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (ΨE ΨI : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → (Fin 1 → ℝ))
      (x : ℝ → EuclideanSpace ℝ (Fin 1)) (u₁ u₂ u_disc : ℝ → Fin 1 → ℝ),
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) × ℝ ↦
        F p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) × ℝ ↦
        G p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ × ℝ ↦
        ΨE p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ × ℝ ↦
        ΨI p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ x ∧ ContDiff ℝ ⊤ u₁ ∧ ContDiff ℝ ⊤ u₂ ∧ (x, u₁) ≠ (x, u₂) ∧
      ¬ ContinuousOn u_disc (Set.Icc 0 1) ∧ IsFeasibleTrajectory 0 1 F G ΨE ΨI x u₁ ∧
      IsFeasibleTrajectory 0 1 F G ΨE ΨI x u₂ ∧ IsFeasibleTrajectory 0 1 F G ΨE ΨI x u_disc := by
  let F := fun (xdot _ : EuclideanSpace ℝ (Fin 1)) (u : Fin 1 → ℝ) (_ : ℝ) ↦
    (e1Coord xdot + ((u 0) ^ 2 - 1)) • e1Unit
  let G := fun (_ _ : EuclideanSpace ℝ (Fin 1)) (u : Fin 1 → ℝ) (_ : ℝ) (_ : Fin 1) ↦ (u 0) ^ 2 - 1
  let ΨE := fun (x₀ _ : EuclideanSpace ℝ (Fin 1)) (_ _ : ℝ) (_ : Fin 1) ↦ e1Coord x₀
  let ΨI := fun (_ xf : EuclideanSpace ℝ (Fin 1)) (_ _ : ℝ) (_ : Fin 1) ↦ e1Coord xf
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let u₁ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let u₂ : ℝ → Fin 1 → ℝ := fun _ _ ↦ -1
  let u_disc : ℝ → Fin 1 → ℝ := fun t _ ↦ if t < (1 / 2 : ℝ) then -1 else 1
  have hfeasible : ∀ u : ℝ → Fin 1 → ℝ, (∀ t, (u t 0) ^ 2 - 1 = 0) →
      IsFeasibleTrajectory 0 1 F G ΨE ΨI x u := fun u hu ↦
    ⟨differentiableOn_const 0, fun t ht ↦ by
        have hderiv : derivWithin x (Set.Icc 0 1) t = 0 :=
          (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : EuclideanSpace ℝ (Fin 1))).derivWithin
            (uniqueDiffOn_Icc zero_lt_one t ht)
        simp [F, hderiv, hu t],
      fun t _ _ ↦ by simp [G, hu t], by ext i; simp [ΨE, x], fun _ ↦ by simp [ΨI, x]⟩
  have hnot_cont : ¬ ContinuousOn u_disc (Set.Icc 0 1) := by
    intro hc
    have hc0 : ContinuousOn (fun t ↦ u_disc t 0) (Set.Icc 0 1) :=
      (continuous_apply 0).comp_continuousOn hc
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hc0 (1 / 2) (by norm_num)) 1 zero_lt_one
    set s : ℝ := max 0 (1 / 2 - δ / 2)
    have hs_lt : s < 1 / 2 := max_lt (by norm_num) (by linarith)
    have hge : 1 / 2 - δ / 2 ≤ s := le_max_right _ _
    have hs_dist : dist s (1 / 2) < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    have hclose := hδ ⟨le_max_left _ _, by linarith⟩ hs_dist
    have hs_val : u_disc s 0 = -1 := by simp only [u_disc, hs_lt, ↓reduceIte]
    have hhalf_val : u_disc (1 / 2) 0 = 1 := by simp [u_disc]
    rw [Real.dist_eq, hs_val, hhalf_val] at hclose
    norm_num at hclose
  refine ⟨F, G, ΨE, ΨI, x, u₁, u₂, u_disc,
    ((e1Coord.contDiff.comp contDiff_fst).add ((contDiff_ctrl0.pow 2).sub contDiff_const)).smul
      contDiff_const,
    contDiff_pi.mpr fun _ ↦ (contDiff_ctrl0.pow 2).sub contDiff_const,
    contDiff_pi.mpr fun _ ↦ e1Coord.contDiff.comp contDiff_fst,
    contDiff_pi.mpr fun _ ↦ e1Coord.contDiff.comp (contDiff_fst.comp contDiff_snd),
    contDiff_const, contDiff_const, contDiff_const, ?_, hnot_cont,
    hfeasible u₁ (fun _ ↦ by norm_num [u₁]),
    hfeasible u₂ (fun _ ↦ by norm_num [u₂]),
    hfeasible u_disc (fun t ↦ by dsimp [u_disc]; split_ifs <;> norm_num)⟩
  intro hEq
  have hu_eq : u₁ 0 0 = u₂ 0 0 := congrArg (fun p ↦ p.2 0 0) hEq
  norm_num [u₁, u₂] at hu_eq

/-- Smooth ODE problem functions `x' - u = 0`, `u^2 - 1 ≤ 0`, `x(0) = 0, x(1) = 0` (`C^∞`) on
`[0, 1]` admit two distinct continuous piecewise-feasible corner trajectories `± min(t, 1 - t)`
that fail to be differentiable at the interior switching point `t = 1 / 2`. -/
theorem exists_smooth_problem_nonsmooth_corner_state :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → ℝ →
          EuclideanSpace ℝ (Fin 1))
      (G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (ΨE : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → (Fin 2 → ℝ))
      (ΨI : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → (Fin 1 → ℝ))
      (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 1)) (u₁ u₂ : ℝ → Fin 1 → ℝ),
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) × ℝ ↦
        F p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) × ℝ ↦
        G p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ × ℝ ↦
        ΨE p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ × ℝ ↦
        ΨI p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      x₁ ≠ x₂ ∧ ¬ DifferentiableAt ℝ x₁ (1 / 2) ∧ ¬ DifferentiableAt ℝ x₂ (1 / 2) ∧
      IsPiecewiseFeasibleTrajectory 0 1 F G ΨE ΨI {1 / 2} x₁ u₁ ∧
      IsPiecewiseFeasibleTrajectory 0 1 F G ΨE ΨI {1 / 2} x₂ u₂ := by
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ tent t • e1Unit
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-tent t) • e1Unit
  refine ⟨fun xdot _ u _ ↦ (e1Coord xdot - u 0) • e1Unit,
    fun _ _ u _ _ ↦ (u 0) ^ 2 - 1,
    fun x₀ xf _ _ i ↦ if i = 0 then e1Coord x₀ else e1Coord xf,
    fun _ _ _ _ _ ↦ 0,
    x₁, x₂,
    fun t _ ↦ if t < (1 / 2 : ℝ) then 1 else -1,
    fun t _ ↦ if t < (1 / 2 : ℝ) then -1 else 1,
    ((e1Coord.contDiff.comp contDiff_fst).sub contDiff_ctrl0).smul contDiff_const,
    contDiff_pi.mpr fun _ ↦ (contDiff_ctrl0.pow 2).sub contDiff_const,
    contDiff_pi.mpr fun i ↦ by
      dsimp only; split_ifs
      · exact e1Coord.contDiff.comp contDiff_fst
      · exact e1Coord.contDiff.comp (contDiff_fst.comp contDiff_snd),
    contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have hval := congrArg (fun v ↦ v 0) (congrFun hEq (1 / 2))
    norm_num [x₁, x₂, tent, e1Unit] at hval
  · intro hd
    have hcomp : e1Coord ∘ x₁ = tent := funext fun t ↦ e1Coord_smul_unit (tent t)
    exact not_differentiableAt_tent (hcomp ▸ e1Coord.differentiableAt.comp (1 / 2) hd)
  · intro hd
    have hcomp : e1Coord ∘ x₂ = fun t ↦ -tent t := funext fun t ↦ e1Coord_smul_unit (-tent t)
    have hneg : DifferentiableAt ℝ (fun t ↦ -tent t) (1 / 2) :=
      hcomp ▸ e1Coord.differentiableAt.comp (1 / 2) hd
    exact not_differentiableAt_tent (by simpa using hneg.neg)
  · simpa [x₁] using isPiecewiseFeasible_signed_tent 1 (by norm_num)
  · simpa [x₂] using isPiecewiseFeasible_signed_tent (-1) (by norm_num)

/-! ### Integrated squared residual objective -/

section IntegratedResidualDefs

variable {Nx Nu NF : ℕ} (t₀ tf : ℝ)
  (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin NF))

/-- Normalized integrated squared residual
`ε_R := ((tf - t₀) * NF)⁻¹ * ∫ t in t₀..tf, ‖F(xtilde'(t), xtilde(t), utilde(t), t)‖²`
over `[t₀, tf]`. -/
noncomputable def integratedResidual
    (xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)) (utilde : ℝ → Fin Nu → ℝ) : ℝ :=
  ((tf - t₀) * (NF : ℝ))⁻¹ *
    ∫ t in t₀..tf, ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2

theorem integratedResidual_def :
    integratedResidual t₀ tf F = fun xtilde utilde ↦ ((tf - t₀) * (NF : ℝ))⁻¹ *
      ∫ t in t₀..tf, ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2 := rfl

@[simp, grind =]
theorem integratedResidual_apply
    (xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)) (utilde : ℝ → Fin Nu → ℝ) :
    integratedResidual t₀ tf F xtilde utilde = ((tf - t₀) * (NF : ℝ))⁻¹ *
      ∫ t in t₀..tf, ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2 := rfl

end IntegratedResidualDefs

/-- For `t₀ ≤ tf`, the integrated squared residual is nonnegative. -/
theorem integratedResidual_nonneg {Nx Nu NF : ℕ} {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
      EuclideanSpace ℝ (Fin NF))
    (xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)) (utilde : ℝ → Fin Nu → ℝ) :
    0 ≤ integratedResidual t₀ tf F xtilde utilde :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg NF)))
    (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)

section IntegratedResidualFeasible

variable {Nx Nu NF Ng NE NI : ℕ} {t₀ tf : ℝ} (ht : t₀ ≤ tf)
  {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin NF)}
  {G : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ → (Fin Ng → ℝ)}
  {ΨE : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NE → ℝ)}
  {ΨI : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → ℝ → ℝ → (Fin NI → ℝ)}

include ht in
/-- Every piecewise-feasible trajectory on `[t₀, tf]` (`t₀ ≤ tf`) has zero integrated residual. -/
theorem integratedResidual_eq_zero_of_isPiecewiseFeasibleTrajectory {S : Finset ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {u : ℝ → Fin Nu → ℝ}
    (h : IsPiecewiseFeasibleTrajectory t₀ tf F G ΨE ΨI S x u) :
    integratedResidual t₀ tf F x u = 0 := by
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc t₀ tf →
      ‖F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t‖ ^ 2 = 0 := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (S.finite_toSet.measure_zero _)] with t
      ht_notS ht_uIoc
    rw [Set.uIoc_of_le ht] at ht_uIoc
    rw [(h.2.1 t ⟨Set.Ioc_subset_Icc_self ht_uIoc, ht_notS⟩).2.1, norm_zero, sq, zero_mul]
  rw [integratedResidual_apply, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_zero, mul_zero]

include ht in
/-- Every classical feasible trajectory on `[t₀, tf]` (`t₀ ≤ tf`) has zero integrated residual. -/
theorem integratedResidual_eq_zero_of_isFeasibleTrajectory
    {x : ℝ → EuclideanSpace ℝ (Fin Nx)} {u : ℝ → Fin Nu → ℝ}
    (h : IsFeasibleTrajectory t₀ tf F G ΨE ΨI x u) : integratedResidual t₀ tf F x u = 0 :=
  integratedResidual_eq_zero_of_isPiecewiseFeasibleTrajectory ht h.toPiecewise

end IntegratedResidualFeasible

section IntegratedResidualZero

variable {Nx Nu NF : ℕ} {t₀ tf : ℝ} (ht : t₀ < tf) (hNF : 0 < NF)
  {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin NF)}

include ht hNF in
/-- For `t₀ < tf`, `0 < NF`, and an interval-integrable squared residual, `integratedResidual`
vanishes if and only if the dynamic residual vanishes almost everywhere on `[t₀, tf]`. -/
theorem integratedResidual_eq_zero_iff_ae {xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)}
    {utilde : ℝ → Fin Nu → ℝ}
    (hint : IntervalIntegrable
      (fun t ↦ ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2)
      MeasureTheory.volume t₀ tf) :
    integratedResidual t₀ tf F xtilde utilde = 0 ↔
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ tf),
        F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t = 0 := by
  have hscale_ne : ((tf - t₀) * (NF : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr hNF.ne'))
  rw [integratedResidual_apply, mul_eq_zero, or_iff_right hscale_ne,
    intervalIntegral.integral_of_le ht.le,
    MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint.1,
    Filter.EventuallyEq, MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ by simp)

end IntegratedResidualZero

private theorem eq_zero_on_Icc_of_nonneg_continuousOn_integral_eq_zero {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc a b))
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ h t) (hint_zero : ∫ t in a..b, h t = 0) :
    ∀ t ∈ Set.Icc a b, h t = 0 := by
  have hint : IntervalIntegrable h MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab.le]
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hab.le] at hint_zero
  have hae_Ioc : h =ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        hnonneg t (Set.Ioc_subset_Icc_self ht)) hint.1).mp hint_zero
  intro t₀ ht₀; by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀) (h t₀ / 2)
    (half_pos (lt_of_le_of_ne (hnonneg t₀ ht₀) (Ne.symm hne)))
  set L : ℝ := max a (t₀ - δ / 2); set R : ℝ := min b (t₀ + δ / 2)
  have hLR : L < R := by
    simp only [L, R, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : Set.Ioc L R ⊆ Set.Ioc a b := Set.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
  have hfalse : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc L R), False := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hae_Ioc,
      MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht0 ht
    have hL : t₀ - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    have hR : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right _ _)
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    have hclose := Real.dist_eq (h t) (h t₀) ▸ hδ (Set.Ioc_subset_Icc_self (hsub ht)) hdist
    have ht0' : h t = 0 := ht0
    linarith [abs_sub_lt_iff.mp hclose]
  rw [MeasureTheory.ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, MeasureTheory.Measure.restrict_apply_univ,
    Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hfalse
  linarith

section IntegratedResidualCont

variable {Nx Nu NF : ℕ} {t₀ tf : ℝ} (ht : t₀ < tf) (hNF : 0 < NF)
  {F : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Nx) → (Fin Nu → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin NF)}

include ht hNF in
/-- For `t₀ < tf`, `0 < NF`, and a residual continuous on `[t₀, tf]`, `integratedResidual` vanishes
if and only if the dynamic equality holds at every `t ∈ [t₀, tf]`. -/
theorem integratedResidual_eq_zero_iff_forall_of_continuousOn
    {xtilde : ℝ → EuclideanSpace ℝ (Fin Nx)} {utilde : ℝ → Fin Nu → ℝ}
    (hcont : ContinuousOn
      (fun t ↦ F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t) (Set.Icc t₀ tf)) :
    integratedResidual t₀ tf F xtilde utilde = 0 ↔ ∀ t ∈ Set.Icc t₀ tf,
      F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t = 0 := by
  have hsq := (continuous_norm.comp_continuousOn hcont).pow 2
  refine ⟨fun hzero t ht_mem ↦ ?_, fun hall ↦ ?_⟩
  · have hscale_ne : ((tf - t₀) * (NF : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.ne') (Nat.cast_ne_zero.mpr hNF.ne'))
    rw [integratedResidual_apply, mul_eq_zero, or_iff_right hscale_ne] at hzero
    simpa using eq_zero_on_Icc_of_nonneg_continuousOn_integral_eq_zero ht hsq
      (fun _ _ ↦ sq_nonneg _) hzero t ht_mem
  · have hcongr : Set.EqOn
        (fun t ↦ ‖F (derivWithin xtilde (Set.Icc t₀ tf) t) (xtilde t) (utilde t) t‖ ^ 2)
        (fun _ ↦ 0) (Set.uIcc t₀ tf) := by
      rw [Set.uIcc_of_le ht.le]; intro t ht_mem; simp [hall t ht_mem]
    rw [integratedResidual_apply, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_zero, mul_zero]

include ht hNF in
/-- **Basis-subspace zero-residual characterization**: for continuous `F`, a `C¹` state trial
subspace `Vx`, and a continuous control trial subspace `Vu` on `[t₀, tf]` (`t₀ < tf`, `0 < NF`),
there exists `(xtilde, utilde) ∈ Vx × Vu` achieving `integratedResidual = 0` if and only if
`Vx × Vu` contains an exact differentiable solution of the dynamic equation on `[t₀, tf]`. -/
theorem exists_mem_submodule_integratedResidual_eq_zero_iff
    (hF : Continuous fun p :
        EuclideanSpace ℝ (Fin Nx) × EuclideanSpace ℝ (Fin Nx) × (Fin Nu → ℝ) × ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)
    {Vx : Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin Nx))} {Vu : Submodule ℝ (ℝ → Fin Nu → ℝ)}
    (hVx : ∀ x ∈ Vx, ContDiffOn ℝ 1 x (Set.Icc t₀ tf))
    (hVu : ∀ u ∈ Vu, ContinuousOn u (Set.Icc t₀ tf)) :
    (∃ xtilde ∈ Vx, ∃ utilde ∈ Vu, integratedResidual t₀ tf F xtilde utilde = 0) ↔
      ∃ x ∈ Vx, ∃ u ∈ Vu, DifferentiableOn ℝ x (Set.Icc t₀ tf) ∧
        ∀ t ∈ Set.Icc t₀ tf, F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t = 0 := by
  have hres_cont : ∀ {x} {u}, x ∈ Vx → u ∈ Vu →
      ContinuousOn (fun t ↦ F (derivWithin x (Set.Icc t₀ tf) t) (x t) (u t) t) (Set.Icc t₀ tf) :=
    fun hx hu ↦ hF.comp_continuousOn
      (((hVx _ hx).continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl).prodMk
        ((hVx _ hx).continuousOn.prodMk ((hVu _ hu).prodMk continuousOn_id)))
  exact ⟨fun ⟨x, hx, u, hu, hz⟩ ↦ ⟨x, hx, u, hu, (hVx x hx).differentiableOn one_ne_zero,
      (integratedResidual_eq_zero_iff_forall_of_continuousOn ht hNF (hres_cont hx hu)).mp hz⟩,
    fun ⟨x, hx, u, hu, _, hall⟩ ↦ ⟨x, hx, u, hu,
      (integratedResidual_eq_zero_iff_forall_of_continuousOn ht hNF (hres_cont hx hu)).mpr hall⟩⟩

end IntegratedResidualCont

/-! ### Interior-discontinuity continuous and polynomial approximation barrier -/

/-- Any continuous function `g : ℝ → E` on `[a, b]` incurs pointwise error at least
`‖vRight - vLeft‖ / 2` when approximating a step function with an interior jump at
`tStar ∈ (a, b)`. -/
theorem norm_jump_div_two_le_sup_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {a tStar b : ℝ} (ha : a < tStar) (hb : tStar < b) (vLeft vRight : E)
    {g : ℝ → E} (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ t ∈ Set.Icc a b,
      ‖vRight - vLeft‖ / 2 ≤ ‖(if t < tStar then vLeft else vRight) - g t‖ := by
  by_contra! hlt
  have htStar_mem : tStar ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hright : ‖vRight - g tStar‖ < ‖vRight - vLeft‖ / 2 := by
    simpa [lt_irrefl] using hlt tStar htStar_mem
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg tStar htStar_mem)
    (‖vRight - vLeft‖ / 2 - ‖vRight - g tStar‖) (sub_pos.mpr hright)
  set t₁ : ℝ := max a (tStar - δ / 2)
  have ht₁_lt : t₁ < tStar := max_lt ha (by linarith)
  have ht₁_mem : t₁ ∈ Set.Icc a b := ⟨le_max_left _ _, ht₁_lt.le.trans hb.le⟩
  have hge : tStar - δ / 2 ≤ t₁ := le_max_right _ _
  have ht₁_dist : dist t₁ tStar < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
  have hosc : ‖g t₁ - g tStar‖ < ‖vRight - vLeft‖ / 2 - ‖vRight - g tStar‖ := by
    simpa [dist_eq_norm] using hδ ht₁_mem ht₁_dist
  have hleft : ‖vLeft - g t₁‖ < ‖vRight - vLeft‖ / 2 := by simpa [ht₁_lt] using hlt t₁ ht₁_mem
  have htri : ‖vRight - vLeft‖ ≤ ‖vRight - g tStar‖ + ‖g t₁ - g tStar‖ + ‖vLeft - g t₁‖ := by
    calc ‖vRight - vLeft‖
        = ‖(vRight - g tStar) + (g tStar - g t₁) + (g t₁ - vLeft)‖ := by abel_nf
      _ ≤ ‖(vRight - g tStar) + (g tStar - g t₁)‖ + ‖g t₁ - vLeft‖ := norm_add_le _ _
      _ ≤ ‖vRight - g tStar‖ + ‖g tStar - g t₁‖ + ‖g t₁ - vLeft‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖vRight - g tStar‖ + ‖g t₁ - g tStar‖ + ‖vLeft - g t₁‖ := by
          rw [norm_sub_rev (g tStar) (g t₁), norm_sub_rev (g t₁) vLeft]
  linarith

/-- Any continuous function `g : ℝ → E` on `[a, b]` has strictly positive integrated squared error
against a step function with a nonzero interior jump `vLeft ≠ vRight` at `tStar ∈ (a, b)`. -/
theorem integral_norm_step_sub_sq_pos_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {a tStar b : ℝ} (ha : a < tStar) (hb : tStar < b) {vLeft vRight : E} (hv : vLeft ≠ vRight)
    {g : ℝ → E} (hg : ContinuousOn g (Set.Icc a b)) :
    0 < ∫ t in a..b, ‖(if t < tStar then vLeft else vRight) - g t‖ ^ 2 := by
  let f : ℝ → E := fun t ↦ if t < tStar then vLeft else vRight
  have hgL_cont : ContinuousOn (fun t ↦ ‖vLeft - g t‖ ^ 2) (Set.Icc a tStar) :=
    (continuous_norm.comp_continuousOn
      (continuousOn_const.sub (hg.mono (Set.Icc_subset_Icc_right hb.le)))).pow 2
  have hgR_cont : ContinuousOn (fun t ↦ ‖vRight - g t‖ ^ 2) (Set.Icc tStar b) :=
    (continuous_norm.comp_continuousOn
      (continuousOn_const.sub (hg.mono (Set.Icc_subset_Icc_left ha.le)))).pow 2
  have hae_L : (fun t ↦ ‖vLeft - g t‖ ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a tStar)]
      (fun t ↦ ‖f t - g t‖ ^ 2) := by
    rw [Set.uIoc_of_le ha.le, Filter.EventuallyEq,
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    simp [f, ht.2]
  have hae_R : (fun t ↦ ‖vRight - g t‖ ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc tStar b)]
      (fun t ↦ ‖f t - g t‖ ^ 2) := by
    rw [Set.uIoc_of_le hb.le]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    simp [f, not_lt.mpr ht.1.le]
  have hint_L := (hgL_cont.intervalIntegrable_of_Icc ha.le).congr_ae hae_L
  have hint_R := (hgR_cont.intervalIntegrable_of_Icc hb.le).congr_ae hae_R
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R,
    intervalIntegral.integral_congr_ae (MeasureTheory.ae_imp_of_ae_restrict hae_L.symm),
    intervalIntegral.integral_congr_ae (MeasureTheory.ae_imp_of_ae_restrict hae_R.symm)]
  have hL_nonneg : 0 ≤ ∫ t in a..tStar, ‖vLeft - g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha.le fun _ _ ↦ sq_nonneg _
  have hR_nonneg : 0 ≤ ∫ t in tStar..b, ‖vRight - g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hb.le fun _ _ ↦ sq_nonneg _
  by_contra! hle
  have h_at_L := eq_zero_on_Icc_of_nonneg_continuousOn_integral_eq_zero ha hgL_cont
    (fun _ _ ↦ sq_nonneg _) (by linarith) tStar ⟨ha.le, le_rfl⟩
  have h_at_R := eq_zero_on_Icc_of_nonneg_continuousOn_integral_eq_zero hb hgR_cont
    (fun _ _ ↦ sq_nonneg _) (by linarith) tStar ⟨le_rfl, hb.le⟩
  have hvL : g tStar = vLeft := (sub_eq_zero.mp (by simpa using h_at_L)).symm
  have hvR : g tStar = vRight := (sub_eq_zero.mp (by simpa using h_at_R)).symm
  exact hv (hvL.symm.trans hvR)

/-- For every polynomial degree `d : ℕ`, any Lagrange polynomial `Lagrange.nodalReconstruct ξ coeff`
incurs strictly positive `L²` approximation error on `[a, b]` across an interior jump
`vLeft ≠ vRight` at `tStar ∈ (a, b)`. -/
theorem integral_norm_step_sub_nodalReconstruct_sq_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {a tStar b : ℝ} (ha : a < tStar) (hb : tStar < b) {vLeft vRight : E} (hv : vLeft ≠ vRight)
    (ξ : Fin (d + 1) → ℝ) (coeff : Fin (d + 1) → E) :
    0 < ∫ t in a..b,
      ‖(if t < tStar then vLeft else vRight) - Lagrange.nodalReconstruct ξ coeff t‖ ^ 2 :=
  integral_norm_step_sub_sq_pos_of_continuousOn ha hb hv
    (Lagrange.contDiff_nodalReconstruct ξ coeff 0).continuous.continuousOn

/-! ### Piecewise Lagrange polynomial discretization and boundary-support continuity -/

/-- Placement of the first and last local support points of every subinterval `i` at the mesh
interval endpoints `τ_i^0 = t_i` and `τ_i^d = t_{i+1}`. -/
def HasBoundarySupports {N d : ℕ} (t : Fin (N + 1) → ℝ) (τ : Fin N → Fin (d + 1) → ℝ) : Prop :=
  ∀ i : Fin N, τ i 0 = t i.castSucc ∧ τ i (Fin.last d) = t i.succ

theorem hasBoundarySupports_def {N d : ℕ} (t : Fin (N + 1) → ℝ) (τ : Fin N → Fin (d + 1) → ℝ) :
    HasBoundarySupports t τ = (∀ i : Fin N, τ i 0 = t i.castSucc ∧ τ i (Fin.last d) = t i.succ) :=
  rfl

@[simp, grind =]
theorem hasBoundarySupports_iff {N d : ℕ} (t : Fin (N + 1) → ℝ) (τ : Fin N → Fin (d + 1) → ℝ) :
    HasBoundarySupports t τ ↔ ∀ i : Fin N, τ i 0 = t i.castSucc ∧ τ i (Fin.last d) = t i.succ :=
  Iff.rfl

/-- Shared boundary decision variables `s_i^d = s_{i+1}^0` across adjacent subintervals. -/
def SharesBoundaryNodes {E : Type*} {N d : ℕ} (coeff : Fin N → Fin (d + 1) → E) : Prop :=
  ∀ (i j : Fin N), i.val + 1 = j.val → coeff i (Fin.last d) = coeff j 0

theorem sharesBoundaryNodes_def {E : Type*} {N d : ℕ} (coeff : Fin N → Fin (d + 1) → E) :
    SharesBoundaryNodes coeff =
      (∀ (i j : Fin N), i.val + 1 = j.val → coeff i (Fin.last d) = coeff j 0) := rfl

@[simp, grind =]
theorem sharesBoundaryNodes_iff {E : Type*} {N d : ℕ} (coeff : Fin N → Fin (d + 1) → E) :
    SharesBoundaryNodes coeff ↔
      ∀ (i j : Fin N), i.val + 1 = j.val → coeff i (Fin.last d) = coeff j 0 := Iff.rfl

section LocalLagrangeModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N d : ℕ}

/-- Local degree-`d` Lagrange polynomial reconstruction `χ̃_i(r)` on the `i`-th mesh subinterval
from support nodes `τ i : Fin (d + 1) → ℝ` and nodal coefficients `coeff i : Fin (d + 1) → E`. -/
noncomputable def localLagrangePoly (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) : E :=
  Lagrange.nodalReconstruct (τ i) (coeff i) r

theorem localLagrangePoly_def (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) :
    localLagrangePoly τ coeff i = Lagrange.nodalReconstruct (τ i) (coeff i) := rfl

/-- Evaluating `localLagrangePoly τ coeff i` at `r` agrees with
`Lagrange.nodalReconstruct (τ i) (coeff i) r`. -/
theorem localLagrangePoly_eq_nodalReconstruct (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) :
    localLagrangePoly τ coeff i r = Lagrange.nodalReconstruct (τ i) (coeff i) r := rfl

@[simp, grind =]
theorem localLagrangePoly_apply (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) :
    localLagrangePoly τ coeff i r =
      ∑ j : Fin (d + 1), (Lagrange.basis Finset.univ (τ i) j).eval r • coeff i j :=
  Lagrange.nodalReconstruct_apply (τ i) (coeff i) r

/-- Explicit product formula `∑ j, (∏ k ≠ j, (r - τ i k) / (τ i j - τ i k)) • coeff i j` for the
local Lagrange basis polynomial `localLagrangePoly`. -/
theorem localLagrangePoly_eq_sum_prod (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) :
    localLagrangePoly τ coeff i r =
      ∑ j : Fin (d + 1),
        (∏ k ∈ Finset.univ.erase j, ((r - τ i k) / (τ i j - τ i k))) • coeff i j := by
  rw [localLagrangePoly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • coeff i j) ?_
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, inv_mul_eq_div]

/-- Nodal interpolation property: for pairwise distinct local supports `τ i`, evaluating
`localLagrangePoly τ coeff i` at `τ i j` recovers the nodal coefficient `coeff i j`. -/
theorem localLagrangePoly_eval_support {τ : Fin N → Fin (d + 1) → ℝ}
    (coeff : Fin N → Fin (d + 1) → E) {i : Fin N} (hτ : Function.Injective (τ i))
    (j : Fin (d + 1)) :
    localLagrangePoly τ coeff i (τ i j) = coeff i j :=
  Lagrange.nodalReconstruct_node hτ (coeff i) j

/-- Global piecewise Lagrange polynomial `x̃(r)` across `N` subintervals `[t_i, t_{i+1}]`: selects
the smallest index `i : Fin N` with `r ≤ t i.succ`, defaulting to the final interval `N - 1` when
`r > t_N`. -/
noncomputable def piecewiseLagrange (hN : 0 < N) (t : Fin (N + 1) → ℝ)
    (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E) (r : ℝ) : E :=
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ r ≤ t i.succ
  let idx : Fin N :=
    if hS : S.Nonempty then S.min' hS else ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  localLagrangePoly τ coeff idx r

theorem piecewiseLagrange_def (hN : 0 < N) (t : Fin (N + 1) → ℝ)
    (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E) (r : ℝ) :
    piecewiseLagrange hN t τ coeff r =
      localLagrangePoly τ coeff
        (if hS : (Finset.univ.filter fun i : Fin N ↦ r ≤ t i.succ).Nonempty then
          (Finset.univ.filter fun i : Fin N ↦ r ≤ t i.succ).min' hS
        else ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) r := rfl

/-- Inter-element continuity constraint `χ̃_i(t_{i+1}) = χ̃_{i+1}(t_{i+1})` across all adjacent mesh
subintervals `i, j : Fin N` with `i.val + 1 = j.val`. -/
def IsContinuousAtNodes (t : Fin (N + 1) → ℝ) (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) : Prop :=
  ∀ (i j : Fin N), i.val + 1 = j.val →
    localLagrangePoly τ coeff i (t i.succ) = localLagrangePoly τ coeff j (t j.castSucc)

theorem isContinuousAtNodes_def (t : Fin (N + 1) → ℝ) (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) :
    IsContinuousAtNodes t τ coeff =
      (∀ (i j : Fin N), i.val + 1 = j.val →
        localLagrangePoly τ coeff i (t i.succ) = localLagrangePoly τ coeff j (t j.castSucc)) := rfl

@[simp, grind =]
theorem isContinuousAtNodes_iff (t : Fin (N + 1) → ℝ) (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) :
    IsContinuousAtNodes t τ coeff ↔
      ∀ (i j : Fin N), i.val + 1 = j.val →
        localLagrangePoly τ coeff i (t i.succ) = localLagrangePoly τ coeff j (t j.castSucc) :=
  Iff.rfl

/-- Endpoint matching constraints `χ̃_0(t₀) = x₀` and `χ̃_{N-1}(tf) = xf`. -/
def MatchesBoundaryValues (hN : 0 < N) (t₀ tf : ℝ) (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (x₀ xf : E) : Prop :=
  localLagrangePoly τ coeff ⟨0, hN⟩ t₀ = x₀ ∧
    localLagrangePoly τ coeff ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf = xf

theorem matchesBoundaryValues_def (hN : 0 < N) (t₀ tf : ℝ) (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (x₀ xf : E) :
    MatchesBoundaryValues hN t₀ tf τ coeff x₀ xf =
      (localLagrangePoly τ coeff ⟨0, hN⟩ t₀ = x₀ ∧
        localLagrangePoly τ coeff ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf = xf) := rfl

@[simp, grind =]
theorem matchesBoundaryValues_iff (hN : 0 < N) (t₀ tf : ℝ) (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (x₀ xf : E) :
    MatchesBoundaryValues hN t₀ tf τ coeff x₀ xf ↔
      localLagrangePoly τ coeff ⟨0, hN⟩ t₀ = x₀ ∧
        localLagrangePoly τ coeff ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ tf = xf := Iff.rfl

private theorem min_filter_eq_of_gt_castSucc_le_succ {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (i : Fin N) {r : ℝ} (hgt : t i.castSucc < r) (hle : r ≤ t i.succ)
    (hS : (Finset.univ.filter fun j : Fin N ↦ r ≤ t j.succ).Nonempty) :
    (Finset.univ.filter fun j : Fin N ↦ r ≤ t j.succ).min' hS = i := by
  let S := Finset.univ.filter fun j : Fin N ↦ r ≤ t j.succ
  apply le_antisymm (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))
  by_contra! hlt
  have hk_le : r ≤ t (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  linarith [ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]

/-- On every open subinterval `(t_i, t_{i+1})` of a strictly increasing mesh `t`,
`piecewiseLagrange` agrees with `localLagrangePoly τ coeff i` (even without inter-element
continuity, accommodating discontinuous piecewise polynomial controls `ũ`). -/
theorem piecewiseLagrange_eq_local_on_Ioo {hN : 0 < N} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E)
    (i : Fin N) {r : ℝ} (hr : r ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    piecewiseLagrange hN t τ coeff r = localLagrangePoly τ coeff i r := by
  have hS : (Finset.univ.filter fun j : Fin N ↦ r ≤ t j.succ).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr.2.le⟩⟩
  rw [piecewiseLagrange_def, dite_eq_left_of_eq_true (eq_true hS),
    min_filter_eq_of_gt_castSucc_le_succ ht i hr.1 hr.2.le hS]

/-- When `IsContinuousAtNodes t τ coeff` holds on a strictly increasing mesh `t`,
`piecewiseLagrange` agrees with `localLagrangePoly τ coeff i` on the entire closed subinterval
`[t_i, t_{i+1}]`. -/
theorem piecewiseLagrange_eq_local_on_Icc {hN : 0 < N} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {τ : Fin N → Fin (d + 1) → ℝ} {coeff : Fin N → Fin (d + 1) → E}
    (hcont : IsContinuousAtNodes t τ coeff)
    (i : Fin N) {r : ℝ} (hr : r ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    piecewiseLagrange hN t τ coeff r = localLagrangePoly τ coeff i r := by
  have hS : (Finset.univ.filter fun j : Fin N ↦ r ≤ t j.succ).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr.2⟩⟩
  rw [piecewiseLagrange_def, dite_eq_left_of_eq_true (eq_true hS)]
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · by_cases hi0 : i.val = 0
    · have hk_le : (Finset.univ.filter fun j : Fin N ↦ t i.castSucc ≤ t j.succ).min' hS ≤ i :=
        Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr.2⟩)
      have hk_eq : (Finset.univ.filter fun j : Fin N ↦ t i.castSucc ≤ t j.succ).min' hS = i := by
        ext; omega
      rw [hk_eq]
    · let iPrev : Fin N := ⟨i.val - 1, by omega⟩
      have hprev_succ : iPrev.succ = i.castSucc := by ext; simp [iPrev]; omega
      have hprev_gt : t iPrev.castSucc < t i.castSucc := hprev_succ ▸ ht Fin.castSucc_lt_succ
      rw [min_filter_eq_of_gt_castSucc_le_succ ht iPrev hprev_gt (by rw [hprev_succ]) hS]
      nth_rw 1 [← hprev_succ]
      exact hcont iPrev i (by simp [iPrev]; omega)
  · rw [min_filter_eq_of_gt_castSucc_le_succ ht i hgt hr.2 hS]

/-- Under `IsContinuousAtNodes` on a strictly increasing mesh `t`, evaluating the global piecewise
Lagrange polynomial `piecewiseLagrange` at a local support node `τ i j ∈ [t_i, t_{i+1}]` with
injective local nodes `τ i` recovers the nodal coefficient `coeff i j`. -/
theorem piecewiseLagrange_eval_support {hN : 0 < N} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {τ : Fin N → Fin (d + 1) → ℝ} {coeff : Fin N → Fin (d + 1) → E}
    (hcont : IsContinuousAtNodes t τ coeff)
    (i : Fin N) (hτ : Function.Injective (τ i)) (j : Fin (d + 1))
    (hmem : τ i j ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    piecewiseLagrange hN t τ coeff (τ i j) = coeff i j :=
  (piecewiseLagrange_eq_local_on_Icc ht hcont i hmem).trans
    (localLagrangePoly_eval_support coeff hτ j)

/-- Under pairwise distinct local supports placed at interval boundaries (`HasBoundarySupports`),
inter-element continuity `IsContinuousAtNodes` is equivalent to sharing boundary coefficients
`SharesBoundaryNodes`. -/
theorem isContinuousAtNodes_iff_sharesBoundaryNodes {t : Fin (N + 1) → ℝ}
    {τ : Fin N → Fin (d + 1) → ℝ} (coeff : Fin N → Fin (d + 1) → E)
    (hτ : ∀ i : Fin N, Function.Injective (τ i)) (hb : HasBoundarySupports t τ) :
    IsContinuousAtNodes t τ coeff ↔ SharesBoundaryNodes coeff := by
  rw [isContinuousAtNodes_iff, sharesBoundaryNodes_iff]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  rw [← (hb i).2, ← (hb j).1, localLagrangePoly_eval_support coeff (hτ i) (Fin.last d),
    localLagrangePoly_eval_support coeff (hτ j) 0]

/-- Under pairwise distinct local supports placed at interval boundaries (`HasBoundarySupports`)
with `t 0 = t₀` and `t (Fin.last N) = tf`, `MatchesBoundaryValues` is equivalent to fixing the
initial and final nodal variables `coeff 0 0 = x₀` and `coeff (N - 1) d = xf`. -/
theorem matchesBoundaryValues_iff_of_hasBoundarySupports {hN : 0 < N} {t₀ tf : ℝ}
    {t : Fin (N + 1) → ℝ} (ht₀ : t 0 = t₀) (htf : t (Fin.last N) = tf)
    {τ : Fin N → Fin (d + 1) → ℝ} (coeff : Fin N → Fin (d + 1) → E)
    (hτ : ∀ i : Fin N, Function.Injective (τ i)) (hb : HasBoundarySupports t τ) (x₀ xf : E) :
    MatchesBoundaryValues hN t₀ tf τ coeff x₀ xf ↔
      coeff ⟨0, hN⟩ 0 = x₀ ∧ coeff ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last d) = xf := by
  rw [matchesBoundaryValues_iff]
  have h0 : t₀ = τ ⟨0, hN⟩ 0 := by rw [(hb ⟨0, hN⟩).1, ← ht₀]; congr 1
  have hlast : tf = τ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (Fin.last d) := by
    rw [(hb ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).2, ← htf]; congr 1; ext; simp; omega
  rw [h0, hlast, localLagrangePoly_eval_support coeff (hτ ⟨0, hN⟩) 0,
    localLagrangePoly_eval_support coeff (hτ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) (Fin.last d)]

end LocalLagrangeModule

/-- For every polynomial degree `1 ≤ d` and strictly increasing mesh `t`, affinely mapped
equidistant nodes on each subinterval satisfy `HasBoundarySupports` and are strictly increasing
(hence injective) on every subinterval. -/
theorem hasBoundarySupports_equidistant {N d : ℕ} (hd : 1 ≤ d) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) :
    let τ : Fin N → Fin (d + 1) → ℝ := fun i j ↦
      t i.castSucc + (t i.succ - t i.castSucc) * Quadrature.equidistantUnitNodes d j
    HasBoundarySupports t τ ∧ ∀ i : Fin N, StrictMono (τ i) := by
  intro τ
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j₁ j₂ hj ↦ ?_⟩
  · dsimp only [τ]; rw [Quadrature.equidistantUnitNodes_zero]; ring
  · dsimp only [τ]; rw [Quadrature.equidistantUnitNodes_last hd]; ring
  · have hdt : 0 < t i.succ - t i.castSucc := sub_pos.mpr (ht Fin.castSucc_lt_succ)
    dsimp only [τ]
    linarith [mul_lt_mul_of_pos_left (Quadrature.strictMono_equidistantUnitNodes hd hj) hdt]

section LocalLagrangeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N d : ℕ}

/-- Smoothness of `localLagrangePoly` of arbitrary order `n`. -/
theorem contDiff_localLagrangePoly (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (n : WithTop ℕ∞) :
    ContDiff ℝ n (localLagrangePoly τ coeff i) :=
  Lagrange.contDiff_nodalReconstruct (τ i) (coeff i) n

/-- Derivative `χ̃_i'(r) = ∑ j, (Lagrange.basis Finset.univ (τ i) j).derivative.eval r • coeff i j`
of the `i`-th local Lagrange polynomial. -/
noncomputable def localLagrangeDeriv (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) : E :=
  ∑ j : Fin (d + 1), (Lagrange.basis Finset.univ (τ i) j).derivative.eval r • coeff i j

theorem localLagrangeDeriv_def (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) :
    localLagrangeDeriv τ coeff i = fun r ↦
      ∑ j : Fin (d + 1), (Lagrange.basis Finset.univ (τ i) j).derivative.eval r • coeff i j := rfl

@[simp, grind =]
theorem localLagrangeDeriv_apply (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) :
    localLagrangeDeriv τ coeff i r =
      ∑ j : Fin (d + 1), (Lagrange.basis Finset.univ (τ i) j).derivative.eval r • coeff i j := rfl

/-- `localLagrangePoly τ coeff i` has derivative `localLagrangeDeriv τ coeff i r` at all `r : ℝ`. -/
theorem hasDerivAt_localLagrangePoly (τ : Fin N → Fin (d + 1) → ℝ)
    (coeff : Fin N → Fin (d + 1) → E) (i : Fin N) (r : ℝ) :
    HasDerivAt (localLagrangePoly τ coeff i) (localLagrangeDeriv τ coeff i r) r :=
  Lagrange.hasDerivAt_nodalReconstruct (τ i) (coeff i) r

private theorem Icc_eq_iUnion_subintervals (hN : 0 < N) {t₀ tf : ℝ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (ht₀ : t 0 = t₀) (htf : t (Fin.last N) = tf) :
    Set.Icc t₀ tf = ⋃ i : Fin N, Set.Icc (t i.castSucc) (t i.succ) := by
  ext r; simp only [Set.mem_Icc, Set.mem_iUnion]
  refine ⟨fun ⟨hr₀, hrf⟩ ↦ ?_, fun ⟨i, hr₁, hr₂⟩ ↦
    ⟨ht₀ ▸ (ht.monotone (Fin.zero_le _)).trans hr₁, hr₂.trans (htf ▸ ht.monotone (Fin.le_last _))⟩⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ r ≤ t j.succ
  have hlast : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N).succ = Fin.last N := by
    ext; simp; omega
  have hS : S.Nonempty :=
    ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hlast, htf]⟩⟩
  let i : Fin N := S.min' hS
  refine ⟨i, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
  by_cases hi0 : i.val = 0
  · have hi_eq : i.castSucc = 0 := by ext; exact hi0
    rwa [hi_eq, ht₀]
  · let iPrev : Fin N := ⟨i.val - 1, by omega⟩
    have hprev_lt : iPrev < i := by change iPrev.val < i.val; simp [iPrev]; omega
    have hnot_mem : iPrev ∉ S := fun hm ↦ not_le_of_gt hprev_lt (Finset.min'_le S iPrev hm)
    have hgt : t iPrev.succ < r := lt_of_not_ge fun hle ↦
      hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hprev_succ : iPrev.succ = i.castSucc := by ext; simp [iPrev]; omega
    exact (hprev_succ ▸ hgt).le

/-- Under `IsContinuousAtNodes` on a strictly increasing mesh `t` spanning `[t₀, tf]`,
`piecewiseLagrange` is continuous on `[t₀, tf]`. -/
theorem continuousOn_piecewiseLagrange {hN : 0 < N} {t₀ tf : ℝ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (ht₀ : t 0 = t₀) (htf : t (Fin.last N) = tf)
    {τ : Fin N → Fin (d + 1) → ℝ} {coeff : Fin N → Fin (d + 1) → E}
    (hcont : IsContinuousAtNodes t τ coeff) :
    ContinuousOn (piecewiseLagrange hN t τ coeff) (Set.Icc t₀ tf) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨⋃ i : Fin N, (localLagrangePoly τ coeff i) ⁻¹' C ∩ Set.Icc (t i.castSucc) (t i.succ),
    isClosed_iUnion_of_finite fun i ↦
      (hC.preimage (contDiff_localLagrangePoly τ coeff i 0).continuous).inter isClosed_Icc, ?_⟩
  have hcov := Icc_eq_iUnion_subintervals hN ht ht₀ htf
  ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨hrC, hrIcc⟩
    obtain ⟨i, hri⟩ := Set.mem_iUnion.mp (hcov ▸ hrIcc)
    exact ⟨⟨i, by rwa [← piecewiseLagrange_eq_local_on_Icc ht hcont i hri], hri⟩, hrIcc⟩
  · rintro ⟨⟨i, hrC, hri⟩, hrIcc⟩
    exact ⟨by rwa [piecewiseLagrange_eq_local_on_Icc ht hcont i hri], hrIcc⟩

/-- On every open subinterval `(t_i, t_{i+1})` of a strictly increasing mesh `t`,
`piecewiseLagrange` has derivative `localLagrangeDeriv τ coeff i r`. -/
theorem hasDerivAt_piecewiseLagrange_on_Ioo {hN : 0 < N} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E)
    (i : Fin N) {r : ℝ} (hr : r ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    HasDerivAt (piecewiseLagrange hN t τ coeff) (localLagrangeDeriv τ coeff i r) r :=
  (hasDerivAt_localLagrangePoly τ coeff i r).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun _ hs ↦
      piecewiseLagrange_eq_local_on_Ioo ht τ coeff i hs)

/-- On every open subinterval `(t_i, t_{i+1})` of a strictly increasing mesh `t`,
`piecewiseLagrange` has within-set derivative `localLagrangeDeriv τ coeff i r` relative to any
subset `s ⊆ ℝ` (in particular `Set.Icc t₀ tf`). -/
theorem hasDerivWithinAt_piecewiseLagrange_on_Ioo {hN : 0 < N} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E)
    {s : Set ℝ} (i : Fin N) {r : ℝ} (hr : r ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    HasDerivWithinAt (piecewiseLagrange hN t τ coeff) (localLagrangeDeriv τ coeff i r) s r :=
  (hasDerivAt_piecewiseLagrange_on_Ioo ht τ coeff i hr).hasDerivWithinAt

/-- On every open subinterval `(t_i, t_{i+1})` of a strictly increasing mesh `t` spanning
`[t₀, tf]`, `derivWithin (piecewiseLagrange hN t τ coeff) (Set.Icc t₀ tf) r` equals
`localLagrangeDeriv τ coeff i r`. -/
theorem derivWithin_piecewiseLagrange_eq_on_Ioo {hN : 0 < N} {t₀ tf : ℝ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (ht₀ : t 0 = t₀) (htf : t (Fin.last N) = tf)
    (τ : Fin N → Fin (d + 1) → ℝ) (coeff : Fin N → Fin (d + 1) → E)
    (i : Fin N) {r : ℝ} (hr : r ∈ Set.Ioo (t i.castSucc) (t i.succ)) :
    derivWithin (piecewiseLagrange hN t τ coeff) (Set.Icc t₀ tf) r =
      localLagrangeDeriv τ coeff i r := by
  have ht₀_le : t₀ ≤ t i.castSucc := ht₀ ▸ ht.monotone (Fin.zero_le _)
  have htf_ge : t i.succ ≤ tf := htf ▸ ht.monotone (Fin.le_last _)
  exact (hasDerivWithinAt_piecewiseLagrange_on_Ioo ht τ coeff i hr).derivWithin
    (uniqueDiffOn_Icc ((ht₀_le.trans_lt hr.1).trans (hr.2.trans_le htf_ge)) r
      ⟨ht₀_le.trans hr.1.le, hr.2.le.trans htf_ge⟩)

end LocalLagrangeNormed

end Papers.arxiv_2205_08613
