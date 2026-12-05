module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.NBody.ShapeSpace
public import Papers.arxiv_2207_02582.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Symmetry Puzzles, Shape Space, and Quarter-Period Syzygies

Formalization of Section 3 ("Symmetry Puzzles") of Richard Montgomery, *Dropping Bodies*
(`arXiv:2207.02582v1`, `Try4.tex`, `lines 310–410`, together with
the rotational quarter-period collision obstruction in `lines 444–452`):

- **Cauchy–Lipschitz uniqueness, time-reversal symmetry, and periodic brake shuttling**:
  dyadic subperiod dichotomy and affine spatio-temporal symmetry propagation for abstract dropped
  orbits
  (`Papers.arxiv_2207_02582.const_or_exists_dyadic_subperiod_ne_of_periodic_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.add_half_period_eq_of_symm_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.quarter_period_fixed_of_symm_isDroppedOrbit`), initial-value
  uniqueness for gravitational $N$-body solutions
  (`Papers.arxiv_2207_02582.IsGravitationalSolOn`),
  local and global brake time-reversal evenness $q(-t) = q(t)$, half-period reflection symmetry
  $q(T / 2 + h) = q(T / 2 - h)$, vanishing velocity at the half-period $t = T / 2$, period halving
  when $q(T / 2) = q(0)$, endpoint distinctness for minimal positive periods, and unconditional
  dyadic-subperiod endpoint distinctness for arbitrary positive periods $T > 0$ via absence of
  gravitational equilibria
  (`Papers.arxiv_2207_02582.exists_dyadic_subperiod_distinct_brake_of_periodic`).
- **Spatial isometries, mass permutations, shape-space distinctness, and Gofen's first paradox**:
  the Euclidean-isometry $\times$ body-permutation action `Papers.arxiv_2207_02582.euclidPermAct`
  and its equivariance for `Papers.arxiv_2207_02582.IsGravitationalSolOn`; Montgomery's
  shape-space distinctness theorem
  `Papers.arxiv_2207_02582.toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit` proving that
  a planar periodic gravitational dropped orbit with $q(T / 2) \ne q(0)$ (in particular, for any
  minimal positive period $T > 0$) must shuttle between two strictly distinct shapes in
  `Dynamics.ShapeSpace`; unlabelled rotational congruence
  `Papers.arxiv_2207_02582.UnlabelledRotCongruent` and Euler midpoint configurations
  `Papers.arxiv_2207_02582.IsEulerMidpointFor`; and the resolution of Gofen's $180^\circ$-rotation
  paradox (`Papers.arxiv_2207_02582.labelled_shape_ne_and_unlabelled_congruent_of_neg_swap`)
  distinguishing unlabelled rotational congruence from labelled shape equivalence away from Euler
  midpoint configurations.
- **Spatio-temporal symmetry, quarter-period fixed points, reflection syzygies, and Euler
  midpoints**:
  propagation of any endpoint symmetry $F(q(0)) = q(T / 2)$ to the global spatio-temporal relation
  $q(t + T / 2) = F(q(t))$
  (`Papers.arxiv_2207_02582.gravitational_add_half_period_eq_euclidPermAct`) and its
  quarter-period fixed-point identity $q(T / 4) = F(q(T / 4))$
  (`Papers.arxiv_2207_02582.gravitational_quarter_period_fixed_euclidPermAct`); collinear
  quarter-period syzygies along the reflection line for reflection-symmetric brake orbits
  (`Papers.arxiv_2207_02582.gravitational_quarter_period_collinear_on_reflection_line`); and
  quarter-period Euler midpoint central configurations for brake orbits whose endpoints are related
  by central inversion composed with a transposition
  (`Papers.arxiv_2207_02582.gravitational_quarter_period_isEulerMidpoint`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_isCentralConfig_equal_mass`).

## Main declarations

- `Papers.arxiv_2207_02582.const_or_exists_dyadic_subperiod_ne_of_periodic_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.add_half_period_eq_of_symm_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.quarter_period_fixed_of_symm_isDroppedOrbit`: dyadic subperiod
  dichotomy, spatio-temporal symmetry propagation, and quarter-period fixed-point theorem for
  dropped orbits of autonomous second-order ODEs.
- `Papers.arxiv_2207_02582.IsGravitationalSolOn.eqOn_of_eq_of_deriv_eq`,
  `Papers.arxiv_2207_02582.IsGravitationalSolOn.eqOn_of_eq_of_deriv_apply_eq`: Cauchy–Lipschitz
  uniqueness for gravitational $N$-body trajectories on open preconnected time sets.
- `Papers.arxiv_2207_02582.gravitationalDroppedOn_neg_eq`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_neg_eq`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_half_period_symm`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_deriv_half_period`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_periodic_half_of_eq_zero`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_half_period_ne_of_minimal`,
  `Papers.arxiv_2207_02582.exists_dyadic_subperiod_distinct_brake_of_periodic`: local/global brake
  evenness, half-period brake shuttling, minimal-period endpoint distinctness, and dyadic-halving
  distinct brake theorem for arbitrary positive periods.
- `Papers.arxiv_2207_02582.euclidPermAct`,
  `Papers.arxiv_2207_02582.isCollisionFree_euclidPermAct_iff`,
  `Papers.arxiv_2207_02582.gravitationalGrad_euclidPermAct`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_euclidPermAct_iff`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_euclidPermAct_const_mass_iff`: spatial
  affine-isometry and body permutation action on $N$-body configurations and ODE invariance.
- `Papers.arxiv_2207_02582.not_orientedCongruent_half_period_of_gravitationalDroppedOrbit`,
  `Papers.arxiv_2207_02582.toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit`,
  `Papers.arxiv_2207_02582.toShapeSpace_ne_half_period_of_minimal_period`,
  `Papers.arxiv_2207_02582.exists_dyadic_subperiod_toShapeSpace_ne_of_periodic`: distinctness of
  endpoint shapes in `Dynamics.ShapeSpace` for planar periodic gravitational dropped orbits.
- `Papers.arxiv_2207_02582.UnlabelledRotCongruent`,
  `Papers.arxiv_2207_02582.IsEulerMidpointFor`,
  `Papers.arxiv_2207_02582.forall_two_smul_sub_swap_eq_iff`,
  `Papers.arxiv_2207_02582.forall_neg_swap_eq_iff`,
  `Papers.arxiv_2207_02582.unlabelledRotCongruent_neg_comp_swap`,
  `Papers.arxiv_2207_02582.orientedCongruent_neg_comp_swap_iff`,
  `Papers.arxiv_2207_02582.not_isEulerMidpointFor_of_affineIndependent`,
  `Papers.arxiv_2207_02582.not_isEulerMidpointFor_of_sum_eq_zero_of_neg_swap_ne`,
  `Papers.arxiv_2207_02582.labelled_shape_ne_and_unlabelled_congruent_of_neg_swap`,
  `Papers.arxiv_2207_02582.gravitational_unlabelled_congruent_and_toShapeSpace_ne_of_neg_swap`:
  unlabelled rotational congruence, Euler midpoint characterization, exclusion of Euler midpoint
  configurations, and resolution of Gofen's $180^\circ$ rotation paradox.
- `Papers.arxiv_2207_02582.gravitational_add_half_period_eq_euclidPermAct`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_fixed_euclidPermAct`: spatio-temporal
  symmetry propagation $q(t + T / 2) = F(q(t))$ and quarter-period fixed-point theorem
  $q(T / 4) = F(q(T / 4))$.
- `Papers.arxiv_2207_02582.affineSubspaceReflectionEquiv`,
  `Papers.arxiv_2207_02582.gravitational_reflection_symm_and_quarter_period_mem`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_collinear_on_reflection_line`:
  reflection-symmetric brake orbits and collinear quarter-period syzygies along the reflection line.
- `Papers.arxiv_2207_02582.isCentralConfig_of_isEulerMidpointFor_equal_mass`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_isEulerMidpoint`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_isCentralConfig_equal_mass`:
  central-inversion $\circ$ transposition brake orbits and quarter-period Euler midpoint central
  configurations.
- `Papers.arxiv_2207_02582.affineIndependent_equilateralTriangle2D`,
  `Papers.arxiv_2207_02582.equilateralTriangle2D_unlabelled_congruent_and_toShapeSpace_ne`,
  `Papers.arxiv_2207_02582.collinear_midpoint_toShapeSpace_eq_neg_swap`: concrete planar
  three-body witnesses and Euler-midpoint sharpness benchmark.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`):
- Section 3 (`lines 331–339`): unique dependence on initial conditions, time-reversal evenness
  $q(-t) = q(t)$ of dropped solutions, half-period reflection $q(T / 2 + h) = q(T / 2 - h)$, and
  the second brake instant at $t = T / 2$ —
  `Papers.arxiv_2207_02582.IsGravitationalSolOn.eqOn_of_eq_of_deriv_eq`,
  `Papers.arxiv_2207_02582.IsGravitationalSolOn.eqOn_of_eq_of_deriv_apply_eq`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOn_neg_eq`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_neg_eq`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_half_period_symm`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_deriv_half_period`.
- Section 3 (`lines 340–344`): period-halving argument and non-existence of gravitational critical
  points forcing distinct brake configurations —
  `Papers.arxiv_2207_02582.const_or_exists_dyadic_subperiod_ne_of_periodic_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_periodic_half_of_eq_zero`,
  `Papers.arxiv_2207_02582.gravitationalDroppedOrbit_half_period_ne_of_minimal`,
  `Papers.arxiv_2207_02582.exists_dyadic_subperiod_distinct_brake_of_periodic`.
- Section 3 (`lines 346–363`) and Section 4 (`lines 444–452`): spatial isometries, shape space of
  oriented congruence classes, and distinctness of the two endpoint shapes of a planar periodic
  gravitational brake orbit — `Papers.arxiv_2207_02582.euclidPermAct`,
  `Papers.arxiv_2207_02582.not_orientedCongruent_half_period_of_gravitationalDroppedOrbit`,
  `Papers.arxiv_2207_02582.toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit`,
  `Papers.arxiv_2207_02582.toShapeSpace_ne_half_period_of_minimal_period`,
  `Papers.arxiv_2207_02582.exists_dyadic_subperiod_toShapeSpace_ne_of_periodic`.
- Section 3 (`lines 364–379`, Figure `\ref{fig14Gofen}`): labelled vs. unlabelled planar triangles,
  permutation symmetries for equal masses, and resolution of Gofen's $180^\circ$-rotation paradox
  via $F = R_\pi \circ \sigma_{ij}$ —
  `Papers.arxiv_2207_02582.UnlabelledRotCongruent`,
  `Papers.arxiv_2207_02582.IsEulerMidpointFor`,
  `Papers.arxiv_2207_02582.unlabelledRotCongruent_neg_comp_swap`,
  `Papers.arxiv_2207_02582.orientedCongruent_neg_comp_swap_iff`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_euclidPermAct_iff`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_euclidPermAct_const_mass_iff`,
  `Papers.arxiv_2207_02582.not_isEulerMidpointFor_of_affineIndependent`,
  `Papers.arxiv_2207_02582.not_isEulerMidpointFor_of_sum_eq_zero_of_neg_swap_ne`,
  `Papers.arxiv_2207_02582.labelled_shape_ne_and_unlabelled_congruent_of_neg_swap`,
  `Papers.arxiv_2207_02582.gravitational_unlabelled_congruent_and_toShapeSpace_ne_of_neg_swap`.
- Section 3, `\label{eq: symm}` (`lines 380–393`) and `\label{eq: quarter_symm}` (`lines 393–399`):
  spatio-temporal symmetry $q(t + T / 2) = F(q(t))$ and quarter-period fixed point
  $q(T / 4) = F(q(T / 4))$ —
  `Papers.arxiv_2207_02582.add_half_period_eq_of_symm_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.quarter_period_fixed_of_symm_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.gravitational_add_half_period_eq_euclidPermAct`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_fixed_euclidPermAct`.
- Section 3 (`lines 400–405`, Figure `\ref{fig18Gofen}`): reflection-related brake endpoints force a
  collinear syzygy along the reflection line at $t = T / 4$ together with global reflectional
  spatio-temporal symmetry — `Papers.arxiv_2207_02582.affineSubspaceReflectionEquiv`,
  `Papers.arxiv_2207_02582.gravitational_reflection_symm_and_quarter_period_mem`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_collinear_on_reflection_line`.
- Section 3 (`lines 406–410`, Figure `\ref{fig14Gofen}`): central inversion composed with a body
  transposition forces an Euler midpoint configuration (and equal-mass central configuration) at
  $t = T / 4$ — `Papers.arxiv_2207_02582.forall_two_smul_sub_swap_eq_iff`,
  `Papers.arxiv_2207_02582.forall_neg_swap_eq_iff`,
  `Papers.arxiv_2207_02582.isCentralConfig_of_isEulerMidpointFor_equal_mass`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_isEulerMidpoint`,
  `Papers.arxiv_2207_02582.gravitational_quarter_period_isCentralConfig_equal_mass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped ContDiff EuclideanSpace Topology

/-! ### Cauchy–Lipschitz uniqueness, time-reversal symmetry, and periodic shuttling -/

section AbstractDroppedOrbitSymmetry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma pow_two_div_tendsto_zero (T : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ T / 2 ^ n) Filter.atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ T / 2 ^ n) = fun n : ℕ ↦ T * (1 / 2 : ℝ) ^ n from
    funext fun n ↦ by simp [div_eq_mul_inv, inv_pow], ← mul_zero T]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul T

/-- **Dyadic subperiod dichotomy for periodic dropped orbits**: for any $T$-periodic dropped orbit
with $T > 0$, either $q$ is identically constant at an equilibrium $F(q(0)) = 0$, or some dyadic
subperiod $T / 2^n$ is a period whose half-period brake configuration $q((T / 2^n) / 2)$ differs
from $q(0)$. -/
theorem const_or_exists_dyadic_subperiod_ne_of_periodic_isDroppedOrbit {F : X → X} {Ω : Set X}
    {q : ℝ → X} {T : ℝ} (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q) (hper : Function.Periodic q T) (hT : 0 < T) :
    ((∀ t, q t = q 0) ∧ F (q 0) = 0) ∨
      ∃ n : ℕ, Function.Periodic q (T / 2 ^ n) ∧ q ((T / 2 ^ n) / 2) ≠ q 0 := by
  by_cases hex : ∃ n : ℕ, Function.Periodic q (T / 2 ^ n) ∧ q ((T / 2 ^ n) / 2) ≠ q 0
  · exact Or.inr hex
  · push Not at hex
    have hper_dyadic : ∀ n : ℕ, Function.Periodic q (T / 2 ^ n) := fun n ↦ by
      induction n with
      | zero => simpa using hper
      | succ n ih =>
        rw [pow_succ, ← div_div]
        exact periodic_half_of_eq_zero_of_periodic_isDroppedOrbit hΩ hF hmem hq ih (hex n ih)
    have hconst : ∀ t, q t = q 0 := fun t ↦ by
      let δ : ℕ → ℝ := fun n ↦ T / 2 ^ n
      let τ : ℕ → ℝ := fun n ↦ (⌊t / δ n⌋ : ℝ) * δ n
      have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hT (by positivity)
      have hqτ : ∀ n, q (τ n) = q 0 := fun n ↦ by
        simpa [τ, δ, zero_add, zsmul_eq_mul] using (hper_dyadic n).zsmul ⌊t / δ n⌋ 0
      have hτ_tendsto : Filter.Tendsto τ Filter.atTop (𝓝 t) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (pow_two_div_tendsto_zero T)
        have hle1 : τ n ≤ t := (le_div_iff₀ (hδ_pos n)).mp (Int.floor_le (t / δ n))
        have hlt2 : t < τ n + δ n := by
          linarith [(div_lt_iff₀ (hδ_pos n)).mp (Int.lt_floor_add_one (t / δ n))]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith [hδ_pos n]⟩
      have ht1 := ((hq.isSecondOrderSolOn.differentiableAt (Set.mem_univ t)).continuousAt).tendsto
        |>.comp hτ_tendsto
      exact tendsto_nhds_unique ht1 (by simp [Function.comp_def, hqτ])
    have hF0 : F (q 0) = 0 := by
      have hd_zero : HasDerivAt (deriv q) 0 0 := by
        rw [funext hconst]; simpa [deriv_const'] using hasDerivAt_const (0 : ℝ) (0 : X)
      exact (hq.isSecondOrderSolOn.hasDerivAt_deriv (Set.mem_univ 0)).unique hd_zero
    exact Or.inl ⟨hconst, hF0⟩

/-- **Spatio-temporal symmetry propagation**: if an affine symmetry $x \mapsto L(x) + c$ preserves
$\Omega$, intertwines $F$, and maps $q(0)$ to $q(T / 2)$ along a $T$-periodic dropped orbit, then
$q(t + T / 2) = L(q(t)) + c$ for all $t \in \mathbb{R}$. -/
theorem add_half_period_eq_of_symm_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    {L : X →L[ℝ] X} {c : X} {T : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q)
    (hsymm : ∀ x ∈ Ω, L x + c ∈ Ω ∧ F (L x + c) = L (F x))
    (hper : Function.Periodic q T) (hend : L (q 0) + c = q (T / 2)) (t : ℝ) :
    q (t + T / 2) = L (q t) + c := by
  have hq₁ : IsSecondOrderSolOn F (fun s ↦ q (s + T / 2)) Set.univ := by
    simpa using isSecondOrderSolOn_add_const hq.isSecondOrderSolOn (T / 2)
  have hq₂ : IsSecondOrderSolOn F (fun s ↦ L (q s) + c) Set.univ :=
    isSecondOrderSolOn_comp_affine isOpen_univ hq.isSecondOrderSolOn L c
      fun s _ ↦ (hsymm (q s) (hmem s)).2
  have hb_half : deriv q (T / 2) = 0 :=
    isBrakeAt_iff.mp (isBrakeAt_half_period_of_periodic_isDroppedOrbit hΩ hF hmem hq hper)
  have hvel₁ : deriv (fun s ↦ q (s + T / 2)) 0 = 0 := by
    rw [deriv_comp_add_const, zero_add, hb_half]
  have hvel₂ : deriv (fun s ↦ L (q s) + c) 0 = 0 := by
    have hd : HasDerivAt (fun s ↦ L (q s) + c) (L (deriv q 0)) 0 := by
      simpa using (L.hasFDerivAt.comp_hasDerivAt 0
        (hq.isSecondOrderSolOn.hasDerivAt (Set.mem_univ 0))).add_const c
    rw [hd.deriv, isBrakeAt_iff.mp hq.isBrakeAt_zero, map_zero]
  exact congr_fun (eq_of_isSecondOrderSolOn_univ hΩ hF hq₁ hq₂
    (fun s ↦ hmem (s + T / 2)) (fun s ↦ (hsymm (q s) (hmem s)).1)
    (by simpa using hend.symm) (hvel₁.trans hvel₂.symm)) t

/-- **Quarter-period fixed-point theorem**: under the hypotheses of
`Papers.arxiv_2207_02582.add_half_period_eq_of_symm_isDroppedOrbit`, $q(T / 4)$ is fixed by
$x \mapsto L(x) + c$. -/
theorem quarter_period_fixed_of_symm_isDroppedOrbit {F : X → X} {Ω : Set X} {q : ℝ → X}
    {L : X →L[ℝ] X} {c : X} {T : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q)
    (hsymm : ∀ x ∈ Ω, L x + c ∈ Ω ∧ F (L x + c) = L (F x))
    (hper : Function.Periodic q T) (hend : L (q 0) + c = q (T / 2)) :
    L (q (T / 4)) + c = q (T / 4) := by
  have h := add_half_period_eq_of_symm_isDroppedOrbit hΩ hF hmem hq hsymm hper hend (-(T / 4))
  rw [apply_neg_eq_of_isDroppedOrbit hΩ hF hmem hq (T / 4),
    show -(T / 4) + T / 2 = T / 4 by ring] at h
  exact h.symm

end AbstractDroppedOrbitSymmetry

section UniquenessAndShuttling

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiffAt_one_neg_gravitationalGrad (G : ℝ) (m : Fin N → ℝ) :
    ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      ContDiffAt ℝ 1 (-gravitationalGrad G m) x := by
  rw [show (-gravitationalGrad G m : (Fin N → E) → Fin N → E) = newtonianGrad (G • m) from
    funext fun y ↦ neg_gravitationalGrad_eq G m y]
  exact fun _ hx ↦ (contDiffAt_newtonianGrad (G • m) hx).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)

/-- **Cauchy–Lipschitz uniqueness for gravitational $N$-body solutions**: two trajectories solving
$\ddot{q} = -\nabla_M V(q)$ on an open preconnected set $I \subseteq \mathbb{R}$ with identical
positions and velocities at $t_0 \in I$ coincide everywhere on $I$. -/
theorem IsGravitationalSolOn.eqOn_of_eq_of_deriv_eq {G : ℝ} {m : Fin N → ℝ}
    {q₁ q₂ : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hq₁ : IsGravitationalSolOn G m q₁ I) (hq₂ : IsGravitationalSolOn G m q₂ I)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (heq_pos : q₁ t₀ = q₂ t₀) (heq_vel : deriv q₁ t₀ = deriv q₂ t₀) :
    Set.EqOn q₁ q₂ I :=
  hq₁.isNewtonianSolutionOn.eqOn_of_eq_of_deriv_eq hq₂.isNewtonianSolutionOn
    hI_open hI_conn ht₀ heq_pos heq_vel

/-- Componentwise-velocity variant of
`Papers.arxiv_2207_02582.IsGravitationalSolOn.eqOn_of_eq_of_deriv_eq`. -/
theorem IsGravitationalSolOn.eqOn_of_eq_of_deriv_apply_eq {G : ℝ} {m : Fin N → ℝ}
    {q₁ q₂ : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ}
    (hq₁ : IsGravitationalSolOn G m q₁ I) (hq₂ : IsGravitationalSolOn G m q₂ I)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (heq_pos : q₁ t₀ = q₂ t₀)
    (heq_vel : ∀ a, deriv (fun s ↦ q₁ s a) t₀ = deriv (fun s ↦ q₂ s a) t₀) :
    Set.EqOn q₁ q₂ I :=
  hq₁.isNewtonianSolutionOn.eqOn_of_eq_of_deriv_apply_eq hq₂.isNewtonianSolutionOn
    hI_open hI_conn ht₀ heq_pos heq_vel

/-- **Local time-reversal symmetry of dropped gravitational solutions**: if $q$ is a gravitational
dropped solution on $(-R, R)$, then $q(-t) = q(t)$ for all $|t| < R$. -/
theorem gravitationalDroppedOn_neg_eq {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {R t : ℝ} (hq : IsGravitationalDroppedOn G m q (Set.Ioo (-R) R)) (ht : |t| < R) :
    q (-t) = q t := by
  have hsol := hq.isGravitationalSolOn
  have hneg : IsGravitationalSolOn G m (fun s ↦ q (-s)) (Set.Ioo (-R) R) :=
    (isGravitationalSolOn_neg hsol).mono fun s hs ↦
      Set.mem_ofPred_eq.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine hneg.eqOn_of_eq_of_deriv_apply_eq hsol isOpen_Ioo isPreconnected_Ioo hq.zero_mem
    (by simp) (fun a ↦ ?_) (abs_lt.mp ht)
  rw [show (fun s ↦ (fun u ↦ q (-u)) s a) = fun s ↦ (fun u ↦ q u a) (-s) from rfl,
    deriv_comp_neg (fun u ↦ q u a) 0, neg_zero, hq.deriv_zero a, neg_zero]

/-- **Global time-reversal symmetry of gravitational dropped orbits**: every global gravitational
dropped orbit $q$ is an even function of time, $q(-t) = q(t)$ for all $t \in \mathbb{R}$. -/
theorem gravitationalDroppedOrbit_neg_eq {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    (hq : IsGravitationalDroppedOrbit G m q) (t : ℝ) :
    q (-t) = q t := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  exact apply_neg_eq_of_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop t

/-- **Half-period time-reflection symmetry**: if a global gravitational dropped orbit $q$ is
periodic with period $T$, then $q(T / 2 + h) = q(T / 2 - h)$ for all $h \in \mathbb{R}$. -/
theorem gravitationalDroppedOrbit_half_period_symm {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q) (hper : Function.Periodic q T) (h : ℝ) :
    q (T / 2 + h) = q (T / 2 - h) := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  exact half_period_add_eq_sub_of_periodic_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop hper h

/-- **Half-period brake instant**: every $T$-periodic global gravitational dropped orbit comes
instantaneously to rest again at $t = T / 2$, so $\dot{q}_a(T / 2) = 0$ for every body $a$. -/
theorem gravitationalDroppedOrbit_deriv_half_period {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q) (hper : Function.Periodic q T)
    (a : Fin N) :
    deriv (fun s ↦ q s a) (T / 2) = 0 := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  have hb := isBrakeAt_half_period_of_periodic_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop hper
  rw [← hq.isGravitationalSolOn.deriv_apply (Set.mem_univ (T / 2)) a, isBrakeAt_iff.mp hb,
    Pi.zero_apply]

/-- **Period-halving criterion**: if a $T$-periodic gravitational dropped orbit satisfies
$q(T / 2) = q(0)$, then $T / 2$ is also a period of $q$. -/
theorem gravitationalDroppedOrbit_periodic_half_of_eq_zero {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T) (heq : q (T / 2) = q 0) :
    Function.Periodic q (T / 2) := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  exact periodic_half_of_eq_zero_of_periodic_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop hper heq

/-- **Distinct brake endpoints for minimal period**: if $T > 0$ is the minimal positive period of a
gravitational dropped orbit $q$, then its two brake configurations $q(T / 2)$ and $q(0)$ are
distinct. -/
theorem gravitationalDroppedOrbit_half_period_ne_of_minimal {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T) (hT : 0 < T)
    (hmin : ∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic q T') :
    q (T / 2) ≠ q 0 := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  exact ne_half_period_of_minimal_period_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop hper hT hmin

/-- **Dyadic-halving distinct brake theorem (via absence of gravitational equilibria)**: for
$G > 0$, $N \ge 2$ strictly positive masses, and any $T$-periodic gravitational dropped orbit $q$
with $T > 0$ (without assuming $T$ is minimal), repeated period halving produces a dyadic subperiod
$T / 2^n$ of $q$ whose half-period brake configuration $q((T / 2^n) / 2)$ is distinct from $q(0)$.
-/
theorem exists_dyadic_subperiod_distinct_brake_of_periodic {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {q : ℝ → Fin N → E} {T : ℝ}
    (hq : IsGravitationalDroppedOrbit G m q) (hT : 0 < T) (hper : Function.Periodic q T) :
    ∃ n : ℕ, Function.Periodic q (T / 2 ^ n) ∧ q ((T / 2 ^ n) / 2) ≠ q 0 := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  rcases const_or_exists_dyadic_subperiod_ne_of_periodic_isDroppedOrbit
      isOpen_setOf_isCollisionFree (contDiffAt_one_neg_gravitationalGrad G m)
      hcf hdrop hper hT with ⟨_, hcrit⟩ | hex
  · exact absurd (neg_eq_zero.mp hcrit) (gravitationalGrad_ne_zero hG.ne' hN hm (hcf 0))
  · exact hex

end UniquenessAndShuttling

/-! ### Spatial isometries and mass-permutation symmetries -/

section EuclidPermAct

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Combined action of a spatial Euclidean affine isometry $R : E \simeq_{\mathrm{ai}} E$ and a
body permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, N)$ on an $N$-body configuration
$q : \mathrm{Fin}\, N \to E$, sending particle index $a$ to $R(q(\sigma^{-1}(a)))$. -/
def euclidPermAct (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N)) (q : Fin N → E) : Fin N → E :=
  fun a ↦ R (q (σ.symm a))

lemma euclidPermAct_def (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N)) (q : Fin N → E) :
    euclidPermAct R σ q = fun a ↦ R (q (σ.symm a)) := by rfl

@[simp, grind =]
lemma euclidPermAct_apply (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N)) (q : Fin N → E)
    (a : Fin N) :
    euclidPermAct R σ q a = R (q (σ.symm a)) := by rfl

@[simp, grind =]
lemma euclidPermAct_one (q : Fin N → E) :
    euclidPermAct (1 : E ≃ᵃⁱ[ℝ] E) (1 : Equiv.Perm (Fin N)) q = q := by rfl

@[simp]
lemma euclidPermAct_refl_one (q : Fin N → E) :
    euclidPermAct (AffineIsometryEquiv.refl ℝ E) (1 : Equiv.Perm (Fin N)) q = q := by rfl

/-- Multiplicative group-action law for `Papers.arxiv_2207_02582.euclidPermAct`. -/
theorem euclidPermAct_mul (R₁ R₂ : E ≃ᵃⁱ[ℝ] E) (σ₁ σ₂ : Equiv.Perm (Fin N))
    (q : Fin N → E) :
    euclidPermAct (R₁ * R₂) (σ₁ * σ₂) q = euclidPermAct R₁ σ₁ (euclidPermAct R₂ σ₂ q) := by rfl

/-- Composition law for `Papers.arxiv_2207_02582.euclidPermAct` in terms of
`AffineIsometryEquiv.trans`. -/
theorem euclidPermAct_trans (R₁ R₂ : E ≃ᵃⁱ[ℝ] E) (σ₁ σ₂ : Equiv.Perm (Fin N))
    (q : Fin N → E) :
    euclidPermAct (R₁.trans R₂) (σ₂ * σ₁) q = euclidPermAct R₂ σ₂ (euclidPermAct R₁ σ₁ q) := by
  rfl

@[simp, grind =]
lemma euclidPermAct_inv_apply (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N)) (q : Fin N → E) :
    euclidPermAct R⁻¹ σ⁻¹ (euclidPermAct R σ q) = q := by
  rw [← euclidPermAct_mul, inv_mul_cancel, inv_mul_cancel, euclidPermAct_one]

@[simp, grind =]
lemma euclidPermAct_apply_inv (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N)) (q : Fin N → E) :
    euclidPermAct R σ (euclidPermAct R⁻¹ σ⁻¹ q) = q := by
  rw [← euclidPermAct_mul, mul_inv_cancel, mul_inv_cancel, euclidPermAct_one]

/-- Injectivity of `Papers.arxiv_2207_02582.euclidPermAct R σ` on configurations. -/
theorem euclidPermAct_injective (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N)) :
    Function.Injective (euclidPermAct R σ) :=
  Function.LeftInverse.injective (euclidPermAct_inv_apply R σ)

/-- `Papers.arxiv_2207_02582.euclidPermAct` preserves collision-free configurations. -/
@[grind =]
theorem isCollisionFree_euclidPermAct_iff (R : E ≃ᵃⁱ[ℝ] E) (σ : Equiv.Perm (Fin N))
    {q : Fin N → E} :
    IsCollisionFree (euclidPermAct R σ q) ↔ IsCollisionFree q := by
  simp only [isCollisionFree_iff, euclidPermAct_apply, ne_eq, R.map_eq_iff]
  exact ⟨fun h a b hab ↦ by simpa using h (σ a) (σ b) (σ.injective.ne hab),
    fun h a b hab ↦ h (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab)⟩

/-- Equivariance of `Papers.arxiv_2207_02582.gravitationalGrad` under
`Papers.arxiv_2207_02582.euclidPermAct` for any
mass-preserving permutation $m \circ \sigma^{-1} = m$. -/
theorem gravitationalGrad_euclidPermAct (R : E ≃ᵃⁱ[ℝ] E) {σ : Equiv.Perm (Fin N)}
    {G : ℝ} {m : Fin N → ℝ} (hσ : m ∘ σ.symm = m) (q : Fin N → E) :
    gravitationalGrad G m (euclidPermAct R σ q) =
      fun a ↦ R.linearIsometryEquiv (gravitationalGrad G m q (σ.symm a)) := by
  have hdecomp : euclidPermAct R σ q =
      fun a ↦ (R.linearIsometryEquiv.toLinearIsometry ∘ (q ∘ σ.symm)) a + R 0 := by
    ext a
    simpa [vadd_eq_add] using R.map_vadd (0 : E) (q (σ.symm a))
  rw [hdecomp, gravitationalGrad_add_const, gravitationalGrad_comp_linearIsometry,
    gravitationalGrad_comp_perm hσ]
  rfl

/-- **Spatial-isometry $\times$ permutation invariance of
`Papers.arxiv_2207_02582.IsGravitationalSolOn`**: for any
affine isometry $R : E \simeq_{\mathrm{ai}} E$ and permutation $\sigma \in
\mathrm{Perm}(\mathrm{Fin}\, N)$ preserving the mass vector ($m \circ \sigma^{-1} = m$),
$t \mapsto \mathrm{euclidPermAct}\, R\, \sigma\, (q(t))$ solves $\ddot{q} = -\nabla_M V(q)$ on $I$
if and only if $q$ does. -/
theorem isGravitationalSolOn_euclidPermAct_iff (R : E ≃ᵃⁱ[ℝ] E) {σ : Equiv.Perm (Fin N)}
    {G : ℝ} {m : Fin N → ℝ} (hσ : m ∘ σ.symm = m) {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G m (fun t ↦ euclidPermAct R σ (q t)) I ↔
      IsGravitationalSolOn G m q I := by
  rw [show (fun t ↦ euclidPermAct R σ (q t)) = fun t a ↦ R ((q t ∘ σ.symm) a) from rfl,
    isGravitationalSolOn_comp_affineIsometryEquiv_iff R, isGravitationalSolOn_comp_perm_iff hσ]

/-- **Equal-mass spatial-isometry $\times$ permutation invariance**: when all $N$ bodies share the
same mass $m_0$, every spatial affine isometry $R$ and arbitrary body permutation $\sigma$ preserve
solutions of $\ddot{q} = -\nabla_M V(q)$. -/
theorem isGravitationalSolOn_euclidPermAct_const_mass_iff (R : E ≃ᵃⁱ[ℝ] E)
    (σ : Equiv.Perm (Fin N)) (G m₀ : ℝ) {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G (fun _ ↦ m₀) (fun t ↦ euclidPermAct R σ (q t)) I ↔
      IsGravitationalSolOn G (fun _ ↦ m₀) q I :=
  isGravitationalSolOn_euclidPermAct_iff R rfl

end EuclidPermAct

/-! ### Shape-space distinctness and resolution of Gofen's first paradox -/

section ShapeSpaceDistinctness

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- **No oriented congruence between distinct brake endpoints**: on an oriented two-dimensional
Euclidean plane $(E, o)$ with $N \ge 2$, if $q$ is a $T$-periodic global gravitational dropped
orbit satisfying $q(T / 2) \ne q(0)$, then $q(0)$ and $q(T / 2)$ are not oriented congruent (any
orientation-preserving congruence taking $q(0)$ to $q(T / 2)$ would fix $q(T / 4)$ and force a
total collision at $t = T / 4$). -/
theorem not_orientedCongruent_half_period_of_gravitationalDroppedOrbit (hN : 2 ≤ N)
    (o : Orientation ℝ E (Fin 2)) {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {T : ℝ}
    (hq : IsGravitationalDroppedOrbit G m q) (hper : Function.Periodic q T)
    (hne : q (T / 2) ≠ q 0) :
    ¬ OrientedCongruent o (q 0) (q (T / 2)) := by
  intro hcong
  obtain ⟨θ, v, hθv⟩ := orientedCongruent_iff.mp hcong
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  let rotCLM : E →L[ℝ] E := (o.rotation θ).toContinuousLinearEquiv.toContinuousLinearMap
  let L : (Fin N → E) →L[ℝ] (Fin N → E) :=
    ContinuousLinearMap.pi fun a ↦ rotCLM.comp (ContinuousLinearMap.proj a)
  let c : Fin N → E := fun _ ↦ v
  have hLc : ∀ x : Fin N → E, L x + c = fun a ↦ o.rotation θ (x a) + v := fun _ ↦ rfl
  have hsymm : ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      L x + c ∈ {y : Fin N → E | IsCollisionFree y} ∧
        (-gravitationalGrad G m) (L x + c) = L ((-gravitationalGrad G m) x) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change IsCollisionFree (fun a ↦ (o.rotation θ).toLinearIsometry (x a) + v)
      rwa [isCollisionFree_add_const_iff,
        show (fun a ↦ (o.rotation θ).toLinearIsometry (x a)) =
          (o.rotation θ).toLinearIsometry ∘ x from rfl,
        isCollisionFree_comp_linearIsometry_iff]
    · ext a
      change -gravitationalGrad G m (fun b ↦ (o.rotation θ).toLinearIsometry (x b) + v) a =
        o.rotation θ (-gravitationalGrad G m x a)
      rw [gravitationalGrad_add_const,
        show (fun b ↦ (o.rotation θ).toLinearIsometry (x b)) =
          (o.rotation θ).toLinearIsometry ∘ x from rfl,
        gravitationalGrad_comp_linearIsometry, Function.comp_apply, map_neg]
      rfl
  have hend : L (q 0) + c = q (T / 2) := funext fun a ↦ (hθv a).symm
  have hfix := quarter_period_fixed_of_symm_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop hsymm hper hend
  have hfix_pt : ∀ a : Fin N, o.rotation θ (q (T / 4) a) + v = q (T / 4) a :=
    fun a ↦ congr_fun hfix a
  by_cases hθ : θ = 0
  · subst hθ
    have ha₀ := hfix_pt ⟨0, by omega⟩
    simp only [o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq] at ha₀ hθv
    have hv : v = 0 := add_eq_left.mp ha₀
    exact hne (funext fun a ↦ by rw [hθv a, hv, add_zero])
  · exact not_isCollisionFree_of_forall_rotation_add_eq_self hN hθ hfix_pt (hcf (T / 4))

/-- **Shape-space distinctness theorem**: on an oriented two-dimensional Euclidean plane $(E, o)$
with $N \ge 2$, if $q$ is a $T$-periodic global gravitational dropped orbit with $q(T / 2) \ne
q(0)$, then its two brake configurations project to distinct shapes in `Dynamics.ShapeSpace o N`.
-/
theorem toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit (hN : 2 ≤ N)
    (o : Orientation ℝ E (Fin 2)) {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {T : ℝ}
    (hq : IsGravitationalDroppedOrbit G m q) (hper : Function.Periodic q T)
    (hne : q (T / 2) ≠ q 0) :
    toShapeSpace o (q 0) ≠ toShapeSpace o (q (T / 2)) := by
  rw [ne_eq, toShapeSpace_eq_iff]
  exact not_orientedCongruent_half_period_of_gravitationalDroppedOrbit hN o hq hper hne

/-- **Minimal-period shape-space distinctness**: if $T > 0$ is the minimal positive period of a
planar gravitational dropped orbit $q$ ($N \ge 2$), then $q(0)$ and $q(T / 2)$ represent distinct
points in `Dynamics.ShapeSpace o N`. -/
theorem toShapeSpace_ne_half_period_of_minimal_period (hN : 2 ≤ N)
    (o : Orientation ℝ E (Fin 2)) {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {T : ℝ}
    (hq : IsGravitationalDroppedOrbit G m q) (hper : Function.Periodic q T) (hT : 0 < T)
    (hmin : ∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic q T') :
    toShapeSpace o (q 0) ≠ toShapeSpace o (q (T / 2)) :=
  toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit hN o hq hper
    (gravitationalDroppedOrbit_half_period_ne_of_minimal hq hper hT hmin)

/-- **Dyadic-subperiod shape-space distinctness**: for $G > 0$, $N \ge 2$ strictly positive masses,
and any $T$-periodic planar gravitational dropped orbit with $T > 0$, some dyadic subperiod
$T / 2^n$ is a period of $q$ whose two brake shapes `toShapeSpace o (q 0)` and
`toShapeSpace o (q ((T / 2 ^ n) / 2))` are distinct. -/
theorem exists_dyadic_subperiod_toShapeSpace_ne_of_periodic {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    (o : Orientation ℝ E (Fin 2)) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a)
    {q : ℝ → Fin N → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q) (hT : 0 < T)
    (hper : Function.Periodic q T) :
    ∃ n : ℕ, Function.Periodic q (T / 2 ^ n) ∧
      toShapeSpace o (q 0) ≠ toShapeSpace o (q ((T / 2 ^ n) / 2)) := by
  obtain ⟨n, hper_n, hne_n⟩ :=
    exists_dyadic_subperiod_distinct_brake_of_periodic hG hN hm hq hT hper
  exact ⟨n, hper_n, toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit hN o hq hper_n hne_n⟩

end ShapeSpaceDistinctness

section GofenParadoxResolution

section UnlabelledRotCongruence

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- Two planar $N$-body configurations $q_1, q_2 : \mathrm{Fin}\, N \to E$ are unlabelled
rotationally congruent if there exist a body permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, N)$, an oriented rotation angle
$\theta \in \mathrm{Real.Angle}$, and a translation vector $v \in E$ such that
$q_2(a) = R_\theta(q_1(\sigma^{-1}(a))) + v$ for every body $a$. -/
def UnlabelledRotCongruent (o : Orientation ℝ E (Fin 2)) (q₁ q₂ : Fin N → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (θ : Real.Angle) (v : E),
    ∀ a, q₂ a = o.rotation θ (q₁ (σ.symm a)) + v

lemma unlabelledRotCongruent_def (o : Orientation ℝ E (Fin 2)) (q₁ q₂ : Fin N → E) :
    UnlabelledRotCongruent o q₁ q₂ =
      ∃ (σ : Equiv.Perm (Fin N)) (θ : Real.Angle) (v : E),
        ∀ a, q₂ a = o.rotation θ (q₁ (σ.symm a)) + v := by rfl

@[simp, grind =]
lemma unlabelledRotCongruent_iff {o : Orientation ℝ E (Fin 2)} {q₁ q₂ : Fin N → E} :
    UnlabelledRotCongruent o q₁ q₂ ↔
      ∃ (σ : Equiv.Perm (Fin N)) (θ : Real.Angle) (v : E),
        ∀ a, q₂ a = o.rotation θ (q₁ (σ.symm a)) + v := by rfl

/-- Every oriented congruence between labelled configurations is in particular an unlabelled
rotational congruence (via the identity permutation). -/
lemma UnlabelledRotCongruent.of_orientedCongruent {o : Orientation ℝ E (Fin 2)}
    {q₁ q₂ : Fin N → E} (h : OrientedCongruent o q₁ q₂) :
    UnlabelledRotCongruent o q₁ q₂ :=
  let ⟨θ, v, h⟩ := orientedCongruent_iff.mp h; ⟨Equiv.refl (Fin N), θ, v, h⟩

/-- Reflexivity of `Papers.arxiv_2207_02582.UnlabelledRotCongruent`. -/
lemma UnlabelledRotCongruent.refl (o : Orientation ℝ E (Fin 2)) (q : Fin N → E) :
    UnlabelledRotCongruent o q q :=
  UnlabelledRotCongruent.of_orientedCongruent (OrientedCongruent.refl o q)

/-- Symmetry of `Papers.arxiv_2207_02582.UnlabelledRotCongruent`. -/
lemma UnlabelledRotCongruent.symm {o : Orientation ℝ E (Fin 2)} {q₁ q₂ : Fin N → E}
    (h : UnlabelledRotCongruent o q₁ q₂) : UnlabelledRotCongruent o q₂ q₁ := by
  rcases h with ⟨σ, θ, v, h⟩
  refine ⟨σ⁻¹, -θ, -o.rotation (-θ) v, fun a ↦ ?_⟩
  have ha : o.rotation (-θ) (q₂ (σ a)) = q₁ a + o.rotation (-θ) v := by
    rw [h (σ a), σ.symm_apply_apply, map_add, o.rotation_rotation, neg_add_cancel,
      o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq]
  calc q₁ a = (q₁ a + o.rotation (-θ) v) + -o.rotation (-θ) v := by abel
    _ = o.rotation (-θ) (q₂ ((σ⁻¹).symm a)) + -o.rotation (-θ) v := by rw [← ha]; rfl

/-- Transitivity of `Papers.arxiv_2207_02582.UnlabelledRotCongruent`. -/
lemma UnlabelledRotCongruent.trans {o : Orientation ℝ E (Fin 2)} {q₁ q₂ q₃ : Fin N → E}
    (h₁₂ : UnlabelledRotCongruent o q₁ q₂) (h₂₃ : UnlabelledRotCongruent o q₂ q₃) :
    UnlabelledRotCongruent o q₁ q₃ := by
  rcases h₁₂ with ⟨σ₁, θ₁, v₁, h₁₂⟩; rcases h₂₃ with ⟨σ₂, θ₂, v₂, h₂₃⟩
  refine ⟨σ₂ * σ₁, θ₂ + θ₁, o.rotation θ₂ v₁ + v₂, fun a ↦ ?_⟩
  rw [h₂₃ a, h₁₂ (σ₂.symm a), map_add, o.rotation_rotation, add_assoc]; rfl

end UnlabelledRotCongruence

private lemma exists_third_index_fin_three {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

section EulerMidpoint

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- A three-body configuration $q : \mathrm{Fin}\, 3 \to F$ is an **Euler midpoint configuration**
for the pair $(i, j)$ if the remaining body $k \notin \{i, j\}$ sits at the midpoint
$\frac{1}{2}(q_i + q_j)$. -/
def IsEulerMidpointFor (i j : Fin 3) (q : Fin 3 → F) : Prop :=
  ∀ k : Fin 3, k ≠ i → k ≠ j → q k = (1 / 2 : ℝ) • (q i + q j)

lemma isEulerMidpointFor_def (i j : Fin 3) (q : Fin 3 → F) :
    IsEulerMidpointFor i j q =
      ∀ k : Fin 3, k ≠ i → k ≠ j → q k = (1 / 2 : ℝ) • (q i + q j) := by rfl

@[simp, grind =]
lemma isEulerMidpointFor_iff {i j : Fin 3} {q : Fin 3 → F} :
    IsEulerMidpointFor i j q ↔
      ∀ k : Fin 3, k ≠ i → k ≠ j → q k = (1 / 2 : ℝ) • (q i + q j) := by rfl

/-- Symmetry of `Papers.arxiv_2207_02582.IsEulerMidpointFor` in the interchanged body indices
$(i, j)$. -/
lemma IsEulerMidpointFor.symm {i j : Fin 3} {q : Fin 3 → F} (h : IsEulerMidpointFor i j q) :
    IsEulerMidpointFor j i q := fun k hkj hki ↦ by
  rw [add_comm]
  exact h k hki hkj

lemma isEulerMidpointFor_comm {i j : Fin 3} {q : Fin 3 → F} :
    IsEulerMidpointFor i j q ↔ IsEulerMidpointFor j i q :=
  ⟨IsEulerMidpointFor.symm, IsEulerMidpointFor.symm⟩

/-- **Fixed-point characterization of point inversion about $p_0$ composed with a transposition**:
for $i \ne j$ in $\mathrm{Fin}\, 3$, the configuration $q$ is fixed by
$a \mapsto 2 p_0 - q(\sigma_{ij}(a))$ if and only if the third body $k \notin \{i, j\}$ lies at
$p_0$ and forms the midpoint $\frac{1}{2}(q_i + q_j)$ of bodies $i$ and $j$. -/
theorem forall_two_smul_sub_swap_eq_iff {i j : Fin 3} (hij : i ≠ j) (p₀ : F) {q : Fin 3 → F} :
    (∀ a : Fin 3, (2 : ℝ) • p₀ - q ((Equiv.swap i j) a) = q a) ↔
      (∀ k : Fin 3, k ≠ i → k ≠ j → q k = p₀) ∧ IsEulerMidpointFor i j q := by
  constructor
  · intro h
    have hk_eq : ∀ k : Fin 3, k ≠ i → k ≠ j → q k = p₀ := by
      intro k hki hkj
      have hk := h k
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj] at hk
      have h2 : (2 : ℝ) • (q k - p₀) = 0 := by
        calc (2 : ℝ) • (q k - p₀)
            = q k - ((2 : ℝ) • p₀ - q k) := by module
          _ = q k - q k := by rw [hk]
          _ = 0 := sub_self _
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hi := h i
    rw [Equiv.swap_apply_left] at hi
    have hp₀ : p₀ = (1 / 2 : ℝ) • (q i + q j) := by
      calc p₀ = (1 / 2 : ℝ) • ((2 : ℝ) • p₀) := by module
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • p₀ - q j + q j) := by rw [sub_add_cancel]
        _ = (1 / 2 : ℝ) • (q i + q j) := by rw [hi]
    exact ⟨hk_eq, fun k hki hkj ↦ (hk_eq k hki hkj).trans hp₀⟩
  · rintro ⟨hk_eq, heuler⟩
    obtain ⟨k₀, hk₀i, hk₀j⟩ := exists_third_index_fin_three hij
    have hp₀ : p₀ = (1 / 2 : ℝ) • (q i + q j) :=
      (hk_eq k₀ hk₀i hk₀j).symm.trans (heuler k₀ hk₀i hk₀j)
    have h2p₀ : (2 : ℝ) • p₀ = q i + q j := by rw [hp₀]; module
    intro a
    by_cases hai : a = i
    · subst hai; rw [Equiv.swap_apply_left, h2p₀, add_sub_cancel_right]
    · by_cases haj : a = j
      · subst haj; rw [Equiv.swap_apply_right, h2p₀, add_sub_cancel_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj, hk_eq a hai haj]; module

/-- **Origin-centered Euler midpoint fixed-point characterization**: for $i \ne j$ in
$\mathrm{Fin}\, 3$, $-q(\sigma_{ij}(a)) = q(a)$ holds for all $a$ if and only if the non-swapped
body sits at $0$ and $q$ is an Euler midpoint configuration for $(i, j)$. -/
theorem forall_neg_swap_eq_iff {i j : Fin 3} (hij : i ≠ j) {q : Fin 3 → F} :
    (∀ a : Fin 3, -q ((Equiv.swap i j) a) = q a) ↔
      (∀ k : Fin 3, k ≠ i → k ≠ j → q k = 0) ∧ IsEulerMidpointFor i j q := by
  simpa using forall_two_smul_sub_swap_eq_iff hij (0 : F) (q := q)

end EulerMidpoint

section LabelledVsUnlabelled

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- Applying central inversion $x \mapsto -x$ together with any body transposition $\sigma_{ij}$
always produces an **unlabelled** rotationally congruent configuration (via $\sigma = \sigma_{ij}$,
$\theta = \pi$, and $v = 0$). -/
theorem unlabelledRotCongruent_neg_comp_swap (o : Orientation ℝ E (Fin 2)) (i j : Fin N)
    (q : Fin N → E) :
    UnlabelledRotCongruent o q (fun a ↦ -q ((Equiv.swap i j) a)) :=
  ⟨Equiv.swap i j, Real.pi, 0, fun a ↦ by simp⟩

/-- **Labelled vs. unlabelled congruence criterion**: for $i \ne j$ in $\mathrm{Fin}\, 3$ and any
collision-free planar triangle $q$, the central-inverted transposed configuration
$a \mapsto -q(\sigma_{ij}(a))$ is **labelled** oriented congruent to $q$ (i.e., defines the same
point in `Dynamics.ShapeSpace`) if and only if $q$ is a collinear Euler midpoint configuration for
$(i, j)$. In particular, every non-Euler collision-free triangle maps to a strictly distinct point
of `Dynamics.ShapeSpace` under $-(\cdot) \circ \sigma_{ij}$. -/
theorem orientedCongruent_neg_comp_swap_iff {o : Orientation ℝ E (Fin 2)} {i j : Fin 3}
    (hij : i ≠ j) {q : Fin 3 → E} (hq : IsCollisionFree q) :
    OrientedCongruent o q (fun a ↦ -q ((Equiv.swap i j) a)) ↔ IsEulerMidpointFor i j q := by
  rw [orientedCongruent_iff]
  constructor
  · rintro ⟨θ, v, h⟩
    have hi := h i; rw [Equiv.swap_apply_left] at hi
    have hj := h j; rw [Equiv.swap_apply_right] at hj
    have hrot : o.rotation θ (q i - q j) = q i - q j := by
      rw [map_sub]
      calc o.rotation θ (q i) - o.rotation θ (q j)
          = (o.rotation θ (q i) + v) - (o.rotation θ (q j) + v) := by abel
        _ = -q j - -q i := by rw [← hi, ← hj]
        _ = q i - q j := by abel
    have hθ : θ = 0 := (o.rotation_eq_self_iff_angle_eq_zero (hq.sub_ne_zero hij) θ).mp hrot
    subst hθ
    simp only [o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq] at hi h
    have hv : v = -(q i + q j) := by
      calc v = (q i + v) - q i := by abel
        _ = -q j - q i := by rw [← hi]
        _ = -(q i + q j) := by abel
    intro k hki hkj
    have hk := h k; rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hv] at hk
    have h2 : (2 : ℝ) • q k = q i + q j := by
      calc (2 : ℝ) • q k = q k - -q k := by module
        _ = q k - (q k + -(q i + q j)) := by rw [hk]
        _ = q i + q j := by abel
    calc q k = (1 / 2 : ℝ) • ((2 : ℝ) • q k) := by module
      _ = (1 / 2 : ℝ) • (q i + q j) := by rw [h2]
  · intro heuler
    refine ⟨0, -(q i + q j), fun a ↦ ?_⟩
    simp only [o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq]
    by_cases hai : a = i
    · subst hai; rw [Equiv.swap_apply_left]; abel
    · by_cases haj : a = j
      · subst haj; rw [Equiv.swap_apply_right]; abel
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj, heuler a hai haj]; module

end LabelledVsUnlabelled

section EulerMidpointExclusions

private lemma add_third_eq_sum_fin_three {F : Type*} [AddCommGroup F] {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (q : Fin 3 → F) :
    q i + q j + q k = q 0 + q 1 + q 2 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hki | exact absurd rfl hkj
    | abel

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Every non-collinear (affinely independent) three-body triangle $q_0 : \mathrm{Fin}\, 3 \to F$
is excluded from being an Euler midpoint configuration for any pair $i \ne j$. -/
theorem not_isEulerMidpointFor_of_affineIndependent {i j : Fin 3} (hij : i ≠ j)
    {q₀ : Fin 3 → F} (hq₀ : AffineIndependent ℝ q₀) :
    ¬ IsEulerMidpointFor i j q₀ := by
  intro heuler
  obtain ⟨k, hki, hkj⟩ := exists_third_index_fin_three hij
  have hk := isEulerMidpointFor_iff.mp heuler k hki hkj
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ q₀ k).mp hq₀
  rw [Fintype.linearIndependent_iff] at hlin
  have hsum_eq : ∑ a : {x : Fin 3 // x ≠ k}, (1 : ℝ) • (q₀ a.1 -ᵥ q₀ k) =
      (q₀ 0 + q₀ 1 + q₀ 2) - (3 : ℝ) • q₀ k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp only [one_smul, vsub_eq_sub]; module
    · have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) =
          {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp only [one_smul, vsub_eq_sub]; module
    · have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 2}) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp only [one_smul, vsub_eq_sub]; module
  have hrel : ∑ a : {x : Fin 3 // x ≠ k}, (1 : ℝ) • (q₀ a.1 -ᵥ q₀ k) = 0 := by
    rw [hsum_eq, ← add_third_eq_sum_fin_three hij hki hkj q₀, hk]; module
  exact one_ne_zero (hlin (fun _ ↦ (1 : ℝ)) hrel ⟨i, hki.symm⟩)

/-- Every origin-centered three-body configuration ($q_0(0) + q_0(1) + q_0(2) = 0$) that is not
fixed by central inversion composed with $\sigma_{ij}$ satisfies `¬ IsEulerMidpointFor i j q₀`. -/
theorem not_isEulerMidpointFor_of_sum_eq_zero_of_neg_swap_ne {i j : Fin 3} (hij : i ≠ j)
    {q₀ : Fin 3 → F} (hsum : q₀ 0 + q₀ 1 + q₀ 2 = 0)
    (hne : (fun a ↦ -q₀ ((Equiv.swap i j) a)) ≠ q₀) :
    ¬ IsEulerMidpointFor i j q₀ := by
  intro heuler
  refine hne (funext ((forall_neg_swap_eq_iff hij).mpr ⟨fun k hki hkj ↦ ?_, heuler⟩))
  have hk := isEulerMidpointFor_iff.mp heuler k hki hkj
  have hperm_sum : q₀ i + q₀ j + q₀ k = 0 :=
    (add_third_eq_sum_fin_three hij hki hkj q₀).trans hsum
  have h3 : (3 : ℝ) • q₀ k = 0 := by
    calc (3 : ℝ) • q₀ k
        = (2 : ℝ) • ((1 / 2 : ℝ) • (q₀ i + q₀ j)) + q₀ k := by rw [← hk]; module
      _ = q₀ i + q₀ j + q₀ k := by module
      _ = 0 := hperm_sum
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

end EulerMidpointExclusions

section PlanarParadox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- **Resolution of Gofen's first paradox**: for $i \ne j$ in $\mathrm{Fin}\, 3$ and any
collision-free planar triangle $q_0 : \mathrm{Fin}\, 3 \to E$ that is not an Euler midpoint
configuration for $(i, j)$, applying a $180^\circ$ planar rotation composed with the transposition
$\sigma_{ij}$ produces a configuration $q_1(a) = R_\pi(q_0(\sigma_{ij}(a)))$ that is **unlabelled**
rotationally congruent to $q_0$ yet projects to a **strictly distinct** labelled shape in
`Dynamics.ShapeSpace o 3`. -/
theorem labelled_shape_ne_and_unlabelled_congruent_of_neg_swap (o : Orientation ℝ E (Fin 2))
    {i j : Fin 3} (hij : i ≠ j) {q₀ : Fin 3 → E} (hq₀ : IsCollisionFree q₀)
    (hnot : ¬ IsEulerMidpointFor i j q₀) :
    UnlabelledRotCongruent o q₀ (fun a ↦ o.rotation Real.pi (q₀ ((Equiv.swap i j) a))) ∧
      toShapeSpace o q₀ ≠
        toShapeSpace o (fun a ↦ o.rotation Real.pi (q₀ ((Equiv.swap i j) a))) := by
  have hpi : (fun a ↦ o.rotation Real.pi (q₀ ((Equiv.swap i j) a))) =
      fun a ↦ -q₀ ((Equiv.swap i j) a) :=
    funext fun a ↦ o.rotation_pi_apply (q₀ ((Equiv.swap i j) a))
  rw [hpi]
  refine ⟨unlabelledRotCongruent_neg_comp_swap o i j q₀, ?_⟩
  rw [ne_eq, toShapeSpace_eq_iff, orientedCongruent_neg_comp_swap_iff hij hq₀]
  exact hnot

/-- **Dynamical resolution of Gofen's $180^\circ$-rotation paradox**: if a $T$-periodic planar
three-body gravitational dropped orbit $q$ with $q(T / 2) \ne q(0)$ has its half-period brake
triangle related to $q(0)$ by $q(T / 2)_a = R_\pi(q(0)_{\sigma_{ij}(a)})$ ($i \ne j$), then $q(0)$
and $q(T / 2)$ are unlabelled rotationally congruent, determine distinct labelled shapes in
`Dynamics.ShapeSpace o 3`, and $q(0)$ cannot be an Euler midpoint configuration for $(i, j)$. -/
theorem gravitational_unlabelled_congruent_and_toShapeSpace_ne_of_neg_swap
    (o : Orientation ℝ E (Fin 2)) {i j : Fin 3} (hij : i ≠ j) {G : ℝ} {m : Fin 3 → ℝ}
    {q : ℝ → Fin 3 → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T) (hne : q (T / 2) ≠ q 0)
    (hend : ∀ a, o.rotation Real.pi (q 0 ((Equiv.swap i j) a)) = q (T / 2) a) :
    UnlabelledRotCongruent o (q 0) (q (T / 2)) ∧
      toShapeSpace o (q 0) ≠ toShapeSpace o (q (T / 2)) ∧
      ¬ IsEulerMidpointFor i j (q 0) := by
  have hshape_ne :=
    toShapeSpace_ne_half_period_of_gravitationalDroppedOrbit (by decide) o hq hper hne
  have hq_end : q (T / 2) = fun a ↦ -q 0 ((Equiv.swap i j) a) :=
    funext fun a ↦ (hend a).symm.trans (o.rotation_pi_apply (q 0 ((Equiv.swap i j) a)))
  have hcf₀ : IsCollisionFree (q 0) := hq.isGravitationalSolOn.isCollisionFree (Set.mem_univ 0)
  refine ⟨hq_end ▸ unlabelledRotCongruent_neg_comp_swap o i j (q 0), hshape_ne, fun heuler ↦ ?_⟩
  apply hshape_ne
  rw [hq_end, toShapeSpace_eq_iff, orientedCongruent_neg_comp_swap_iff hij hcf₀]
  exact heuler

end PlanarParadox

end GofenParadoxResolution

/-! ### Mystery Two: spatio-temporal symmetry, quarter-period fixed points, and syzygies -/

section SpatioTemporalSymmetry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Spatio-temporal symmetry propagation**: if $R : E \simeq_{\mathrm{ai}} E$ and
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, N)$ with $m \circ \sigma^{-1} = m$ map the initial brake
configuration $q(0)$ of a $T$-periodic gravitational dropped orbit to its half-period brake
configuration $q(T / 2)$, then $q(t + T / 2) = \mathrm{euclidPermAct}\, R\, \sigma\, (q(t))$ holds
for all $t \in \mathbb{R}$. -/
theorem gravitational_add_half_period_eq_euclidPermAct (R : E ≃ᵃⁱ[ℝ] E)
    {σ : Equiv.Perm (Fin N)} {G : ℝ} {m : Fin N → ℝ} (hσ : m ∘ σ.symm = m)
    {q : ℝ → Fin N → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T) (hend : euclidPermAct R σ (q 0) = q (T / 2)) (t : ℝ) :
    q (t + T / 2) = euclidPermAct R σ (q t) := by
  have ⟨hcf, hdrop⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  let linCLM : E →L[ℝ] E := R.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  let L : (Fin N → E) →L[ℝ] (Fin N → E) :=
    ContinuousLinearMap.pi fun a ↦ linCLM.comp (ContinuousLinearMap.proj (σ.symm a))
  let c : Fin N → E := fun _ ↦ R 0
  have hLc : ∀ x : Fin N → E, L x + c = euclidPermAct R σ x := fun x ↦ funext fun a ↦ by
    simpa [L, c, linCLM, vadd_eq_add] using (R.map_vadd (0 : E) (x (σ.symm a))).symm
  have hsymm : ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      L x + c ∈ {y : Fin N → E | IsCollisionFree y} ∧
        (-gravitationalGrad G m) (L x + c) = L ((-gravitationalGrad G m) x) := by
    intro x hx
    rw [hLc x]
    refine ⟨(isCollisionFree_euclidPermAct_iff R σ).mpr hx, ?_⟩
    ext a
    change -gravitationalGrad G m (euclidPermAct R σ x) a =
      R.linearIsometryEquiv (-gravitationalGrad G m x (σ.symm a))
    rw [gravitationalGrad_euclidPermAct R hσ x, map_neg]
  rw [← hLc (q t)]
  exact add_half_period_eq_of_symm_isDroppedOrbit isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hcf hdrop hsymm hper
    ((hLc (q 0)).trans hend) t

/-- **Quarter-period fixed-point theorem**: under the hypotheses of
`Papers.arxiv_2207_02582.gravitational_add_half_period_eq_euclidPermAct`, the midway configuration
$q(T / 4)$ at
the quarter period is a fixed point of $\mathrm{euclidPermAct}\, R\, \sigma$. -/
theorem gravitational_quarter_period_fixed_euclidPermAct (R : E ≃ᵃⁱ[ℝ] E)
    {σ : Equiv.Perm (Fin N)} {G : ℝ} {m : Fin N → ℝ} (hσ : m ∘ σ.symm = m)
    {q : ℝ → Fin N → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T) (hend : euclidPermAct R σ (q 0) = q (T / 2)) :
    q (T / 4) = euclidPermAct R σ (q (T / 4)) := by
  have h := gravitational_add_half_period_eq_euclidPermAct R hσ hq hper hend (-(T / 4))
  rwa [show -(T / 4) + T / 2 = T / 4 by ring, gravitationalDroppedOrbit_neg_eq hq (T / 4)] at h

end SpatioTemporalSymmetry

section ReflectionSyzygy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bundled affine isometric equivalence `E ≃ᵃⁱ[ℝ] E` given by orthogonal reflection across the
affine subspace $p_0 + K$ (`Dynamics.affineSubspaceReflection K p₀`). -/
noncomputable def affineSubspaceReflectionEquiv (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (p₀ : E) : E ≃ᵃⁱ[ℝ] E :=
  AffineIsometryEquiv.mk' (affineSubspaceReflection K p₀) K.reflection p₀ fun x ↦ by
    simp [affineSubspaceReflection_def, vsub_eq_sub, vadd_eq_add]

@[simp, grind =]
lemma affineSubspaceReflectionEquiv_apply (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (p₀ x : E) :
    affineSubspaceReflectionEquiv K p₀ x = affineSubspaceReflection K p₀ x := by rfl

@[simp]
lemma affineSubspaceReflectionEquiv_symm (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (p₀ : E) :
    (affineSubspaceReflectionEquiv K p₀).symm = affineSubspaceReflectionEquiv K p₀ := by
  ext x
  exact (affineSubspaceReflectionEquiv K p₀).symm_apply_eq.mpr
    (affineSubspaceReflection_apply_self K p₀ x).symm

/-- **Reflection spatio-temporal symmetry and quarter-period subspace alignment**: if orthogonal
reflection across $p_0 + K$ maps $q(0)$ to $q(T / 2)$ along a $T$-periodic gravitational dropped
orbit $q$, then $q(t + T / 2)_a = \mathrm{affineSubspaceReflection}\, K\, p_0\, (q(t)_a)$ for all
$t$ and $a$, and every body lies in $p_0 + K$ at the quarter period $t = T / 4$. -/
theorem gravitational_reflection_symm_and_quarter_period_mem {N : ℕ}
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (p₀ : E) {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T)
    (hend : ∀ a, affineSubspaceReflection K p₀ (q 0 a) = q (T / 2) a) :
    (∀ t a, q (t + T / 2) a = affineSubspaceReflection K p₀ (q t a)) ∧
      (∀ a, q (T / 4) a - p₀ ∈ K) := by
  let R := affineSubspaceReflectionEquiv K p₀
  have hend' : euclidPermAct R 1 (q 0) = q (T / 2) := funext fun a ↦ hend a
  have hsymm := fun t ↦
    gravitational_add_half_period_eq_euclidPermAct R (σ := 1) rfl hq hper hend' t
  have hfix := gravitational_quarter_period_fixed_euclidPermAct R (σ := 1) rfl hq hper hend'
  refine ⟨fun t a ↦ congr_fun (hsymm t) a, fun a ↦ ?_⟩
  have ha : affineSubspaceReflection K p₀ (q (T / 4) a) = q (T / 4) a := (congr_fun hfix a).symm
  exact affineSubspaceReflection_eq_self_iff.mp ha

private lemma not_affineIndependent_fin_three_of_sub_mem_finrank_one
    {K : Submodule ℝ E} (hK : Module.finrank ℝ K = 1) {p₀ : E} {r : Fin 3 → E}
    (hmem : ∀ a : Fin 3, r a - p₀ ∈ K) :
    ¬ AffineIndependent ℝ r := by
  intro haff
  have hfin : FiniteDimensional ℝ K := .of_finrank_pos (by omega)
  have hlin_E := (affineIndependent_iff_linearIndependent_vsub ℝ r 0).mp haff
  let g : {a : Fin 3 // a ≠ 0} → K :=
    fun a ↦ ⟨r a.1 - r 0, by simpa [sub_sub_sub_cancel_right] using K.sub_mem (hmem a.1) (hmem 0)⟩
  have hlin_K : LinearIndependent ℝ g := by
    refine LinearIndependent.of_comp K.subtype ?_
    simpa [g, Function.comp_def, vsub_eq_sub] using hlin_E
  have hcard := hlin_K.fintype_card_le_finrank
  have hc : Fintype.card {a : Fin 3 // a ≠ 0} = 2 := by decide
  omega

/-- **Reflection-line quarter-period syzygy theorem**: for a $T$-periodic three-body gravitational
dropped orbit $q$ whose two brake triangles $q(0)$ and $q(T / 2)$ are related by orthogonal
reflection across a line $p_0 + K$ (`Module.finrank ℝ K = 1`), the entire orbit satisfies the
reflectional spatio-temporal symmetry
$q(t + T / 2)_a = \mathrm{affineSubspaceReflection}\, K\, p_0\, (q(t)_a)$, and at the quarter
period $t = T / 4$ all three bodies lie on the reflection line $p_0 + K$ and form a collinear
syzygy (`¬ AffineIndependent ℝ (q (T / 4))`). -/
theorem gravitational_quarter_period_collinear_on_reflection_line
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (hK : Module.finrank ℝ K = 1) (p₀ : E)
    {G : ℝ} {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {T : ℝ}
    (hq : IsGravitationalDroppedOrbit G m q) (hper : Function.Periodic q T)
    (hend : ∀ a, affineSubspaceReflection K p₀ (q 0 a) = q (T / 2) a) :
    (∀ t a, q (t + T / 2) a = affineSubspaceReflection K p₀ (q t a)) ∧
      (∀ a, q (T / 4) a - p₀ ∈ K) ∧
      ¬ AffineIndependent ℝ (q (T / 4)) := by
  obtain ⟨hsymm, hmem⟩ := gravitational_reflection_symm_and_quarter_period_mem K p₀ hq hper hend
  exact ⟨hsymm, hmem, not_affineIndependent_fin_three_of_sub_mem_finrank_one hK hmem⟩

end ReflectionSyzygy

section EulerMidpointQuarterPeriod

section EqualMassEulerCentralConfig

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any collision-free three-body Euler midpoint configuration `IsEulerMidpointFor i j r` ($i \ne
j$) is an unnormalized central configuration for three equal positive masses $m_0 > 0$. -/
theorem isCentralConfig_of_isEulerMidpointFor_equal_mass {i j : Fin 3} (hij : i ≠ j)
    {m₀ : ℝ} (hm₀ : 0 < m₀) {r : Fin 3 → E} (hr : IsCollisionFree r)
    (heuler : IsEulerMidpointFor i j r) :
    IsCentralConfig (fun _ : Fin 3 ↦ m₀) r := by
  obtain ⟨k, hki, hkj⟩ := exists_third_index_fin_three hij
  set c : E := r k
  set u : E := r j - c
  have hu : u ≠ 0 := sub_ne_zero.mpr (hr.ne hkj.symm)
  have hc : c = (1 / 2 : ℝ) • (r i + r j) := isEulerMidpointFor_iff.mp heuler k hki hkj
  have h0 : c - u = r i := by dsimp [u]; rw [hc]; module
  have h2 : c + u = r j := by dsimp [u]; abel
  have hcc_std : IsCentralConfig (fun _ : Fin 3 ↦ m₀) ![r i, r k, r j] := by
    rw [← h0, ← h2]
    exact (isCentralConfigWith_collinear_midpoint_equal_mass hm₀ c hu).isCentralConfig
  let f : Fin 3 → Fin 3 := ![i, k, j]
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases heq : a = b
    · exact heq
    · exfalso
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
        dsimp [f] at hab
      all_goals first
        | exact heq rfl | exact hij hab | exact hij hab.symm
        | exact hki hab | exact hki hab.symm
        | exact hkj hab | exact hkj hab.symm
  let τ : Fin 3 ≃ Fin 3 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hcomp : ![r i, r k, r j] = r ∘ τ := by ext a; fin_cases a <;> rfl
  rw [hcomp] at hcc_std
  exact (isCentralConfig_comp_equiv_iff τ).mp hcc_std

end EqualMassEulerCentralConfig

section QuarterPeriodEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Point-inversion-and-transposition quarter-period Euler midpoint theorem**: for a $T$-periodic
three-body gravitational dropped orbit $q$ with $m \circ \sigma_{ij} = m$ ($i \ne j$) whose brake
endpoints satisfy $2 p_0 - q(0)_{\sigma_{ij}(a)} = q(T / 2)_a$ for all $a$, the orbit obeys the
spatio-temporal symmetry $q(t + T / 2)_a = 2 p_0 - q(t)_{\sigma_{ij}(a)}$ for all $t$, and at the
quarter period $t = T / 4$ the non-interchanged body sits at $p_0$ while $q(T / 4)$ forms an Euler
midpoint configuration for $(i, j)$. -/
theorem gravitational_quarter_period_isEulerMidpoint {i j : Fin 3} (hij : i ≠ j)
    {G : ℝ} {m : Fin 3 → ℝ} (hσ : m ∘ Equiv.swap i j = m) (p₀ : E)
    {q : ℝ → Fin 3 → E} {T : ℝ} (hq : IsGravitationalDroppedOrbit G m q)
    (hper : Function.Periodic q T)
    (hend : ∀ a, (2 : ℝ) • p₀ - q 0 ((Equiv.swap i j) a) = q (T / 2) a) :
    (∀ t a, q (t + T / 2) a = (2 : ℝ) • p₀ - q t ((Equiv.swap i j) a)) ∧
      ((∀ k, k ≠ i → k ≠ j → q (T / 4) k = p₀) ∧ IsEulerMidpointFor i j (q (T / 4))) := by
  let R : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.pointReflection ℝ p₀
  have hR : ∀ x : E, R x = (2 : ℝ) • p₀ - x := fun x ↦ by
    change (p₀ -ᵥ x) +ᵥ p₀ = (2 : ℝ) • p₀ - x
    rw [vsub_eq_sub, vadd_eq_add]; module
  have hσ_symm : m ∘ (Equiv.swap i j).symm = m := hσ
  have hend' : euclidPermAct R (Equiv.swap i j) (q 0) = q (T / 2) :=
    funext fun a ↦ (hR _).trans (hend a)
  have hsymm := fun t ↦
    gravitational_add_half_period_eq_euclidPermAct R hσ_symm hq hper hend' t
  have hfix := gravitational_quarter_period_fixed_euclidPermAct R hσ_symm hq hper hend'
  have hfix_pt : ∀ a : Fin 3, (2 : ℝ) • p₀ - q (T / 4) ((Equiv.swap i j) a) = q (T / 4) a :=
    fun a ↦ (hR _).symm.trans (congr_fun hfix a).symm
  refine ⟨fun t a ↦ (congr_fun (hsymm t) a).trans (hR _),
    (forall_two_smul_sub_swap_eq_iff hij p₀).mp hfix_pt⟩

/-- **Equal-mass quarter-period Euler central configuration theorem**: when all three bodies have
equal positive mass $m_0 > 0$ and the brake endpoints of a $T$-periodic gravitational dropped orbit
satisfy $2 p_0 - q(0)_{\sigma_{ij}(a)} = q(T / 2)_a$ ($i \ne j$), the quarter-period configuration
$q(T / 4)$ is both an Euler midpoint configuration centered at $p_0$ and an unnormalized Newtonian
central configuration (`Dynamics.IsCentralConfig`). -/
theorem gravitational_quarter_period_isCentralConfig_equal_mass {i j : Fin 3} (hij : i ≠ j)
    {G m₀ : ℝ} (hm₀ : 0 < m₀) (p₀ : E) {q : ℝ → Fin 3 → E} {T : ℝ}
    (hq : IsGravitationalDroppedOrbit G (fun _ : Fin 3 ↦ m₀) q) (hper : Function.Periodic q T)
    (hend : ∀ a, (2 : ℝ) • p₀ - q 0 ((Equiv.swap i j) a) = q (T / 2) a) :
    (∀ t a, q (t + T / 2) a = (2 : ℝ) • p₀ - q t ((Equiv.swap i j) a)) ∧
      (∀ k, k ≠ i → k ≠ j → q (T / 4) k = p₀) ∧
      IsEulerMidpointFor i j (q (T / 4)) ∧
      IsCentralConfig (fun _ : Fin 3 ↦ m₀) (q (T / 4)) := by
  obtain ⟨hsymm, hk_eq, heuler⟩ :=
    gravitational_quarter_period_isEulerMidpoint hij rfl p₀ hq hper hend
  have hcf : IsCollisionFree (q (T / 4)) :=
    hq.isGravitationalSolOn.isCollisionFree (Set.mem_univ (T / 4))
  exact ⟨hsymm, hk_eq, heuler, isCentralConfig_of_isEulerMidpointFor_equal_mass hij hm₀ hcf heuler⟩

end QuarterPeriodEuler

end EulerMidpointQuarterPeriod

/-! ### Planar three-body witnesses and sharpness benchmarks -/

section PlanarWitnesses

/-- For any side length $L > 0$, `Dynamics.equilateralTriangle2D L` is affinely independent in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem affineIndependent_equilateralTriangle2D {L : ℝ} (hL : 0 < L) :
    AffineIndependent ℝ (equilateralTriangle2D L) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  have hg0 : (∑ j : {x : Fin 3 // x ≠ 0}, g j • (equilateralTriangle2D L j.1 -ᵥ
      equilateralTriangle2D L 0)) 0 = 0 := by rw [hg]; rfl
  have hg1 : (∑ j : {x : Fin 3 // x ≠ 0}, g j • (equilateralTriangle2D L j.1 -ᵥ
      equilateralTriangle2D L 0)) 1 = 0 := by rw [hg]; rfl
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hg0 hg1
  simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    equilateralTriangle2D_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, WithLp.equiv_symm_apply, smul_eq_mul, sub_zero, mul_zero,
    zero_add] at hg0 hg1
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : g ⟨2, by decide⟩ = 0 :=
    (mul_eq_zero.mp hg1).resolve_right (mul_pos (div_pos hsqrt3 zero_lt_two) hL).ne'
  rw [hc2, zero_mul, add_zero] at hg0
  have hc1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp hg0).resolve_right hL.ne'
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hc1
  · exact hc2

/-- **Intended-domain witness for Gofen's paradox resolution**: for any $L > 0$, orientation $o$ on
`EuclideanSpace ℝ (Fin 2)`, and distinct indices $i \ne j$ in $\mathrm{Fin}\, 3$, rotating
`Dynamics.equilateralTriangle2D L` by $180^\circ$ and swapping bodies $i$ and $j$ yields an
unlabelled rotationally congruent equilateral triangle with a strictly distinct labelled shape in
`Dynamics.ShapeSpace o 3`. -/
theorem equilateralTriangle2D_unlabelled_congruent_and_toShapeSpace_ne
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) {L : ℝ} (hL : 0 < L)
    {i j : Fin 3} (hij : i ≠ j) :
    UnlabelledRotCongruent o (equilateralTriangle2D L)
        (fun a ↦ o.rotation Real.pi (equilateralTriangle2D L ((Equiv.swap i j) a))) ∧
      toShapeSpace o (equilateralTriangle2D L) ≠
        toShapeSpace o
          (fun a ↦ o.rotation Real.pi (equilateralTriangle2D L ((Equiv.swap i j) a))) := by
  have haff := affineIndependent_equilateralTriangle2D hL
  have hcf : IsCollisionFree (equilateralTriangle2D L) :=
    isCollisionFree_iff.mpr fun _ _ hab ↦ haff.injective.ne hab
  exact labelled_shape_ne_and_unlabelled_congruent_of_neg_swap o hij hcf
    (not_isEulerMidpointFor_of_affineIndependent hij haff)

/-- **Sharpness of `¬ IsEulerMidpointFor` in Gofen's paradox resolution**: for any nonzero vector
$u \ne 0$ and center $p_0$ in `EuclideanSpace ℝ (Fin 2)`, the collision-free collinear Euler
midpoint configuration $q_0 = ![p_0 - u, p_0, p_0 + u]$ *does* map to the **same** labelled shape in
`Dynamics.ShapeSpace o 3` under $180^\circ$ rotation composed with $\sigma_{02}$. -/
theorem collinear_midpoint_toShapeSpace_eq_neg_swap
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (p₀ : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    IsCollisionFree ![p₀ - u, p₀, p₀ + u] ∧
      IsEulerMidpointFor 0 2 ![p₀ - u, p₀, p₀ + u] ∧
      toShapeSpace o ![p₀ - u, p₀, p₀ + u] =
        toShapeSpace o
          (fun a ↦ o.rotation Real.pi (![p₀ - u, p₀, p₀ + u] ((Equiv.swap 0 2) a))) := by
  set q₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀ - u, p₀, p₀ + u]
  have hcf : IsCollisionFree q₀ :=
    (isCentralConfigWith_collinear_midpoint_equal_mass zero_lt_one p₀ hu).isCollisionFree
  have heuler : IsEulerMidpointFor 0 2 q₀ := isEulerMidpointFor_iff.mpr fun k hk0 hk2 ↦ by
    fin_cases k
    · exact absurd rfl hk0
    · dsimp [q₀]; module
    · exact absurd rfl hk2
  refine ⟨hcf, heuler, ?_⟩
  rw [show (fun a ↦ o.rotation Real.pi (q₀ ((Equiv.swap 0 2) a))) =
      fun a ↦ -q₀ ((Equiv.swap 0 2) a) from
    funext fun a ↦ o.rotation_pi_apply (q₀ ((Equiv.swap 0 2) a)),
    toShapeSpace_eq_iff, orientedCongruent_neg_comp_swap_iff (by decide) hcf]
  exact heuler

end PlanarWitnesses

end Papers.arxiv_2207_02582
