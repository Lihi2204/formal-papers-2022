module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr B Mucha, Jan Peszek, "A fuzzy
   q-closest alignment model", arXiv:2210.05319, https://arxiv.org/abs/2210.05319, DOI:
   https://doi.org/10.1088/1361-6544/ad5781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05319.WeakSolution
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Microscopic Fuzzy $q$-Closest Particle System and Atomic Kinetic Solutions

This module formalizes the microscopic $N$-particle fuzzy $q$-closest alignment ODE system,
its empirical phase-space measure representation, exact mass attainment and global shell-cap
Lipschitz continuity of the discrete fuzzy interaction weights, a priori velocity convex-hull
invariance and $\ell^\infty$ trajectory bounds, global $C^1$ existence and uniqueness of particle
trajectories, and the equivalence of empirical particle trajectories with atomic weak solutions of
the kinetic alignment equation (`arXiv:2210.05319v1`).

## Main declarations

- `particleEmpiricalMeasure`, `particleEmpiricalMeasure_eq_empiricalMeasureOfFintype`,
  `integral_particleEmpiricalMeasure`, `support_particleEmpiricalMeasure`,
  `diamX_particleEmpiricalMeasure`, `diamV_particleEmpiricalMeasure`,
  `diamX_particleEmpiricalMeasure_le`, `diamV_particleEmpiricalMeasure_le`,
  `hasFiniteMoment_particleEmpiricalMeasure`, `wassersteinEDist_particleEmpiricalMeasure_le`:
  empirical phase-space measure $N^{-1} \sum_{i=1}^N \delta_{(x_i, v_i)}$, bridge to
  `TauCeti.Probability.empiricalMeasureOfFintype`, integration, support, spatial/velocity
  diameters, finite moments, and quadratic Wasserstein stability.
- `discreteFuzzyRadius`, `discreteFuzzyRadius_eq_fuzzyRadius`,
  `discrete_fuzzy_radius_gt_card_erratum`, `sum_ballKernelWeight_discreteFuzzyRadius_eq`,
  `ballKernelWeight_discreteFuzzyRadius_eq_one`,
  `abs_ballKernelWeight_discreteFuzzyRadius_sub_le`:
  microscopic fuzzy radius $R(y)$, bridge to kinetic `fuzzyRadius` at $\eta = q / N$, mass-cap
  erratum witness for $q > N$, exact mass attainment across all $0 < q \le N$ (including the
  full-mass endpoint $q = N$), and global Lipschitz continuity of the discrete kernel weights.
- `discreteFuzzyForce`, `discreteFuzzyForce_eq_fuzzyForce`, `IsDiscreteFuzzySolution`,
  `convexHull_vel_subset_of_isDiscreteFuzzySolution`, `norm_vel_le_of_isDiscreteFuzzySolution`,
  `norm_pos_le_of_isDiscreteFuzzySolution`, `exists_isDiscreteFuzzySolution`,
  `IsDiscreteFuzzySolution.unique_on_Icc`:
  microscopic fuzzy alignment force, kinetic force bridge, classical $C^1$ ODE solution predicate
  with nontrivial positive and negative witnesses, Hahn–Banach velocity convex-hull invariance,
  $\ell^\infty$ velocity/position bounds, and global existence and uniqueness on $[0, T]$.
- `isWeakFuzzySolution_particleEmpiricalMeasure`,
  `exists_isWeakFuzzySolution_particleEmpiricalMeasure`,
  `unsigned_force_atomic_weak_solution_counterexample`:
  empirical measures along solutions of the microscopic fuzzy ODE system solve the kinetic fuzzy
  alignment equation weakly in $\mathcal{P}_2(\mathbb{R}^{2d})$, whereas replacing `fuzzyForce`
  by its unsigned counterpart fails the distributional weak identity along a non-stationary
  $2$-particle trajectory.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - `\eqref{fuzzy}` (lines 223–235): `discreteFuzzyRadius`,
    `sum_ballKernelWeight_discreteFuzzyRadius_eq`, `discreteFuzzyForce`,
    `IsDiscreteFuzzySolution`.
  - `\eqref{atom}` (lines 268–275): `particleEmpiricalMeasure`,
    `discreteFuzzyRadius_eq_fuzzyRadius`, `discreteFuzzyForce_eq_fuzzyForce`.
  - Proposition 1 (`\label{th:odes}`, `\eqref{est-odes}`, `\eqref{vel-conv}`, lines 586–669):
    `convexHull_vel_subset_of_isDiscreteFuzzySolution`,
    `norm_vel_le_of_isDiscreteFuzzySolution`, `norm_pos_le_of_isDiscreteFuzzySolution`,
    `exists_isDiscreteFuzzySolution`, `IsDiscreteFuzzySolution.unique_on_Icc`.
  - Proposition 3 (`\label{chain}`, lines 1209–1234):
    `isWeakFuzzySolution_particleEmpiricalMeasure`,
    `exists_isWeakFuzzySolution_particleEmpiricalMeasure`,
    `unsigned_force_atomic_weak_solution_counterexample`.

## Formalization Notes

1. Proposition 1 (`\label{th:odes}`, line 587) states $q, T > 0$ without the upper bound
   $q \le N$ noted at line 239 ($q \in [0, N]$). Because each smoothed ball weight is bounded
   above by $1$, $\sum_{j=1}^N \int_{B(y, r)} \phi(z - x_j)\, dz \le N$ for every real $r$,
   so for $q > N$ no radius satisfies the defining mass identity (line 234) and the infimum
   collapses to $0$; see `discrete_fuzzy_radius_gt_card_erratum`. Global existence and uniqueness
   hold sharply under $0 < q$ and $q \le N$ whenever $N \ne 0$.
2. Line 249 (`\eqref{mezo1}`) omits the leading minus sign in $F[f_t](x, v)$, and in the proof of
   Proposition 3 (`\label{chain}`, lines 1221 & 1231) expanding the alignment term writes
   $+\frac{1}{\eta N} \sum_{j=1}^N (v_i^N - \int_B \phi(z - x_j)\, dz\, v_j^N)$, repeating the
   sign omission and dropping the kernel weight on $v_i^N$ inside the $j$-sum (which would sum to
   $\eta^{-1} v_i^N$ rather than $v_i^N$). Using the true alignment forces `discreteFuzzyForce`
   and `fuzzyForce` gives exact identity term-by-term, whereas
   `unsigned_force_atomic_weak_solution_counterexample` refutes the unsigned kinetic weak identity
   along an explicit $2$-particle solution.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_05319

/-! ### Part 1: Empirical Particle Measure and Discrete Fuzzy Radius -/

section EmpiricalAndRadius

/-- Empirical phase-space measure $N^{-1} \sum_{i=1}^N \delta_{(x_i, v_i)}$ of an $N$-particle
configuration `(x, v)`, equal to the zero measure when `N = 0` and a probability measure when
`[NeZero N]`. -/
def particleEmpiricalMeasure {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) : Measure (PhaseSpace d) :=
  (TauCeti.Probability.empiricalFiniteMeasure
    (fun i : Fin N ↦ phaseMk (x i) (v i)) : Measure (PhaseSpace d))

theorem particleEmpiricalMeasure_def {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    particleEmpiricalMeasure x v =
      (TauCeti.Probability.empiricalFiniteMeasure
        (fun i : Fin N ↦ phaseMk (x i) (v i)) : Measure (PhaseSpace d)) := rfl

/-- For `[NeZero N]`, `particleEmpiricalMeasure x v` coincides with the underlying measure of
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem particleEmpiricalMeasure_eq_empiricalMeasureOfFintype {d N : ℕ} [NeZero N]
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    particleEmpiricalMeasure x v =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦ phaseMk (x i) (v i)) : Measure (PhaseSpace d)) := by
  rw [particleEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]

/-- Atomic sum expansion of `particleEmpiricalMeasure x v` as normalized Dirac masses. -/
theorem particleEmpiricalMeasure_eq_sum_dirac {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    particleEmpiricalMeasure x v =
      ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (phaseMk (x i) (v i))) := by
  rw [particleEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin]

@[simp, grind =]
theorem particleEmpiricalMeasure_zero {d : ℕ} (x v : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    particleEmpiricalMeasure x v = 0 := by
  rw [particleEmpiricalMeasure_eq_sum_dirac, Finset.univ_eq_empty, Finset.sum_empty]

/-- Every empirical particle measure is a finite measure. -/
instance isFiniteMeasure_particleEmpiricalMeasure {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (particleEmpiricalMeasure x v) := by
  rw [particleEmpiricalMeasure_def]; infer_instance

/-- For a nonempty particle ensemble (`[NeZero N]`), `particleEmpiricalMeasure x v` is a
probability measure. -/
instance isProbabilityMeasure_particleEmpiricalMeasure {d N : ℕ} [NeZero N]
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (particleEmpiricalMeasure x v) := by
  rw [particleEmpiricalMeasure_def]; infer_instance

/-- Evaluation of `particleEmpiricalMeasure x v` on any measurable set `s`. -/
theorem particleEmpiricalMeasure_apply {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {s : Set (PhaseSpace d)} (hs : MeasurableSet s) :
    particleEmpiricalMeasure x v s =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, s.indicator 1 (phaseMk (x i) (v i)) := by
  rw [particleEmpiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
    Fintype.card_fin]

/-- Integrating any Banach-space-valued function against `particleEmpiricalMeasure x v` averages
its values across the `N` particles. -/
@[simp, grind =]
theorem integral_particleEmpiricalMeasure {d N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (f : PhaseSpace d → E) :
    ∫ z, f z ∂(particleEmpiricalMeasure x v) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, f (phaseMk (x i) (v i)) := by
  rw [particleEmpiricalMeasure_def,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin]

/-- Topological support of `particleEmpiricalMeasure x v` equals the finite range of particle
phase-space points. -/
@[simp, grind =]
theorem support_particleEmpiricalMeasure {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    (particleEmpiricalMeasure x v).support =
      Set.range (fun i : Fin N ↦ phaseMk (x i) (v i)) := by
  by_cases hN : N = 0
  · subst hN; simp
  · refine Subset.antisymm ?_ ?_
    · refine Measure.support_subset_of_isClosed (Set.finite_range _).isClosed ?_
      rw [mem_ae_iff,
        particleEmpiricalMeasure_apply x v (Set.finite_range _).isClosed.measurableSet.compl]
      have hsum : (∑ i : Fin N, (Set.range fun j : Fin N ↦ phaseMk (x j) (v j))ᶜ.indicator
          (1 : PhaseSpace d → ℝ≥0∞) (phaseMk (x i) (v i))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp) _
      rw [hsum, mul_zero]
    · rintro _ ⟨i, rfl⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      calc (0 : ℝ≥0∞) < (N : ℝ≥0∞)⁻¹ * 1 := by
            rw [mul_one]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top N)
        _ = (N : ℝ≥0∞)⁻¹ * ({phaseMk (x i) (v i)} : Set (PhaseSpace d)).indicator 1
              (phaseMk (x i) (v i)) := by simp
        _ ≤ particleEmpiricalMeasure x v {phaseMk (x i) (v i)} := by
            rw [particleEmpiricalMeasure_apply x v (measurableSet_singleton _)]
            gcongr
            exact Finset.single_le_sum
              (fun j _ ↦ zero_le (a := ({phaseMk (x i) (v i)} : Set (PhaseSpace d)).indicator
                (1 : PhaseSpace d → ℝ≥0∞) (phaseMk (x j) (v j))))
              (Finset.mem_univ i)
        _ ≤ particleEmpiricalMeasure x v U :=
            measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU))

/-- The support of `particleEmpiricalMeasure x v` is always bounded. -/
theorem isBounded_support_particleEmpiricalMeasure {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (particleEmpiricalMeasure x v).support := by
  rw [support_particleEmpiricalMeasure]; exact (Set.finite_range _).isBounded

/-- Spatial support diameter of `particleEmpiricalMeasure x v` is `Metric.diam (Set.range x)`. -/
@[simp, grind =]
theorem diamX_particleEmpiricalMeasure {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    diamX (particleEmpiricalMeasure x v) = Metric.diam (Set.range x) := by
  rw [diamX_def, support_particleEmpiricalMeasure, ← Set.range_comp]; rfl

/-- Velocity support diameter of `particleEmpiricalMeasure x v` equals
`Metric.diam (Set.range v)`. -/
@[simp, grind =]
theorem diamV_particleEmpiricalMeasure {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    diamV (particleEmpiricalMeasure x v) = Metric.diam (Set.range v) := by
  rw [diamV_def, support_particleEmpiricalMeasure, ← Set.range_comp]; rfl

/-- Pairwise spatial distance bound implies a bound on `diamX (particleEmpiricalMeasure x v)`. -/
theorem diamX_particleEmpiricalMeasure_le {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i j : Fin N, dist (x i) (x j) ≤ C) :
    diamX (particleEmpiricalMeasure x v) ≤ C := by
  rw [diamX_particleEmpiricalMeasure]
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hx i j

/-- Pairwise velocity distance bound implies a bound on `diamV (particleEmpiricalMeasure x v)`. -/
theorem diamV_particleEmpiricalMeasure_le {d N : ℕ}
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i j : Fin N, dist (v i) (v j) ≤ C) :
    diamV (particleEmpiricalMeasure x v) ≤ C := by
  rw [diamV_particleEmpiricalMeasure]
  refine Metric.diam_le_of_forall_dist_le hC ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hv i j

/-- Every empirical particle measure has finite `p`-moment for all `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_particleEmpiricalMeasure {d N : ℕ} (p : ℝ≥0∞)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment p (particleEmpiricalMeasure x v) :=
  hasFiniteMoment_of_isBounded_support (isBounded_support_particleEmpiricalMeasure x v)

/-- Quadratic Wasserstein distance between two empirical particle measures is bounded by
`ENNReal.ofReal (dist x x' + dist v v')` in the supremum norm across particles. -/
theorem wassersteinEDist_particleEmpiricalMeasure_le {d N : ℕ} [NeZero N]
    (x v x' v' : Fin N → EuclideanSpace ℝ (Fin d)) :
    TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x v) (particleEmpiricalMeasure x' v') ≤
      ENNReal.ofReal (dist x x' + dist v v') := by
  set M : ℝ := dist x x' + dist v v'
  have hM_nn : 0 ≤ M := add_nonneg dist_nonneg dist_nonneg
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)]
  have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (X := PhaseSpace d) (p := 2)
    measurable_edist two_ne_zero ENNReal.ofNat_ne_top Finset.univ
    (a := fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹)
    (fun _ _ ↦ ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    (fun i ↦ Measure.dirac (phaseMk (x i) (v i)))
    (fun i ↦ Measure.dirac (phaseMk (x' i) (v' i)))
  rw [← particleEmpiricalMeasure_eq_sum_dirac x v,
    ← particleEmpiricalMeasure_eq_sum_dirac x' v', ENNReal.toReal_ofNat] at hmix
  refine hmix.trans ?_
  calc ∑ i : Fin N, (N : ℝ≥0∞)⁻¹ *
        TauCeti.wassersteinEDist 2 (Measure.dirac (phaseMk (x i) (v i)))
          (Measure.dirac (phaseMk (x' i) (v' i))) ^ (2 : ℝ)
      ≤ ∑ _i : Fin N, (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal M ^ (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        gcongr; rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist]
        exact ENNReal.ofReal_le_ofReal ((dist_phaseMk_le_add _ _ _ _).trans
          (add_le_add (dist_le_pi_dist x x' i) (dist_le_pi_dist v v' i)))
    _ = ENNReal.ofReal M ^ (2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N),
          one_mul]

/-- Microscopic fuzzy interaction radius around `y` for a particle cloud `x`: the infimum of
positive radii `r` capturing at least `q` total smoothed kernel weight across the particles. -/
def discreteFuzzyRadius {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ q ≤ ∑ j : Fin N, ballKernelWeight φ y r (x j)}

theorem discreteFuzzyRadius_def {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    discreteFuzzyRadius φ q x y =
      sInf {r : ℝ | 0 < r ∧ q ≤ ∑ j : Fin N, ballKernelWeight φ y r (x j)} := rfl

/-- `discreteFuzzyRadius φ q x y` is always nonnegative. -/
theorem discreteFuzzyRadius_nonneg {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ discreteFuzzyRadius φ q x y :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Bridge between the microscopic radius `discreteFuzzyRadius` at threshold `q` and the kinetic
radius `fuzzyRadius` of `particleEmpiricalMeasure x v` at threshold `q / N`. -/
theorem discreteFuzzyRadius_eq_fuzzyRadius {d N : ℕ} [NeZero N]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    discreteFuzzyRadius φ q x y = fuzzyRadius φ (q / N) (particleEmpiricalMeasure x v) y := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [discreteFuzzyRadius_def, fuzzyRadius_def]; congr 1; ext r
  simp only [mem_ofPred_eq, integral_particleEmpiricalMeasure, phasePos_phaseMk, smul_eq_mul]
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hN_pos]

/-- Upper-threshold failure when `(N : ℝ) < q`: every open ball around `y` captures total smoothed
particle weight at most `N`, so no radius attains total weight `q` and `discreteFuzzyRadius`
collapses to `0`. -/
theorem discrete_fuzzy_radius_gt_card_erratum {d N : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) {q : ℝ}
    (hq : (N : ℝ) < q) :
    (∀ r : ℝ, ∑ j : Fin N, ballKernelWeight φ y r (x j) ≤ (N : ℝ)) ∧
      (¬ ∃ r : ℝ, ∑ j : Fin N, ballKernelWeight φ y r (x j) = q) ∧
      discreteFuzzyRadius φ q x y = 0 := by
  have hle : ∀ r : ℝ, ∑ j : Fin N, ballKernelWeight φ y r (x j) ≤ (N : ℝ) := fun r ↦ by
    calc ∑ j : Fin N, ballKernelWeight φ y r (x j)
        ≤ ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ ballKernelWeight_le_one hφ y r (x j)
      _ = (N : ℝ) := by simp
  refine ⟨hle, fun ⟨r, hr⟩ ↦ by linarith [hle r], ?_⟩
  rw [discreteFuzzyRadius_def]
  have hempty : {r : ℝ | 0 < r ∧ q ≤ ∑ j : Fin N, ballKernelWeight φ y r (x j)} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun ⟨_, hr⟩ ↦ by linarith [hle r]
  rw [hempty, Real.sInf_empty]

private lemma nontrivial_euclideanSpace_of_neZero (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, NeZero.pos d⟩) h; simp at h0

private lemma sum_ballKernelWeight_discreteFuzzyRadius_eq_card {d N : ℕ} [NeZero d] [NeZero N]
    {σ : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    0 < discreteFuzzyRadius φ (N : ℝ) x y ∧
      ∑ j : Fin N, ballKernelWeight φ y (discreteFuzzyRadius φ (N : ℝ) x y) (x j) = (N : ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_neZero d
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set S : Set ℝ := {r : ℝ | 0 < r ∧ (N : ℝ) ≤ ∑ j : Fin N, ballKernelWeight φ y r (x j)}
  set R : ℝ := discreteFuzzyRadius φ (N : ℝ) x y
  have hS_ne : S.Nonempty := by
    let M : ℝ := (∑ j : Fin N, dist (x j) y) + σ
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ dist_nonneg) hφ.sigma_pos
    refine ⟨M, hM_pos, ?_⟩
    have hall : ∀ j : Fin N, ballKernelWeight φ y M (x j) = 1 := fun j ↦
      ballKernelWeight_eq_one_of_dist_add_le hφ (add_le_add_left
        (Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)) σ)
    simp [hall]
  let μ := particleEmpiricalMeasure x 0
  let ν := mollifiedSpatialMeasure φ μ
  have : IsFiniteMeasure ν := isFiniteMeasure_mollifiedSpatialMeasure hφ μ
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball y (R + 1 / ((n : ℝ) + 1))
  have hB_inter : (⋂ n : ℕ, B n) = Metric.closedBall y R := by
    ext z; simp only [mem_iInter, B, Metric.mem_ball, Metric.mem_closedBall]
    refine ⟨fun hz ↦ ?_, fun hz n ↦ lt_add_of_le_of_pos hz (by positivity)⟩
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); linarith [hz n]
  have htend : Tendsto (fun n ↦ ν (B n)) atTop (𝓝 (ν (Metric.closedBall y R))) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop
      (fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ Metric.ball_subset_ball (by gcongr)) ⟨0, measure_ne_top ν _⟩
  have hclosed : (1 : ℝ≥0∞) ≤ ν (Metric.closedBall y R) := by
    refine ge_of_tendsto' htend fun n ↦ ?_
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right R (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have hsum_r : (N : ℝ) ≤ ∑ j : Fin N, ballKernelWeight φ y (R + 1 / ((n : ℝ) + 1)) (x j) :=
      hr_mem.2.trans (Finset.sum_le_sum fun j _ ↦ ballKernelWeight_mono hφ y hr_lt.le (x j))
    have hint_ge : 1 ≤ ∫ w, ballKernelWeight φ y (R + 1 / ((n : ℝ) + 1)) (phasePos w) ∂μ := by
      simp only [μ, integral_particleEmpiricalMeasure, phasePos_phaseMk, smul_eq_mul]
      rwa [inv_mul_eq_div, one_le_div hN_pos]
    rw [← ENNReal.ofReal_one, mollifiedSpatialMeasure_ball hφ μ y (R + 1 / ((n : ℝ) + 1))]
    exact ENNReal.ofReal_le_ofReal hint_ge
  have hsphere : ν (Metric.sphere y R) = 0 :=
    mollifiedSpatialMeasure_absolutelyContinuous φ μ (Measure.addHaar_sphere volume y R)
  have hball_one : (1 : ℝ≥0∞) ≤ ν (Metric.ball y R) := by
    calc (1 : ℝ≥0∞) ≤ ν (Metric.closedBall y R) := hclosed
      _ = ν (Metric.ball y R ∪ Metric.sphere y R) := by rw [Metric.ball_union_sphere]
      _ ≤ ν (Metric.ball y R) + ν (Metric.sphere y R) := measure_union_le _ _
      _ = ν (Metric.ball y R) := by rw [hsphere, add_zero]
  have hR_pos : 0 < R := by
    by_contra hle; push Not at hle
    rw [Metric.ball_eq_empty.mpr hle, measure_empty] at hball_one
    exact absurd hball_one (by simp)
  rw [mollifiedSpatialMeasure_ball hφ μ y R] at hball_one
  have hint_nn : 0 ≤ ∫ w, ballKernelWeight φ y R (phasePos w) ∂μ :=
    integral_nonneg fun w ↦ ballKernelWeight_nonneg hφ.nonneg _ _ _
  have hint_ge : 1 ≤ ∫ w, ballKernelWeight φ y R (phasePos w) ∂μ :=
    (ENNReal.ofReal_le_ofReal_iff hint_nn).mp (by simpa using hball_one)
  simp only [μ, integral_particleEmpiricalMeasure, phasePos_phaseMk, smul_eq_mul] at hint_ge
  rw [inv_mul_eq_div, one_le_div hN_pos] at hint_ge
  have hle : ∑ j : Fin N, ballKernelWeight φ y R (x j) ≤ (N : ℝ) := by
    calc ∑ j : Fin N, ballKernelWeight φ y R (x j)
        ≤ ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ ballKernelWeight_le_one hφ y R (x j)
      _ = (N : ℝ) := by simp
  exact ⟨hR_pos, le_antisymm hle hint_ge⟩

/-- Exact mass attainment for the microscopic fuzzy radius: for $d \ge 1$, $N \ge 1$, and every
$0 < q \le N$, `discreteFuzzyRadius φ q x y` is strictly positive and attains exact total smoothed
weight `q`. -/
theorem sum_ballKernelWeight_discreteFuzzyRadius_eq {d N : ℕ} [NeZero d] [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q : ℝ} (hq₀ : 0 < q)
    (hqN : q ≤ (N : ℝ)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    0 < discreteFuzzyRadius φ q x y ∧
      ∑ j : Fin N, ballKernelWeight φ y (discreteFuzzyRadius φ q x y) (x j) = q := by
  rcases lt_or_eq_of_le hqN with hlt | rfl
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    let μ := particleEmpiricalMeasure x 0
    have hη₀ : 0 < q / (N : ℝ) := div_pos hq₀ hN_pos
    have hη_lt : ENNReal.ofReal (q / (N : ℝ)) < μ Set.univ := by
      rw [measure_univ]; exact ENNReal.ofReal_lt_one.mpr ((div_lt_one hN_pos).mpr hlt)
    rw [discreteFuzzyRadius_eq_fuzzyRadius φ q x 0 y]
    refine ⟨fuzzyRadius_pos hφ hη₀ hη_lt y, ?_⟩
    have hatt := integral_ballKernelWeight_fuzzyRadius_eq hφ hη₀ hη_lt y
    simp only [μ, integral_particleEmpiricalMeasure, phasePos_phaseMk, smul_eq_mul] at hatt
    have hmul := congrArg ((N : ℝ) * ·) hatt
    rwa [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, mul_div_cancel₀ _ hN_pos.ne'] at hmul
  · exact sum_ballKernelWeight_discreteFuzzyRadius_eq_card hφ x y

/-- Strict positivity of `discreteFuzzyRadius φ q x y` for $d \ge 1$, $N \ge 1$, and
$0 < q \le N$. -/
theorem discreteFuzzyRadius_pos {d N : ℕ} [NeZero d] [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q : ℝ} (hq₀ : 0 < q)
    (hqN : q ≤ (N : ℝ)) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    0 < discreteFuzzyRadius φ q x y :=
  (sum_ballKernelWeight_discreteFuzzyRadius_eq hφ hq₀ hqN x y).1

/-- At the full-mass endpoint $q = N$, every individual particle kernel weight at
`discreteFuzzyRadius φ (N : ℝ) x y` equals `1`. -/
theorem ballKernelWeight_discreteFuzzyRadius_eq_one {d N : ℕ} [NeZero d] [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    ballKernelWeight φ y (discreteFuzzyRadius φ (N : ℝ) x y) (x j) = 1 := by
  have hsum : ∑ k : Fin N, ballKernelWeight φ y (discreteFuzzyRadius φ (N : ℝ) x y) (x k) =
      ∑ _k : Fin N, (1 : ℝ) := by
    rw [(sum_ballKernelWeight_discreteFuzzyRadius_eq_card hφ x y).2]
    simp
  exact (Finset.sum_eq_sum_iff_of_le
    (fun k _ ↦ ballKernelWeight_le_one hφ y _ (x k))).mp hsum j (Finset.mem_univ j)

private lemma abs_ballKernelWeight_cloud_shift_le {d N : ℕ} [NeZero d] [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q : ℝ} (hq₀ : 0 < q)
    (hqN : q ≤ (N : ℝ)) (x x' : Fin N → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    |ballKernelWeight φ a (discreteFuzzyRadius φ q x a) (x' j) -
        ballKernelWeight φ a (discreteFuzzyRadius φ q x' a) (x' j)| ≤
      2 * hφ.supBound * MeasureTheory.shellCapConst d σ * ∑ k : Fin N, dist (x k) (x' k) := by
  set R₁ := discreteFuzzyRadius φ q x a
  set R₂ := discreteFuzzyRadius φ q x' a
  have hsum₁ := (sum_ballKernelWeight_discreteFuzzyRadius_eq hφ hq₀ hqN x a).2
  have hsum₂ := (sum_ballKernelWeight_discreteFuzzyRadius_eq hφ hq₀ hqN x' a).2
  have hdiff_le : |ballKernelWeight φ a R₁ (x' j) - ballKernelWeight φ a R₂ (x' j)| ≤
      |(∑ k : Fin N, ballKernelWeight φ a R₁ (x' k)) -
        (∑ k : Fin N, ballKernelWeight φ a R₂ (x' k))| := by
    rcases le_total R₂ R₁ with hR | hR
    · have hnn : ∀ k : Fin N, 0 ≤ ballKernelWeight φ a R₁ (x' k) -
          ballKernelWeight φ a R₂ (x' k) :=
        fun k ↦ sub_nonneg.mpr (ballKernelWeight_mono hφ a hR (x' k))
      have hsum_nn : 0 ≤ ∑ k : Fin N,
          (ballKernelWeight φ a R₁ (x' k) - ballKernelWeight φ a R₂ (x' k)) :=
        Finset.sum_nonneg fun k _ ↦ hnn k
      rw [abs_of_nonneg (hnn j), ← Finset.sum_sub_distrib, abs_of_nonneg hsum_nn]
      exact Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
    · have hnn : ∀ k : Fin N, 0 ≤ ballKernelWeight φ a R₂ (x' k) -
          ballKernelWeight φ a R₁ (x' k) :=
        fun k ↦ sub_nonneg.mpr (ballKernelWeight_mono hφ a hR (x' k))
      have hsum_nn : 0 ≤ ∑ k : Fin N,
          (ballKernelWeight φ a R₂ (x' k) - ballKernelWeight φ a R₁ (x' k)) :=
        Finset.sum_nonneg fun k _ ↦ hnn k
      rw [abs_sub_comm, abs_of_nonneg (hnn j), abs_sub_comm, ← Finset.sum_sub_distrib,
        abs_of_nonneg hsum_nn]
      exact Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
  calc |ballKernelWeight φ a R₁ (x' j) - ballKernelWeight φ a R₂ (x' j)|
      ≤ |(∑ k : Fin N, ballKernelWeight φ a R₁ (x' k)) -
          (∑ k : Fin N, ballKernelWeight φ a R₂ (x' k))| := hdiff_le
    _ = |∑ k : Fin N, (ballKernelWeight φ a R₁ (x' k) - ballKernelWeight φ a R₁ (x k))| := by
        rw [hsum₂, ← hsum₁, Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin N, |ballKernelWeight φ a R₁ (x' k) - ballKernelWeight φ a R₁ (x k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, 2 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist (x k) (x' k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_sub_comm]
        exact abs_ballKernelWeight_sub_le_dist_center hφ a (x k) (x' k) R₁
    _ = 2 * hφ.supBound * MeasureTheory.shellCapConst d σ * ∑ k : Fin N, dist (x k) (x' k) := by
        rw [← Finset.mul_sum]

/-- Global Lipschitz continuity of the discrete fuzzy interaction weights across all particle
configurations `x, x'` for $d \ge 1$, $N \ge 1$, and $0 < q \le N$. -/
theorem abs_ballKernelWeight_discreteFuzzyRadius_sub_le {d N : ℕ} [NeZero d] [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q : ℝ} (hq₀ : 0 < q)
    (hqN : q ≤ (N : ℝ)) (x x' : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    |ballKernelWeight φ (x i) (discreteFuzzyRadius φ q x (x i)) (x j) -
        ballKernelWeight φ (x' i) (discreteFuzzyRadius φ q x' (x' i)) (x' j)| ≤
      8 * hφ.supBound * MeasureTheory.shellCapConst d σ * ∑ k : Fin N, dist (x k) (x' k) := by
  have hK_nn : 0 ≤ hφ.supBound * MeasureTheory.shellCapConst d σ :=
    mul_nonneg hφ.supBound_nonneg (MeasureTheory.shellCapConst_nonneg d σ)
  rcases lt_or_eq_of_le hqN with hlt | rfl
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    let μ := particleEmpiricalMeasure x 0
    have hη_lt : ENNReal.ofReal (q / (N : ℝ)) < μ Set.univ := by
      rw [measure_univ]
      exact ENNReal.ofReal_lt_one.mpr ((div_lt_one hN_pos).mpr hlt)
    have hstep₁ : |ballKernelWeight φ (x i) (discreteFuzzyRadius φ q x (x i)) (x j) -
        ballKernelWeight φ (x' i) (discreteFuzzyRadius φ q x (x' i)) (x' j)| ≤
        4 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist (x i) (x' i) +
          2 * hφ.supBound * MeasureTheory.shellCapConst d σ * dist (x j) (x' j) := by
      rw [discreteFuzzyRadius_eq_fuzzyRadius φ q x 0 (x i),
        discreteFuzzyRadius_eq_fuzzyRadius φ q x 0 (x' i)]
      exact abs_ballKernelWeight_fuzzyRadius_sub_le hφ hη_lt (x i) (x' i) (x j) (x' j)
    have hstep₂ := abs_ballKernelWeight_cloud_shift_le hφ hq₀ hqN x x' (x' i) j
    have hi_le : dist (x i) (x' i) ≤ ∑ k : Fin N, dist (x k) (x' k) :=
      Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
    have hj_le : dist (x j) (x' j) ≤ ∑ k : Fin N, dist (x k) (x' k) :=
      Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)
    have htri := abs_sub_le
      (ballKernelWeight φ (x i) (discreteFuzzyRadius φ q x (x i)) (x j))
      (ballKernelWeight φ (x' i) (discreteFuzzyRadius φ q x (x' i)) (x' j))
      (ballKernelWeight φ (x' i) (discreteFuzzyRadius φ q x' (x' i)) (x' j))
    nlinarith
  · rw [ballKernelWeight_discreteFuzzyRadius_eq_one hφ x (x i) j,
      ballKernelWeight_discreteFuzzyRadius_eq_one hφ x' (x' i) j, sub_self, abs_zero]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

end EmpiricalAndRadius

/-! ### Part 2: Microscopic Fuzzy ODE System, Convex-Hull Invariance, and Well-Posedness -/

section DiscreteODESystem

/-- Microscopic fuzzy alignment force acting on particle `i` in configuration `(x, v)`. -/
def discreteFuzzyForce {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -(q⁻¹) • ∑ j : Fin N,
    ballKernelWeight φ (x i) (discreteFuzzyRadius φ q x (x i)) (x j) • (v i - v j)

theorem discreteFuzzyForce_def {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteFuzzyForce φ q x v i =
      -(q⁻¹) • ∑ j : Fin N,
        ballKernelWeight φ (x i) (discreteFuzzyRadius φ q x (x i)) (x j) • (v i - v j) := rfl

/-- At uniform velocity `v _ = u`, the microscopic fuzzy alignment force vanishes identically. -/
theorem discreteFuzzyForce_const_vel {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteFuzzyForce φ q x (fun _ ↦ u) i = 0 := by
  simp [discreteFuzzyForce_def]

/-- Bridge identifying the microscopic alignment force at threshold `q = η * N` with the kinetic
alignment force `fuzzyForce` evaluated against `particleEmpiricalMeasure x v`. -/
theorem discreteFuzzyForce_eq_fuzzyForce {d N : ℕ} [NeZero N]
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    discreteFuzzyForce φ (η * N) x v i =
      fuzzyForce φ η (particleEmpiricalMeasure x v) (phaseMk (x i) (v i)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [discreteFuzzyForce_def, fuzzyForce_def, integral_particleEmpiricalMeasure]
  simp only [phasePos_phaseMk, phaseVel_phaseMk]
  rw [discreteFuzzyRadius_eq_fuzzyRadius φ (η * N) x v (x i), mul_div_cancel_right₀ η hN_ne,
    mul_inv, neg_smul, neg_smul, smul_smul]

/-- Classical $C^1$ trajectory `(x, v)` solving the microscopic fuzzy $q$-closest alignment ODE
system on `[0, T]` with initial configuration `(x₀, v₀)`. -/
structure IsDiscreteFuzzySolution {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q T : ℝ)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Initial positions `x 0 = x₀`. -/
  init_pos : x 0 = x₀
  /-- Initial velocities `v 0 = v₀`. -/
  init_vel : v 0 = v₀
  /-- Positions are continuously differentiable on `[0, T]`. -/
  contDiffOn_pos : ContDiffOn ℝ 1 x (Set.Icc 0 T)
  /-- Velocities are continuously differentiable on `[0, T]`. -/
  contDiffOn_vel : ContDiffOn ℝ 1 v (Set.Icc 0 T)
  /-- Position kinematic equation `x'_i(t) = v_i(t)` within `[0, T]`. -/
  deriv_pos : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N,
    HasDerivWithinAt (fun τ ↦ x τ i) (v t i) (Set.Icc 0 T) t
  /-- Velocity alignment equation `v'_i(t) = discreteFuzzyForce φ q (x t) (v t) i` within
  `[0, T]`. -/
  deriv_vel : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N,
    HasDerivWithinAt (fun τ ↦ v τ i) (discreteFuzzyForce φ q (x t) (v t) i) (Set.Icc 0 T) t

/-- Unfolded characterization of `IsDiscreteFuzzySolution`. -/
theorem isDiscreteFuzzySolution_iff {d N : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {q T : ℝ}
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsDiscreteFuzzySolution φ q T x₀ v₀ x v ↔
      x 0 = x₀ ∧ v 0 = v₀ ∧ ContDiffOn ℝ 1 x (Set.Icc 0 T) ∧ ContDiffOn ℝ 1 v (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin N,
          HasDerivWithinAt (fun τ ↦ x τ i) (v t i) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin N,
          HasDerivWithinAt (fun τ ↦ v τ i) (discreteFuzzyForce φ q (x t) (v t) i)
            (Set.Icc 0 T) t) :=
  ⟨fun h ↦ ⟨h.init_pos, h.init_vel, h.contDiffOn_pos, h.contDiffOn_vel, h.deriv_pos, h.deriv_vel⟩,
    fun ⟨hp, hv, hcp, hcv, hdp, hdv⟩ ↦ ⟨hp, hv, hcp, hcv, hdp, hdv⟩⟩

/-- Ballistic co-moving trajectories `(t ↦ x₀ + t • u, t ↦ u)` with common velocity `u` solve
`IsDiscreteFuzzySolution` for all parameters `(φ, q, T)`. -/
theorem isDiscreteFuzzySolution_ballistic {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (q T : ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    IsDiscreteFuzzySolution φ q T x₀ (fun _ ↦ u)
      (fun t i ↦ x₀ i + t • u) (fun _ _ ↦ u) where
  init_pos := by ext i; simp
  init_vel := rfl
  contDiffOn_pos := (contDiff_pi.mpr fun i ↦
    contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  contDiffOn_vel := contDiffOn_const
  deriv_pos t _ i := by
    simpa using (((hasDerivAt_id t).smul_const u).const_add (x₀ i)).hasDerivWithinAt
  deriv_vel t _ _ := by
    rw [discreteFuzzyForce_const_vel]; exact hasDerivWithinAt_const t (Set.Icc 0 T) u

/-- Positive nontrivial witness for `IsDiscreteFuzzySolution` on the nontrivial carrier
`Fin 2 → EuclideanSpace ℝ (Fin 1)` with nonzero velocity. -/
theorem exists_nontrivial_isDiscreteFuzzySolution :
    ∃ (x₀ v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      v₀ ≠ 0 ∧ IsDiscreteFuzzySolution (canonicalFuzzyKernel 1 1) 1 1 x₀ v₀ x v := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine ⟨0, fun _ ↦ u, fun t _ ↦ 0 + t • u, fun _ _ ↦ u, fun h ↦ ?_,
    isDiscreteFuzzySolution_ballistic _ 1 1 0 u⟩
  have h0 := congrArg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (f 0) 0) h; simp [u] at h0

/-- Negative witness for `IsDiscreteFuzzySolution` on the nontrivial carrier
`Fin 2 → EuclideanSpace ℝ (Fin 1)`: keeping positions frozen at `0` while velocities equal a
nonzero constant violates `deriv_pos` on `[0, 1]`. -/
theorem not_isDiscreteFuzzySolution_frozen_pos (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (q : ℝ) :
    ¬ IsDiscreteFuzzySolution φ q 1 (0 : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (fun _ ↦ EuclideanSpace.single 0 1) (fun _ ↦ 0)
      (fun _ _ ↦ EuclideanSpace.single 0 1) := by
  intro hsol
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hd₁ : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) u (Set.Icc 0 1) 0 :=
    hsol.deriv_pos 0 ⟨le_rfl, zero_le_one⟩ 0
  have hd₀ : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 (Set.Icc 0 1) 0 :=
    hasDerivWithinAt_const 0 (Set.Icc 0 1) 0
  have hclm := (uniqueDiffOn_Icc zero_lt_one).eq ⟨le_rfl, zero_le_one⟩ hd₁ hd₀
  have heq : u = 0 := by simpa using DFunLike.congr_fun hclm 1
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq; simp [u] at h0

private lemma nonneg_of_hasDerivWithinAt_Icc_right {b d : ℝ} {h : ℝ → ℝ} (hb : 0 < b)
    (hd : HasDerivWithinAt h d (Set.Icc 0 b) b) (hmax : ∀ τ ∈ Set.Icc 0 b, h τ ≤ h b) :
    0 ≤ d := by
  have hsub : Set.Ico 0 b ⊆ Set.Icc 0 b \ {b} := fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.le⟩, hτ.2.ne⟩
  have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono b hsub)
  have : (𝓝[Set.Ico 0 b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hb.ne]; exact ⟨hb.le, le_rfl⟩)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  dsimp only [slope]; simp only [vsub_eq_sub, smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hτ.2.le))
    (sub_nonpos.mpr (hmax τ ⟨hτ.1, hτ.2.le⟩))

/-- Velocity convex-hull invariance: along any solution of `IsDiscreteFuzzySolution` with
nonnegative perception kernel `φ` and `0 < q`, the convex hull of particle velocities at each time
`t ∈ [0, T]` is contained in the initial velocity convex hull `convexHull ℝ (Set.range v₀)`. -/
theorem convexHull_vel_subset_of_isDiscreteFuzzySolution {d N : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ u, 0 ≤ φ u) {q T : ℝ} (hq : 0 < q)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteFuzzySolution φ q T x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    convexHull ℝ (Set.range (v t)) ⊆ convexHull ℝ (Set.range v₀) := by
  by_cases hN : N = 0
  · subst hN
    simp
  · have : NeZero N := ⟨hN⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hsol.init_vel]
    · refine convexHull_min ?_ (convex_convexHull ℝ (Set.range v₀))
      rintro _ ⟨i₁, rfl⟩
      have hK_closed : IsClosed (convexHull ℝ (Set.range v₀)) :=
        ((Set.finite_range v₀).isCompact_convexHull ℝ).isClosed
      by_contra hnotMem
      obtain ⟨ℓ, u, hℓ_lt, hu_lt⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range v₀)) hK_closed hnotMem
      have hv₀_lt : ∀ j : Fin N, ℓ (v₀ j) < u := fun j ↦
        hℓ_lt (v₀ j) (subset_convexHull ℝ (Set.range v₀) ⟨j, rfl⟩)
      set ε : ℝ := (ℓ (v t i₁) - u) / (2 * t)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hu_lt) (by positivity)
      let g : Fin N → ℝ → ℝ := fun j τ ↦ ℓ (v τ j) - u - ε * τ
      let M : ℝ → ℝ := Finset.univ.sup' Finset.univ_nonempty g
      have hv_cont : ContinuousOn v (Set.Icc 0 t) :=
        hsol.contDiffOn_vel.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
      have hg_cont : ∀ j : Fin N, ContinuousOn (g j) (Set.Icc 0 t) := fun j ↦ by
        have hj_c : ContinuousOn (fun τ ↦ ℓ (v τ j)) (Set.Icc 0 t) :=
          (ℓ.continuous.comp
            (continuous_apply j : Continuous fun f : Fin N → EuclideanSpace ℝ (Fin d) ↦ f j))
            |>.comp_continuousOn hv_cont
        exact (hj_c.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
      have hM_cont : ContinuousOn M (Set.Icc 0 t) :=
        ContinuousOn.finset_sup' Finset.univ_nonempty fun j _ ↦ hg_cont j
      obtain ⟨t_star, ht_star, hM_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨t, ht_pos.le, le_rfl⟩ hM_cont
      obtain ⟨i_star, -, hi_star_eq⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin N ↦ g j t_star)
      have hmax : ∀ τ ∈ Set.Icc 0 t, ∀ j : Fin N, g j τ ≤ g i_star t_star := fun τ hτ j ↦ by
        have hsup_le : M τ ≤ M t_star := hM_max hτ
        simp only [M, Finset.sup'_apply] at hsup_le
        exact (Finset.le_sup' (fun k : Fin N ↦ g k τ) (Finset.mem_univ j)).trans
          (hsup_le.trans_eq hi_star_eq)
      have hgt₁ : 0 < g i₁ t := by dsimp only [g, ε]; field_simp [ht_pos.ne']; linarith
      have hgt_star : 0 < g i_star t_star := hgt₁.trans_le (hmax t ⟨ht_pos.le, le_rfl⟩ i₁)
      have ht_star_pos : 0 < t_star := by
        rcases eq_or_lt_of_le ht_star.1 with h0 | hpos
        · exfalso
          have hg0 : g i_star 0 < 0 := by
            simp only [g, mul_zero, sub_zero, hsol.init_vel]
            exact sub_neg.mpr (hv₀_lt i_star)
          rw [← h0] at hgt_star
          linarith
        · exact hpos
      have hspace : ∀ j : Fin N, ℓ (v t_star j) ≤ ℓ (v t_star i_star) := fun j ↦ by
        have hj := hmax t_star ht_star j
        dsimp only [g] at hj
        linarith
      have hforce_le : ℓ (discreteFuzzyForce φ q (x t_star) (v t_star) i_star) ≤ 0 := by
        rw [discreteFuzzyForce_def, ℓ.map_smul, map_sum]
        simp only [smul_eq_mul, ℓ.map_smul, ℓ.map_sub, neg_mul]
        refine neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hq.le)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ballKernelWeight_nonneg hφ _ _ _)
            (sub_nonneg.mpr (hspace j))))
      have ht_star_T : t_star ∈ Set.Icc 0 T := ⟨ht_star.1, ht_star.2.trans ht.2⟩
      have hderiv_g : HasDerivWithinAt (g i_star)
          (ℓ (discreteFuzzyForce φ q (x t_star) (v t_star) i_star) - ε)
          (Set.Icc 0 t_star) t_star := by
        have hv_d := (ℓ.hasFDerivAt.comp_hasDerivWithinAt t_star
          (hsol.deriv_vel t_star ht_star_T i_star)).mono (Set.Icc_subset_Icc_right ht_star_T.2)
        have ht_d : HasDerivWithinAt (fun τ ↦ ε * τ) ε (Set.Icc 0 t_star) t_star := by
          simpa using ((hasDerivAt_id t_star).const_mul ε).hasDerivWithinAt
        exact (hv_d.sub_const u).sub ht_d
      have hge0 := nonneg_of_hasDerivWithinAt_Icc_right ht_star_pos hderiv_g
        fun τ hτ ↦ hmax τ ⟨hτ.1, hτ.2.trans ht_star.2⟩ i_star
      linarith

/-- Uniform $\ell^\infty$ velocity bound `‖v t‖ ≤ ‖v₀‖` along any solution of
`IsDiscreteFuzzySolution` with nonnegative perception kernel `φ` and `0 < q`. -/
theorem norm_vel_le_of_isDiscreteFuzzySolution {d N : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ u, 0 ≤ φ u) {q T : ℝ} (hq : 0 < q)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteFuzzySolution φ q T x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖v t‖ ≤ ‖v₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v₀)).mpr fun i ↦ ?_
  have hsub : convexHull ℝ (Set.range v₀) ⊆ Metric.closedBall 0 ‖v₀‖ := by
    refine convexHull_min ?_ (convex_closedBall 0 ‖v₀‖)
    rintro _ ⟨j, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_pi_norm v₀ j
  have hmem := hsub (convexHull_vel_subset_of_isDiscreteFuzzySolution hφ hq hsol ht
    (subset_convexHull ℝ (Set.range (v t)) ⟨i, rfl⟩))
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Time-dependent $\ell^\infty$ position bound `‖x t‖ ≤ ‖x₀‖ + t * ‖v₀‖` along any solution of
`IsDiscreteFuzzySolution` with nonnegative perception kernel `φ` and `0 < q`. -/
theorem norm_pos_le_add_mul_time_of_isDiscreteFuzzySolution {d N : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ u, 0 ≤ φ u) {q T : ℝ} (hq : 0 < q)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteFuzzySolution φ q T x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x t‖ ≤ ‖x₀‖ + t * ‖v₀‖ := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg x₀)
    (mul_nonneg ht.1 (norm_nonneg v₀)))).mpr fun i ↦ ?_
  have hdisp := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ hsol.deriv_pos τ hτ i)
    (fun τ hτ ↦ (norm_le_pi_norm (v τ) i).trans
      (norm_vel_le_of_isDiscreteFuzzySolution hφ hq hsol hτ))
    h0_mem ht
  rw [hsol.init_pos, sub_zero, Real.norm_of_nonneg ht.1, mul_comm] at hdisp
  linarith [norm_le_pi_norm x₀ i, norm_sub_norm_le (x t i) (x₀ i)]

/-- Uniform $\ell^\infty$ position bound `‖x t‖ ≤ ‖x₀‖ + T * ‖v₀‖` on `[0, T]` along any solution
of `IsDiscreteFuzzySolution` with nonnegative perception kernel `φ` and `0 < q`. -/
theorem norm_pos_le_of_isDiscreteFuzzySolution {d N : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ u, 0 ≤ φ u) {q T : ℝ} (hq : 0 < q)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteFuzzySolution φ q T x₀ v₀ x v)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖x t‖ ≤ ‖x₀‖ + T * ‖v₀‖ :=
  (norm_pos_le_add_mul_time_of_isDiscreteFuzzySolution hφ hq hsol ht).trans (by
    have := ht.2; gcongr)

private def clampCoord (R s : ℝ) : ℝ := max (-R) (min R s)

private lemma abs_clampCoord_le {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : |clampCoord R s| ≤ R := by
  unfold clampCoord; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left R s)⟩

private lemma clampCoord_eq_self {R s : ℝ} (hs : |s| ≤ R) : clampCoord R s = s := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  unfold clampCoord; rw [min_eq_right hhi, max_eq_right hlo]

private lemma abs_clampCoord_sub_le (R a b : ℝ) :
    |clampCoord R a - clampCoord R b| ≤ |a - b| := by
  unfold clampCoord
  rcases min_cases R a with ⟨hm₁, _⟩ | ⟨hm₁, _⟩ <;>
    rcases min_cases R b with ⟨hm₂, _⟩ | ⟨hm₂, _⟩ <;> rw [hm₁, hm₂] <;>
    rcases max_cases (-R) (if hm₁_c : R ≤ a then R else a) with _ | _ <;> grind

private def clampVec {d : ℕ} (R : ℝ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ clampCoord R (u.ofLp k)

private lemma clampVec_eq_self {d : ℕ} {R : ℝ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) :
    clampVec R u = u := by
  ext k; exact clampCoord_eq_self (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u k).trans hu)

private lemma norm_clampVec_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (u : EuclideanSpace ℝ (Fin d)) :
    ‖clampVec R u‖ ≤ Real.sqrt d * R := by
  have hsq : ‖clampVec R u‖ ^ 2 ≤ (Real.sqrt d * R) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ k : Fin d, (clampVec R u).ofLp k ^ 2
        ≤ ∑ _k : Fin d, R ^ 2 := Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr (by
          rw [abs_of_nonneg hR]; exact abs_clampCoord_le hR (u.ofLp k))
      _ = (d : ℝ) * R ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg d) hR)

private lemma norm_clampVec_sub_le {d : ℕ} (R : ℝ) (u w : EuclideanSpace ℝ (Fin d)) :
    ‖clampVec R u - clampVec R w‖ ≤ ‖u - w‖ := by
  have hsq : ‖clampVec R u - clampVec R w‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    exact sq_le_sq.mpr (abs_clampCoord_sub_le R (u.ofLp k) (w.ofLp k))
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private abbrev ParticleState (d N : ℕ) : Type :=
  (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))

private def truncDiscreteForce {d N : ℕ} (R : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  -(q⁻¹) • ∑ j : Fin N,
    ballKernelWeight φ (x i) (discreteFuzzyRadius φ q x (x i)) (x j) •
      (clampVec R (v i) - clampVec R (v j))

private lemma truncDiscreteForce_eq_of_norm_le {d N : ℕ} {R : ℝ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {v : Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ R) :
    truncDiscreteForce R φ q x v = discreteFuzzyForce φ q x v := by
  ext i : 1; rw [truncDiscreteForce, discreteFuzzyForce_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [clampVec_eq_self ((norm_le_pi_norm v i).trans hv),
    clampVec_eq_self ((norm_le_pi_norm v j).trans hv)]

private def truncParticleField {d N : ℕ} (R : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) (q : ℝ)
    (st : ParticleState d N) : ParticleState d N :=
  (st.2, truncDiscreteForce R φ q st.1 st.2)

private lemma exists_lipschitzWith_truncParticleField {d N : ℕ} [NeZero d] [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q R : ℝ}
    (hq₀ : 0 < q) (hqN : q ≤ (N : ℝ)) (hR : 0 ≤ R) :
    ∃ L : ℝ≥0,
      LipschitzWith L (truncParticleField R φ q : ParticleState d N → ParticleState d N) := by
  set Cw : ℝ := 8 * hφ.supBound * MeasureTheory.shellCapConst d σ
  have hCw_nn : 0 ≤ Cw :=
    mul_nonneg (mul_nonneg (by norm_num) hφ.supBound_nonneg)
      (MeasureTheory.shellCapConst_nonneg d σ)
  set K : ℝ := max 1 (q⁻¹ * (N : ℝ) * (2 * Cw * (N : ℝ) * Real.sqrt d * R + 2))
  have hK_nn : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  refine ⟨Knn, LipschitzWith.of_dist_le_mul fun st st' ↦ ?_⟩
  have hfst : dist st.1 st'.1 ≤ dist st st' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd : dist st.2 st'.2 ≤ dist st st' := by rw [Prod.dist_eq]; exact le_max_right _ _
  change dist (st.2, truncDiscreteForce R φ q st.1 st.2)
      (st'.2, truncDiscreteForce R φ q st'.1 st'.2) ≤ K * dist st st'
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc dist st.2 st'.2 ≤ 1 * dist st st' := by rw [one_mul]; exact hsnd
      _ ≤ K * dist st st' := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · rw [dist_pi_le_iff (mul_nonneg hK_nn dist_nonneg)]
    intro i
    dsimp only [truncDiscreteForce]
    rw [dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hq₀), ← Finset.sum_sub_distrib]
    have hsum_dist : ∑ k : Fin N, dist (st.1 k) (st'.1 k) ≤ (N : ℝ) * dist st st' := by
      calc ∑ k : Fin N, dist (st.1 k) (st'.1 k)
          ≤ ∑ _k : Fin N, dist st.1 st'.1 :=
            Finset.sum_le_sum fun k _ ↦ dist_le_pi_dist st.1 st'.1 k
        _ = (N : ℝ) * dist st.1 st'.1 := by simp
        _ ≤ (N : ℝ) * dist st st' := mul_le_mul_of_nonneg_left hfst (Nat.cast_nonneg N)
    let term : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦
      ballKernelWeight φ (st.1 i) (discreteFuzzyRadius φ q st.1 (st.1 i)) (st.1 j) •
          (clampVec R (st.2 i) - clampVec R (st.2 j)) -
        ballKernelWeight φ (st'.1 i) (discreteFuzzyRadius φ q st'.1 (st'.1 i)) (st'.1 j) •
          (clampVec R (st'.2 i) - clampVec R (st'.2 j))
    have hsplit : ∀ (a b : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)),
        a • y₁ - b • y₂ = (a - b) • y₁ + b • (y₁ - y₂) := fun a b y₁ y₂ ↦ by
      rw [sub_smul, smul_sub, sub_add_sub_cancel]
    have hterm : ∀ j : Fin N,
        ‖term j‖ ≤ (2 * Cw * (N : ℝ) * Real.sqrt d * R + 2) * dist st st' := fun j ↦ by
      set w₁ := ballKernelWeight φ (st.1 i) (discreteFuzzyRadius φ q st.1 (st.1 i)) (st.1 j)
      set w₂ := ballKernelWeight φ (st'.1 i) (discreteFuzzyRadius φ q st'.1 (st'.1 i)) (st'.1 j)
      set u₁ := clampVec R (st.2 i) - clampVec R (st.2 j)
      set u₂ := clampVec R (st'.2 i) - clampVec R (st'.2 j)
      have hw_diff : |w₁ - w₂| ≤ Cw * ((N : ℝ) * dist st st') :=
        (abs_ballKernelWeight_discreteFuzzyRadius_sub_le hφ hq₀ hqN st.1 st'.1 i j).trans
          (mul_le_mul_of_nonneg_left hsum_dist hCw_nn)
      have hu₁_norm : ‖u₁‖ ≤ 2 * (Real.sqrt d * R) := by
        calc ‖clampVec R (st.2 i) - clampVec R (st.2 j)‖
            ≤ ‖clampVec R (st.2 i)‖ + ‖clampVec R (st.2 j)‖ := norm_sub_le _ _
          _ ≤ Real.sqrt d * R + Real.sqrt d * R :=
              add_le_add (norm_clampVec_le hR _) (norm_clampVec_le hR _)
          _ = 2 * (Real.sqrt d * R) := by ring
      have hw₂_abs : |w₂| ≤ 1 := by
        rw [abs_of_nonneg (ballKernelWeight_nonneg hφ.nonneg _ _ _)]
        exact ballKernelWeight_le_one hφ _ _ _
      have hu_diff : ‖u₁ - u₂‖ ≤ 2 * dist st st' := by
        have hrew : u₁ - u₂ = (clampVec R (st.2 i) - clampVec R (st'.2 i)) -
            (clampVec R (st.2 j) - clampVec R (st'.2 j)) := sub_sub_sub_comm _ _ _ _
        rw [hrew]
        calc ‖(clampVec R (st.2 i) - clampVec R (st'.2 i)) -
              (clampVec R (st.2 j) - clampVec R (st'.2 j))‖
            ≤ ‖clampVec R (st.2 i) - clampVec R (st'.2 i)‖ +
                ‖clampVec R (st.2 j) - clampVec R (st'.2 j)‖ := norm_sub_le _ _
          _ ≤ ‖st.2 i - st'.2 i‖ + ‖st.2 j - st'.2 j‖ :=
              add_le_add (norm_clampVec_sub_le R _ _) (norm_clampVec_sub_le R _ _)
          _ ≤ dist st.2 st'.2 + dist st.2 st'.2 := by
              simp only [← dist_eq_norm]
              exact add_le_add (dist_le_pi_dist st.2 st'.2 i) (dist_le_pi_dist st.2 st'.2 j)
          _ ≤ 2 * dist st st' := by linarith [hsnd]
      change ‖w₁ • u₁ - w₂ • u₂‖ ≤ _
      rw [hsplit w₁ w₂ u₁ u₂]
      calc ‖(w₁ - w₂) • u₁ + w₂ • (u₁ - u₂)‖
          ≤ ‖(w₁ - w₂) • u₁‖ + ‖w₂ • (u₁ - u₂)‖ := norm_add_le _ _
        _ = |w₁ - w₂| * ‖u₁‖ + |w₂| * ‖u₁ - u₂‖ := by simp [norm_smul, Real.norm_eq_abs]
        _ ≤ (Cw * ((N : ℝ) * dist st st')) * (2 * (Real.sqrt d * R)) + 1 * (2 * dist st st') :=
            add_le_add (mul_le_mul hw_diff hu₁_norm (norm_nonneg _)
              (mul_nonneg hCw_nn (mul_nonneg (Nat.cast_nonneg N) dist_nonneg)))
              (mul_le_mul hw₂_abs hu_diff (norm_nonneg _) zero_le_one)
        _ = (2 * Cw * (N : ℝ) * Real.sqrt d * R + 2) * dist st st' := by ring
    calc q⁻¹ * ‖∑ j : Fin N, term j‖
        ≤ q⁻¹ * ∑ j : Fin N, ‖term j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ term) (inv_nonneg.mpr hq₀.le)
      _ ≤ q⁻¹ * ∑ _j : Fin N, (2 * Cw * (N : ℝ) * Real.sqrt d * R + 2) * dist st st' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (inv_nonneg.mpr hq₀.le)
      _ = (q⁻¹ * (N : ℝ) * (2 * Cw * (N : ℝ) * Real.sqrt d * R + 2)) * dist st st' := by
          simp [mul_assoc]
      _ ≤ K * dist st st' := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Global existence of a classical $C^1$ trajectory `(x, v)` solving `IsDiscreteFuzzySolution` on
`[0, T]` for any initial configuration `(x₀, v₀)`, positive threshold `0 < q` (with `q ≤ N`
whenever `N ≠ 0`), and fuzzy perception kernel `φ`. -/
theorem exists_isDiscreteFuzzySolution {d N : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q : ℝ}
    (hq₀ : 0 < q) (hqN : N ≠ 0 → q ≤ (N : ℝ)) (T : ℝ)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsDiscreteFuzzySolution φ q T x₀ v₀ x v := by
  by_cases hN : N = 0
  · subst hN; exact ⟨fun _ ↦ x₀, fun _ ↦ v₀, Subsingleton.elim _ _, Subsingleton.elim _ _,
      contDiffOn_const, contDiffOn_const, fun _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  · by_cases hd : d = 0
    · subst hd
      refine ⟨fun _ ↦ x₀, fun _ ↦ v₀, rfl, rfl, contDiffOn_const, contDiffOn_const,
        fun t _ i ↦ ?_, fun t _ i ↦ ?_⟩
      · rw [Subsingleton.elim (v₀ i) 0]; exact hasDerivWithinAt_const t (Set.Icc 0 T) (x₀ i)
      · rw [Subsingleton.elim (discreteFuzzyForce φ q x₀ v₀ i) 0]
        exact hasDerivWithinAt_const t (Set.Icc 0 T) (v₀ i)
    · have : NeZero N := ⟨hN⟩
      have : NeZero d := ⟨hd⟩
      set R : ℝ := ‖v₀‖ + 1
      obtain ⟨L, hLip⟩ :=
        exists_lipschitzWith_truncParticleField hφ hq₀ (hqN hN) (by positivity : 0 ≤ R)
      let st : ℝ → ParticleState d N :=
        ODE.globalSolution (truncParticleField R φ q) hLip (x₀, v₀)
      let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (st t).1
      let v : ℝ → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ (st t).2
      have hst0 : st 0 = (x₀, v₀) := ODE.globalSolution_zero _ hLip (x₀, v₀)
      have hx0 : x 0 = x₀ := congrArg Prod.fst hst0
      have hv0 : v 0 = v₀ := congrArg Prod.snd hst0
      have hst_deriv : ∀ t : ℝ, HasDerivAt st (truncParticleField R φ q (st t)) t :=
        ODE.hasDerivAt_globalSolution _ hLip (x₀, v₀)
      have hx_deriv : ∀ t : ℝ, HasDerivAt x (v t) t := fun t ↦ (hst_deriv t).fst
      have hv_deriv : ∀ t : ℝ, HasDerivAt v (truncDiscreteForce R φ q (x t) (v t)) t :=
        fun t ↦ (hst_deriv t).snd
      have hv_cont : Continuous v :=
        continuous_snd.comp (ODE.continuous_globalSolution_apply _ hLip (x₀, v₀))
      have hx_c1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (hx_deriv t).differentiableAt,
          by simpa [funext fun t ↦ (hx_deriv t).deriv] using hv_cont⟩
      have hF_cont : Continuous fun t ↦ truncDiscreteForce R φ q (x t) (v t) :=
        continuous_snd.comp (hLip.continuous.comp
          (ODE.continuous_globalSolution_apply _ hLip (x₀, v₀)))
      have hv_c1 : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (hv_deriv t).differentiableAt,
          by simpa [funext fun t ↦ (hv_deriv t).deriv] using hF_cont⟩
      have hsol_of_bound : ∀ {S : ℝ}, (∀ τ ∈ Set.Icc 0 S, ‖v τ‖ ≤ R) →
          IsDiscreteFuzzySolution φ q S x₀ v₀ x v := fun {S} hbound ↦
        { init_pos := hx0, init_vel := hv0
          contDiffOn_pos := hx_c1.contDiffOn, contDiffOn_vel := hv_c1.contDiffOn
          deriv_pos := fun t _ i ↦ (((ContinuousLinearMap.proj i :
            (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] _).hasFDerivAt.comp_hasDerivAt t
            (hx_deriv t)).hasDerivWithinAt)
          deriv_vel := fun t ht i ↦ by
            have hpt := ((ContinuousLinearMap.proj i :
              (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] _).hasFDerivAt.comp_hasDerivAt t
              (hv_deriv t)).hasDerivWithinAt (s := Set.Icc 0 S)
            rwa [truncDiscreteForce_eq_of_norm_le φ q (x t) (hbound t ht)] at hpt }
      have hv_le_all : ∀ t₁ : ℝ, 0 ≤ t₁ → ‖v t₁‖ ≤ R := by
        intro t₁ ht₁
        set B : Set ℝ := {τ ∈ Set.Icc 0 t₁ | ‖v₀‖ + 1 / 2 ≤ ‖v τ‖}
        by_cases hB : B.Nonempty
        · exfalso
          have hB_closed : IsClosed B :=
            isClosed_Icc.inter (isClosed_le continuous_const hv_cont.norm)
          have hB_bdd : BddBelow B := ⟨0, fun _ hτ ↦ hτ.1.1⟩
          set t_star := sInf B
          have ht_star_mem : t_star ∈ B := hB_closed.csInf_mem hB hB_bdd
          have ht_star_pos : 0 < t_star := by
            rcases eq_or_lt_of_le ht_star_mem.1.1 with h0 | hpos
            · exfalso; have hge := ht_star_mem.2; rw [← h0, hv0] at hge; linarith
            · exact hpos
          have hlt_before : ∀ τ ∈ Set.Ico 0 t_star, ‖v τ‖ ≤ ‖v₀‖ + 1 / 2 := fun τ hτ ↦ by
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge
              (csInf_le hB_bdd ⟨⟨hτ.1, hτ.2.le.trans ht_star_mem.1.2⟩, hgt.le⟩) hτ.2
          have hle_at_star : ‖v t_star‖ ≤ ‖v₀‖ + 1 / 2 := by
            have : (𝓝[Set.Ico 0 t_star] t_star).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp (by
                rw [closure_Ico ht_star_pos.ne]; exact ⟨ht_star_pos.le, le_rfl⟩)
            refine le_of_tendsto (hv_cont.norm.continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ico 0 t_star))) ?_
            filter_upwards [self_mem_nhdsWithin] with τ hτ using hlt_before τ hτ
          have hbound_star : ∀ τ ∈ Set.Icc 0 t_star, ‖v τ‖ ≤ R := fun τ hτ ↦ by
            rcases lt_or_eq_of_le hτ.2 with hlt | rfl
            · exact (hlt_before τ ⟨hτ.1, hlt⟩).trans (by dsimp only [R]; linarith)
            · exact hle_at_star.trans (by dsimp only [R]; linarith)
          have hle_v₀ := norm_vel_le_of_isDiscreteFuzzySolution hφ.nonneg hq₀
            (hsol_of_bound hbound_star) ⟨ht_star_pos.le, le_rfl⟩
          linarith [ht_star_mem.2]
        · rw [Set.not_nonempty_iff_eq_empty] at hB
          by_contra hgt; push Not at hgt
          have hmem : t₁ ∈ B := ⟨⟨ht₁, le_rfl⟩, by dsimp only [R] at hgt; linarith⟩
          rw [hB] at hmem; exact hmem
      exact ⟨x, v, hsol_of_bound fun τ hτ ↦ hv_le_all τ hτ.1⟩

/-- Uniqueness on `[0, T]` of classical $C^1$ solutions to `IsDiscreteFuzzySolution`: any two
solutions sharing the initial configuration `(x₀, v₀)` agree identically on `Set.Icc 0 T`. -/
theorem IsDiscreteFuzzySolution.unique_on_Icc {d N : ℕ} {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {q T : ℝ}
    (hq₀ : 0 < q) (hqN : N ≠ 0 → q ≤ (N : ℝ))
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x₁ v₁ x₂ v₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsDiscreteFuzzySolution φ q T x₀ v₀ x₁ v₁)
    (h₂ : IsDiscreteFuzzySolution φ q T x₀ v₀ x₂ v₂) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) ∧ Set.EqOn v₁ v₂ (Set.Icc 0 T) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · by_cases hd : d = 0
    · subst hd; exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
    · rcases lt_or_ge T 0 with hT_neg | hT_nn
      · simp [Set.Icc_eq_empty (not_le_of_gt hT_neg)]
      · have : NeZero N := ⟨hN⟩
        have : NeZero d := ⟨hd⟩
        set R : ℝ := ‖v₀‖ + 1
        obtain ⟨L, hLip⟩ :=
          exists_lipschitzWith_truncParticleField hφ hq₀ (hqN hN) (by positivity : 0 ≤ R)
        have hderiv_of_sol : ∀ {xa va : ℝ → Fin N → EuclideanSpace ℝ (Fin d)},
            IsDiscreteFuzzySolution φ q T x₀ v₀ xa va →
            ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt (fun τ ↦ (xa τ, va τ))
              (truncParticleField R φ q (xa t, va t)) (Set.Ici t) t := by
          intro xa va hsol t ht
          have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
          have hv_le : ‖va t‖ ≤ R := (norm_vel_le_of_isDiscreteFuzzySolution hφ.nonneg hq₀ hsol
            ht_Icc).trans (by dsimp only [R]; linarith)
          have hpair : HasDerivWithinAt (fun τ ↦ (xa τ, va τ))
              (va t, discreteFuzzyForce φ q (xa t) (va t)) (Set.Icc 0 T) t :=
            (hasDerivWithinAt_pi.mpr (hsol.deriv_pos t ht_Icc)).prodMk
              (hasDerivWithinAt_pi.mpr (hsol.deriv_vel t ht_Icc))
          rw [← truncDiscreteForce_eq_of_norm_le φ q (xa t) hv_le] at hpair
          exact hpair.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
        have heq := ODE_solution_unique (v := fun _ ↦ truncParticleField R φ q) (fun _ ↦ hLip)
          (h₁.contDiffOn_pos.continuousOn.prodMk h₁.contDiffOn_vel.continuousOn)
          (hderiv_of_sol h₁)
          (h₂.contDiffOn_pos.continuousOn.prodMk h₂.contDiffOn_vel.continuousOn)
          (hderiv_of_sol h₂)
          (Prod.ext (h₁.init_pos.trans h₂.init_pos.symm) (h₁.init_vel.trans h₂.init_vel.symm))
        exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

end DiscreteODESystem

/-! ### Part 3: Empirical Measures of Microscopic Solutions Solve the Kinetic Equation Weakly -/

section AtomicWeakSolutions

/-- Along any solution `(x, v)` of the microscopic fuzzy ODE system at threshold `q = η * N`
(`N ≥ 1`, `0 < η`, `0 < T`), the empirical measure curve
`t ↦ particleEmpiricalMeasure (x t) (v t)` is a measure-valued weak solution of the kinetic fuzzy
alignment equation (`IsWeakFuzzySolution`). -/
theorem isWeakFuzzySolution_particleEmpiricalMeasure {d N : ℕ} [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η T : ℝ}
    (hη₀ : 0 < η) (hT : 0 < T)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDiscreteFuzzySolution φ (η * N) T x₀ v₀ x v) :
    IsWeakFuzzySolution φ η T (particleEmpiricalMeasure x₀ v₀)
      (fun t ↦ particleEmpiricalMeasure (x t) (v t)) where
  init_eq := by rw [hsol.init_pos, hsol.init_vel]
  isProbabilityMeasure _ _ := inferInstance
  hasFiniteMoment_two t _ := hasFiniteMoment_particleEmpiricalMeasure 2 (x t) (v t)
  continuousOn_wasserstein t ht := by
    have hx_c : Tendsto x (𝓝[Set.Icc 0 T] t) (𝓝 (x t)) := hsol.contDiffOn_pos.continuousOn t ht
    have hv_c : Tendsto v (𝓝[Set.Icc 0 T] t) (𝓝 (v t)) := hsol.contDiffOn_vel.continuousOn t ht
    have hdist_tend : Tendsto (fun s ↦ ENNReal.ofReal (dist (x s) (x t) + dist (v s) (v t)))
        (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
      have hreal : Tendsto (fun s ↦ dist (x s) (x t) + dist (v s) (v t))
          (𝓝[Set.Icc 0 T] t) (𝓝 (dist (x t) (x t) + dist (v t) (v t))) :=
        (hx_c.dist tendsto_const_nhds).add (hv_c.dist tendsto_const_nhds)
      simp only [dist_self, add_zero] at hreal
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tend
      (fun _ ↦ zero_le) fun s ↦
        wassersteinEDist_particleEmpiricalMeasure_le (x s) (v s) (x t) (v t)
  isBounded_iUnion_support := by
    have hq_pos : 0 < η * (N : ℝ) := mul_pos hη₀ (Nat.cast_pos.mpr (NeZero.pos N))
    set Rx : ℝ := ‖x₀‖ + T * ‖v₀‖
    refine (Metric.isBounded_closedBall (x := (0 : PhaseSpace d)) (r := Rx + ‖v₀‖)).subset ?_
    intro z hz_union
    obtain ⟨t, ht, hz⟩ := Set.mem_iUnion₂.mp hz_union
    rw [support_particleEmpiricalMeasure] at hz
    obtain ⟨i, rfl⟩ := hz
    rw [Metric.mem_closedBall, ← phaseMk_zero]
    have hx_le : dist (x t i) 0 ≤ Rx := by
      rw [dist_zero_right]
      exact (norm_le_pi_norm (x t) i).trans
        (norm_pos_le_of_isDiscreteFuzzySolution hφ.nonneg hq_pos hsol ht)
    have hv_le : dist (v t i) 0 ≤ ‖v₀‖ := by
      rw [dist_zero_right]
      exact (norm_le_pi_norm (v t) i).trans
        (norm_vel_le_of_isDiscreteFuzzySolution hφ.nonneg hq_pos hsol ht)
    exact (dist_phaseMk_le_add (x t i) (v t i) 0 0).trans (add_le_add hx_le hv_le)
  diamX_le t ht := by
    have hq_pos : 0 < η * (N : ℝ) := mul_pos hη₀ (Nat.cast_pos.mpr (NeZero.pos N))
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hdv_tau : ∀ τ ∈ Set.Icc 0 T, ∀ i j : Fin N,
        ‖v τ i - v τ j‖ ≤ diamV (particleEmpiricalMeasure x₀ v₀) := by
      intro τ hτ i j
      rw [← dist_eq_norm, diamV_particleEmpiricalMeasure, ← convexHull_diam]
      have hconv := convexHull_vel_subset_of_isDiscreteFuzzySolution hφ.nonneg hq_pos hsol hτ
      exact Metric.dist_le_diam_of_mem (isBounded_convexHull.mpr (Set.finite_range v₀).isBounded)
        (hconv (subset_convexHull ℝ _ ⟨i, rfl⟩)) (hconv (subset_convexHull ℝ _ ⟨j, rfl⟩))
    refine diamX_particleEmpiricalMeasure_le (x t) (v t)
      (add_nonneg (diamX_nonneg _) (mul_nonneg ht.1 (diamV_nonneg _))) fun i j ↦ ?_
    have hdisp := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ x τ i - x τ j) (f' := fun τ ↦ v τ i - v τ j)
      (fun τ hτ ↦ (hsol.deriv_pos τ hτ i).sub (hsol.deriv_pos τ hτ j))
      (fun τ hτ ↦ hdv_tau τ hτ i j) h0_mem ht
    rw [hsol.init_pos, sub_zero, Real.norm_of_nonneg ht.1, mul_comm] at hdisp
    have h0_le : dist (x₀ i) (x₀ j) ≤ diamX (particleEmpiricalMeasure x₀ v₀) := by
      rw [diamX_particleEmpiricalMeasure]
      exact Metric.dist_le_diam_of_mem (Set.finite_range x₀).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
    rw [dist_eq_norm] at h0_le ⊢
    linarith [norm_sub_norm_le (x t i - x t j) (x₀ i - x₀ j)]
  diamV_le t ht := by
    have hq_pos : 0 < η * (N : ℝ) := mul_pos hη₀ (Nat.cast_pos.mpr (NeZero.pos N))
    rw [diamV_particleEmpiricalMeasure, diamV_particleEmpiricalMeasure,
      ← convexHull_diam (Set.range v₀)]
    exact Metric.diam_mono
      ((subset_convexHull ℝ (Set.range (v t))).trans
        (convexHull_vel_subset_of_isDiscreteFuzzySolution hφ.nonneg hq_pos hsol ht))
      (isBounded_convexHull.mpr (Set.finite_range v₀).isBounded)
  weak_eq ψ hψ := by
    let f : ℝ → Measure (PhaseSpace d) := fun t ↦ particleEmpiricalMeasure (x t) (v t)
    let z : Fin N → ℝ → PhaseSpace d := fun i τ ↦ phaseMk (x τ i) (v τ i)
    let G : ℝ → ℝ := fun τ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ψ (τ, z i τ)
    let I : ℝ → ℝ := fun τ ↦ ∫ w, fderiv ℝ ψ (τ, w) (1, phaseVelocity φ η (f τ) w) ∂(f τ)
    have hz_c1 : ∀ i : Fin N, ContDiffOn ℝ 1 (z i) (Set.Icc 0 T) := fun i ↦
      (phaseMkCLM d).contDiff.comp_contDiffOn
        ((((ContinuousLinearMap.proj i :
          (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] _).contDiff.comp_contDiffOn
          hsol.contDiffOn_pos)).prodMk
          (((ContinuousLinearMap.proj i :
            (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] _).contDiff.comp_contDiffOn
            hsol.contDiffOn_vel)))
    have hG_c1 : ContDiffOn ℝ 1 G (Set.Icc 0 T) :=
      contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
        hψ.contDiff.comp_contDiffOn (contDiffOn_id.prodMk (hz_c1 i)))
    have hG_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt G (I τ) (Set.Icc 0 T) τ := by
      intro τ hτ
      have hterm : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ ψ (s, z i s))
          (fderiv ℝ ψ (τ, z i τ) (1, phaseVelocity φ η (f τ) (z i τ))) (Set.Icc 0 T) τ := by
        intro i
        have hzi : HasDerivWithinAt (z i)
            (phaseVelocity φ η (f τ) (z i τ)) (Set.Icc 0 T) τ := by
          have hraw := (phaseMkCLM d).hasFDerivAt.comp_hasDerivWithinAt τ
            ((hsol.deriv_pos τ hτ i).prodMk (hsol.deriv_vel τ hτ i))
          simpa [Function.comp_def, z, f, phaseVelocity_def, discreteFuzzyForce_eq_fuzzyForce]
            using hraw
        exact ((hψ.contDiff.differentiable one_ne_zero
          (τ, z i τ)).hasFDerivAt).comp_hasDerivWithinAt
          τ ((hasDerivWithinAt_id τ (Set.Icc 0 T)).prodMk hzi)
      simpa only [G, I, f, z, integral_particleEmpiricalMeasure, smul_eq_mul] using
        (HasDerivWithinAt.fun_sum fun i _ ↦ hterm i).const_mul (N : ℝ)⁻¹
    have hI_cont : ContinuousOn I (Set.Icc 0 T) :=
      (hG_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).congr fun τ hτ ↦
        ((hG_deriv τ hτ).derivWithin (uniqueDiffOn_Icc hT τ hτ)).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hG_c1.continuousOn
      (fun τ hτ ↦ (hG_deriv τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
      (hI_cont.intervalIntegrable_of_Icc hT.le)
    obtain ⟨T', hT', hvan⟩ := hψ.vanish_near_end
    have hGT : G T = 0 := by simp [G, hvan T hT'.le]
    have hG0 : G 0 = ∫ w, ψ (0, w) ∂(particleEmpiricalMeasure x₀ v₀) := by
      simp [G, z, hsol.init_pos, hsol.init_vel]
    rw [hftc, hGT, hG0, zero_sub]

/-- Combined particle-level existence and kinetic bridge: for `N ≥ 1`, `0 < η ≤ 1`, `0 < T`, and
any initial particle configuration `(x₀, v₀)`, there exists a classical $C^1$ trajectory `(x, v)`
whose empirical measures form a weak solution of the kinetic fuzzy alignment equation on `[0, T]`.
-/
theorem exists_isWeakFuzzySolution_particleEmpiricalMeasure {d N : ℕ} [NeZero N] {σ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsFuzzyKernel σ φ) {η T : ℝ}
    (hη₀ : 0 < η) (hη₁ : η ≤ 1) (hT : 0 < T)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsDiscreteFuzzySolution φ (η * N) T x₀ v₀ x v ∧
        IsWeakFuzzySolution φ η T (particleEmpiricalMeasure x₀ v₀)
          (fun t ↦ particleEmpiricalMeasure (x t) (v t)) := by
  have hq₀ : 0 < η * (N : ℝ) := mul_pos hη₀ (Nat.cast_pos.mpr (NeZero.pos N))
  have hqN : η * (N : ℝ) ≤ (N : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg N) hη₁
  obtain ⟨x, v, hsol⟩ := exists_isDiscreteFuzzySolution hφ hq₀ (fun _ ↦ hqN) T x₀ v₀
  exact ⟨x, v, hsol, isWeakFuzzySolution_particleEmpiricalMeasure hφ hη₀ hT hsol⟩

/-- Counterexample refuting the unsigned kinetic alignment weak identity along a $2$-particle
microscopic trajectory on `PhaseSpace 1`: for opposite initial velocities `±e₀` at the origin with
`q = 2` and `η = 1`, the trajectory `(x, v)` solves `IsDiscreteFuzzySolution` and its empirical
measures `f t = particleEmpiricalMeasure (x t) (v t)` satisfy `IsWeakFuzzySolution`, whereas
replacing `fuzzyForce` by `-fuzzyForce` in the weak formulation fails on `[0, 1]`. -/
theorem unsigned_force_atomic_weak_solution_counterexample :
    let φ := canonicalFuzzyKernel 1 (1 / 2)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, 0]
    let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ ![(1 - Real.exp (-t)) • e₀, -((1 - Real.exp (-t)) • e₀)]
    let v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ ![Real.exp (-t) • e₀, -(Real.exp (-t) • e₀)]
    let f : ℝ → Measure (PhaseSpace 1) := fun t ↦ particleEmpiricalMeasure (x t) (v t)
    IsFuzzyKernel (1 / 2) φ ∧ IsDiscreteFuzzySolution φ 2 1 x₀ v₀ x v ∧
      IsWeakFuzzySolution φ 1 1 (particleEmpiricalMeasure x₀ v₀) f ∧
      ∃ ψ : ℝ × PhaseSpace 1 → ℝ, IsWeakTestFunction 1 ψ ∧
        ∫ t in (0 : ℝ)..1, (∫ w, fderiv ℝ ψ (t, w)
            (1, phaseMk (phaseVel w) (-fuzzyForce φ 1 (f t) w)) ∂(f t)) ≠
          -∫ w, ψ (0, w) ∂(particleEmpiricalMeasure x₀ v₀) := by
  intro φ e₀ x₀ v₀ x v f
  have hφ : IsFuzzyKernel (1 / 2) φ := isFuzzyKernel_canonicalFuzzyKernel (by norm_num)
  have hforce (t : ℝ) (i : Fin 2) : discreteFuzzyForce φ 2 (x t) (v t) i = -v t i := by
    have hw (j : Fin 2) :
        ballKernelWeight φ (x t i) (discreteFuzzyRadius φ 2 (x t) (x t i)) (x t j) = 1 :=
      ballKernelWeight_discreteFuzzyRadius_eq_one hφ (x t) (x t i) j
    rw [discreteFuzzyForce_def, Fin.sum_univ_two, hw 0, hw 1, one_smul, one_smul]
    ext k; fin_cases i <;> simp [v] <;> ring
  have ha_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ (1 - Real.exp (-t)) • e₀) :=
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)).smul contDiff_const
  have hb_c1 : ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-t) • e₀) :=
    (Real.contDiff_exp.comp contDiff_id.neg).smul contDiff_const
  have hx_c1 : ContDiff ℝ 1 x := contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [ha_c1, ha_c1.neg]
  have hv_c1 : ContDiff ℝ 1 v := contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [hb_c1, hb_c1.neg]
  have hd_exp (t : ℝ) : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hdisc : IsDiscreteFuzzySolution φ 2 1 x₀ v₀ x v :=
    { init_pos := by ext i k; fin_cases i <;> simp [x, x₀]
      init_vel := by ext i k; fin_cases i <;> simp [v, v₀]
      contDiffOn_pos := hx_c1.contDiffOn, contDiffOn_vel := hv_c1.contDiffOn
      deriv_pos := fun t _ i ↦ by
        have hd : HasDerivAt (fun τ ↦ 1 - Real.exp (-τ)) (Real.exp (-t)) t := by
          simpa using (hd_exp t).const_sub (1 : ℝ)
        fin_cases i <;>
          [simpa [x, v] using (hd.smul_const e₀).hasDerivWithinAt;
           simpa [x, v, smul_neg] using (hd.smul_const (-e₀)).hasDerivWithinAt]
      deriv_vel := fun t _ i ↦ by
        rw [hforce t i]; fin_cases i <;>
          [simpa [v, neg_smul] using ((hd_exp t).smul_const e₀).hasDerivWithinAt;
           simpa [v, neg_smul, smul_neg] using ((hd_exp t).smul_const (-e₀)).hasDerivWithinAt] }
  have hweak : IsWeakFuzzySolution φ 1 1 (particleEmpiricalMeasure x₀ v₀) f :=
    isWeakFuzzySolution_particleEmpiricalMeasure hφ zero_lt_one zero_lt_one (by simpa using hdisc)
  let bt : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let bz : ContDiffBump (0 : PhaseSpace 1) := ⟨3, 4, by norm_num, by norm_num⟩
  let L₀ : PhaseSpace 1 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (phaseVelCLM 1)
  let ψ (q : ℝ × PhaseSpace 1) : ℝ := bt q.1 * (bz q.2 * (L₀ q.2) ^ 2)
  have hψ_diff : ContDiff ℝ 1 ψ := (bt.contDiff.comp contDiff_fst).mul
    ((bz.contDiff.comp contDiff_snd).mul ((L₀.contDiff.comp contDiff_snd).pow 2))
  have hts : tsupport ψ ⊆
      Metric.closedBall (1 / 2 : ℝ) (1 / 4) ×ˢ Metric.closedBall (0 : PhaseSpace 1) 4 := by
    refine closure_minimal (fun q hq ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
    obtain ⟨hbt_nz, hbz_sq⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hq)
    have ht' : q.1 ∈ Function.support bt := hbt_nz
    have hz' : q.2 ∈ Function.support bz := (mul_ne_zero_iff.mp hbz_sq).1
    rw [bt.support_eq] at ht'; rw [bz.support_eq] at hz'
    exact ⟨Metric.ball_subset_closedBall ht', Metric.ball_subset_closedBall hz'⟩
  have hψ_test : IsWeakTestFunction 1 ψ := IsWeakTestFunction.of_compactSupport_Ioo hψ_diff
    (IsCompact.of_isClosed_subset ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      isClosed_closure hts) fun q hq ↦ by
      have hq_b : |q.1 - (1 / 2 : ℝ)| ≤ 1 / 4 := by
        simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hts hq).1
      exact ⟨⟨by linarith [(abs_le.mp hq_b).1], by linarith [(abs_le.mp hq_b).2]⟩, trivial⟩
  refine ⟨hφ, hdisc, hweak, ψ, hψ_test, fun h_unsigned ↦ ?_⟩
  let z (i : Fin 2) (t : ℝ) : PhaseSpace 1 := phaseMk (x t i) (v t i)
  let J (s t : ℝ) : ℝ := (2 : ℝ)⁻¹ * (fderiv ℝ ψ (t, z 0 t) (1, phaseMk (v t 0) (s • v t 0)) +
    fderiv ℝ ψ (t, z 1 t) (1, phaseMk (v t 1) (s • v t 1)))
  have hk_force (t : ℝ) (i : Fin 2) : fuzzyForce φ 1 (f t) (z i t) = -v t i := by
    have hbr := discreteFuzzyForce_eq_fuzzyForce φ 1 (x t) (v t) i
    simp only [one_mul, Nat.cast_ofNat] at hbr; exact hbr.symm.trans (hforce t i)
  have hJ_cont (s : ℝ) : Continuous (J s) := by
    have hterm (i : Fin 2) :
        Continuous fun t ↦ fderiv ℝ ψ (t, z i t) (1, phaseMk (v t i) (s • v t i)) := by
      have hx_i : Continuous fun t ↦ x t i := (continuous_apply i).comp hx_c1.continuous
      have hv_i : Continuous fun t ↦ v t i := (continuous_apply i).comp hv_c1.continuous
      exact ((hψ_diff.continuous_fderiv one_ne_zero).comp
        (continuous_id.prodMk ((phaseMkCLM 1).continuous.comp (hx_i.prodMk hv_i)))).clm_apply
        (continuous_const.prodMk
          ((phaseMkCLM 1).continuous.comp (hv_i.prodMk (hv_i.const_smul s))))
    exact continuous_const.mul ((hterm 0).add (hterm 1))
  have h_un : ∫ t in (0 : ℝ)..1, J 1 t = -∫ w, ψ (0, w) ∂(particleEmpiricalMeasure x₀ v₀) := by
    rw [← h_unsigned]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [f, J, z, Fin.sum_univ_two, hk_force]
  have h_si : ∫ t in (0 : ℝ)..1, J (-1) t = -∫ w, ψ (0, w) ∂(particleEmpiricalMeasure x₀ v₀) := by
    rw [← hweak.weak_eq ψ hψ_test]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [f, J, z, Fin.sum_univ_two, phaseVelocity_def, hk_force]
  have hdiff_zero : ∫ t in (0 : ℝ)..1, (J 1 t - J (-1) t) = 0 := by
    rw [intervalIntegral.integral_sub ((hJ_cont 1).intervalIntegrable 0 1)
      ((hJ_cont (-1)).intervalIntegrable 0 1), h_un, h_si, sub_self]
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      J 1 t - J (-1) t = 4 * bt t * Real.exp (-t) ^ 2 := by
    have hterm (i : Fin 2) : fderiv ℝ ψ (t, z i t) (1, phaseMk (v t i) ((1 : ℝ) • v t i)) -
        fderiv ℝ ψ (t, z i t) (1, phaseMk (v t i) ((-1 : ℝ) • v t i)) =
        4 * bt t * Real.exp (-t) ^ 2 := by
      let u : PhaseSpace 1 := phaseMk 0 ((2 : ℝ) • v t i)
      have hvec : ((1 : ℝ), phaseMk (v t i) ((1 : ℝ) • v t i)) -
          ((1 : ℝ), phaseMk (v t i) ((-1 : ℝ) • v t i)) = ((0 : ℝ), u) := by
        ext1 <;> simp [u, ← phaseMk_sub, sub_neg_eq_add, two_smul]
      rw [← (fderiv ℝ ψ (t, z i t)).map_sub, hvec]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      have hz_ball : z i t ∈ Metric.ball (0 : PhaseSpace 1) 3 := by
        rw [Metric.mem_ball, ← phaseMk_zero]
        refine (dist_phaseMk_le_add (x t i) (v t i) 0 0).trans_lt ?_
        fin_cases i <;> simp [x, v, e₀, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_pos (Real.exp_pos (-t))]
      let g (r : ℝ) : PhaseSpace 1 := z i t + r • u
      have hg_d : HasDerivAt g u 0 := by
        simpa [g, one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const u
      have hd₁ : HasDerivAt (fun r : ℝ ↦ ψ (t, g r)) (fderiv ℝ ψ (t, z i t) (0, u)) 0 := by
        have hf : HasFDerivAt ψ (fderiv ℝ ψ (t, z i t)) (t, g 0) := by
          simpa [g] using (hψ_diff.differentiable one_ne_zero (t, z i t)).hasFDerivAt
        exact hf.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk hg_d)
      have hev : (fun r : ℝ ↦ ψ (t, g r)) =ᶠ[𝓝 0]
          fun r : ℝ ↦ bt t * (L₀ (z i t) + r * L₀ u) ^ 2 := by
        have hg_c : Continuous g := continuous_const.add (continuous_id'.smul continuous_const)
        have hg0 : g 0 ∈ Metric.ball (0 : PhaseSpace 1) 3 := by simpa [g] using hz_ball
        filter_upwards [hg_c.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hg0)]
          with r hr
        simp [ψ, g, bz.one_of_mem_closedBall (Metric.ball_subset_closedBall hr),
          map_add, map_smul, smul_eq_mul]
      have hd₂ : HasDerivAt (fun r : ℝ ↦ bt t * (L₀ (z i t) + r * L₀ u) ^ 2)
          (2 * bt t * (L₀ (z i t) * L₀ u)) 0 := by
        convert ((((hasDerivAt_id' (0 : ℝ)).mul_const (L₀ u)).const_add
          (L₀ (z i t))).pow 2).const_mul (bt t) using 1; ring
      have hL : L₀ (z i t) * L₀ u = 2 * Real.exp (-t) ^ 2 := by
        fin_cases i <;> simp [L₀, z, u, v, e₀] <;> ring
      rw [hd₁.unique (hd₂.congr_of_eventuallyEq hev), hL]; ring
    dsimp only [J]; linarith [hterm 0, hterm 1]
  rw [intervalIntegral.integral_congr fun t ht ↦
    hpt t (by rwa [Set.uIcc_of_le zero_le_one] at ht)] at hdiff_zero
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, 4 * bt t * Real.exp (-t) ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one
      ((continuous_const.mul bt.continuous).mul
        ((Real.continuous_exp.comp continuous_neg).pow 2)).continuousOn
      (fun t _ ↦ mul_nonneg (mul_nonneg (by norm_num) bt.nonneg) (sq_nonneg _))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [bt.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), mul_one]; positivity
  linarith

end AtomicWeakSolutions

end Papers.arxiv_2210_05319
