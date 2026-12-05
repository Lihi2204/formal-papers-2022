module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, Jiandong Zhu, "A
   Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
   nonidentical Kuramoto oscillators", arXiv:2208.09995, https://arxiv.org/abs/2208.09995v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yushi Shi, Ting Li, and Jiandong Zhu,
"A Necessary and Sufficient Condition for Complete phase synchronization of high-dimensional
nonidentical Kuramoto oscillators", arXiv:2208.09995 (v1), https://arxiv.org/abs/2208.09995v1.
Original paper copyright (c) 2022 Yushi Shi, Ting Li, and Jiandong Zhu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2208_09995.OscillatorExamples

import Papers.arxiv_2208_09995.KuramotoFlow
import Papers.arxiv_2208_09995.LimitSets
import Papers.arxiv_2208_09995.Synchronization

/-!
# Dynamical Synchronization Analysis of Directed-Cycle Simulations (`n = 3, 4, 5`)

Dynamical synchronization and non-synchronization theorems for the five-oscillator directed-cycle
high-dimensional Kuramoto systems in dimensions $n = 3, 4, 5$ from Section 4 of Yushi Shi, Ting Li,
and Jiandong Zhu, *A Necessary and Sufficient Condition for Complete phase synchronization of
high-dimensional nonidentical Kuramoto oscillators* (`arXiv:2208.09995v1`), formalized in Lean with
standard axioms:

1. **Three-dimensional system (`n = 3, m = 5`)**: unconditional impossibility of complete phase
   synchronization for `Papers.arxiv_2208_09995.sim3Omega` under arbitrary coupling gain `k : ℝ`
   and coupling matrix `A` (in particular on `Papers.arxiv_2208_09995.directedCycle5`), and
   global existence and uniqueness of non-synchronizing unit-sphere trajectories from every
   unit-sphere initial state.
2. **Four-dimensional system (`n = 4, m = 5`)**: coordinate-sum decay `r t i 0 + r t i 3 → 0` and
   `r t i 1 + r t i 2 → 0` along trajectories approaching `freqSyncSubspace sim4Omega`, complete
   phase synchronization on `directedCycle5` for every `k > 0` under hemisphere initialization,
   explicit global trajectory witnesses starting from the pairwise-distinct off-subspace state
   `Papers.arxiv_2208_09995.sim4Init` (including `k = 9 / 10` and `k = 9 / 5`), and existence of
   an open unit semisphere of synchronizing initial states.
3. **Five-dimensional system (`n = 5, m = 5`)**: non-synchronization for the verbatim printed
   family `Papers.arxiv_2208_09995.sim5OmegaPrinted` under all coupling gains `k : ℝ`, contrasted
   with complete phase synchronization, subspace convergence, decay of the first three coordinates
   `r t i 0, r t i 1, r t i 2 → 0`, explicit global trajectory existence and uniqueness from
   `Papers.arxiv_2208_09995.sim5Init`, and open-semisphere synchronization for the sign-aligned
   family `Papers.arxiv_2208_09995.sim5Omega`.

## Main declarations

* Three-dimensional directed-cycle dynamics (`n = 3`):
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_sim3Omega`,
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_sim3Omega_directedCycle5`,
  `Papers.arxiv_2208_09995.existsUnique_trajectory_not_sync_sim3Omega`.
* Four-dimensional directed-cycle dynamics (`n = 4`):
  `Papers.arxiv_2208_09995.coord_sum_tendsto_zero_of_approachesSet_sim4Omega`,
  `Papers.arxiv_2208_09995.sim4Omega_hasCompletePhaseSync_and_coord_sum_tendsto_zero`,
  `Papers.arxiv_2208_09995.existsUnique_sim4Init_hasCompletePhaseSync`,
  `Papers.arxiv_2208_09995.existsUnique_sim4Init_hasCompletePhaseSync_nine_tenths`,
  `Papers.arxiv_2208_09995.existsUnique_sim4Init_hasCompletePhaseSync_nine_fifths`,
  `Papers.arxiv_2208_09995.exists_unitSemisphere_sim4Omega_directedCycle5`.
* Five-dimensional directed-cycle dynamics (`n = 5`):
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.not_exists_hasCompletePhaseSync_sim5OmegaPrinted_directedCycle5`,
  `Papers.arxiv_2208_09995.existsUnique_trajectory_not_sync_sim5OmegaPrinted`,
  `Papers.arxiv_2208_09995.first_three_tendsto_zero_of_approachesSet_sim5Omega`,
  `Papers.arxiv_2208_09995.sim5Omega_hasCompletePhaseSync_and_first_three_tendsto_zero`,
  `Papers.arxiv_2208_09995.existsUnique_sim5Init_hasCompletePhaseSync`,
  `Papers.arxiv_2208_09995.exists_unitSemisphere_sim5Omega_directedCycle5`.

## Source correspondence

* Section 4 (`Shi_Zhu_820.tex`, lines 443–504, Eq. `\label{eq401}`,
  Figures 1–3 at $k = 0, 2, 10$): `not_exists_hasCompletePhaseSync_sim3Omega`,
  `not_exists_hasCompletePhaseSync_sim3Omega_directedCycle5`,
  `existsUnique_trajectory_not_sync_sim3Omega`.
* Section 4 (lines 527–577, Figures 5–6 at $k = 0.9$ and $k = 1.8$):
  `coord_sum_tendsto_zero_of_approachesSet_sim4Omega`,
  `sim4Omega_hasCompletePhaseSync_and_coord_sum_tendsto_zero`,
  `existsUnique_sim4Init_hasCompletePhaseSync`,
  `existsUnique_sim4Init_hasCompletePhaseSync_nine_tenths`,
  `existsUnique_sim4Init_hasCompletePhaseSync_nine_fifths`,
  `exists_unitSemisphere_sim4Omega_directedCycle5`.
* Section 4 (lines 579–640, Eq. `\label{eqn017}`, Figures 7–9):
  `not_exists_hasCompletePhaseSync_sim5OmegaPrinted`,
  `not_exists_hasCompletePhaseSync_sim5OmegaPrinted_directedCycle5`,
  `existsUnique_trajectory_not_sync_sim5OmegaPrinted`,
  `first_three_tendsto_zero_of_approachesSet_sim5Omega`,
  `sim5Omega_hasCompletePhaseSync_and_first_three_tendsto_zero`,
  `existsUnique_sim5Init_hasCompletePhaseSync`,
  `exists_unitSemisphere_sim5Omega_directedCycle5`.

## Formalization notes

* In Section 4 (lines 581–640, Eq. `\label{eqn017}`), because the printed matrix $\Omega_5$ has
  lower-right $2 \times 2$ block $\begin{bmatrix} 0 & -2 \\ 2 & 0 \end{bmatrix}$ opposite in sign
  to $\Omega_1, \dots, \Omega_4$, the verbatim printed family `sim5OmegaPrinted` satisfies
  `freqSyncSubspace sim5OmegaPrinted = ⊥` and therefore admits no unit-sphere Kuramoto solution
  achieving complete phase synchronization for any coupling gain `k : ℝ` or network `A`
  (`not_exists_hasCompletePhaseSync_sim5OmegaPrinted`,
  `existsUnique_trajectory_not_sync_sim5OmegaPrinted`). Aligning the lower-right $2 \times 2$ block
  of $\Omega_5$ with $\begin{bmatrix} 0 & 2 \\ -2 & 0 \end{bmatrix}$ (`sim5Omega`) yields complete
  phase synchronization on `directedCycle5` for every `k > 0` together with asymptotic decay of the
  first three state components (`sim5Omega_hasCompletePhaseSync_and_first_three_tendsto_zero`,
  `existsUnique_sim5Init_hasCompletePhaseSync`).
-/

public section

namespace Papers.arxiv_2208_09995

open Filter Matrix Set Topology

/-! ### Shared Coordinate-Decay Helpers -/

section Helpers

private lemma tendsto_zero_of_approachesSet {X : Type*} [PseudoMetricSpace X]
    {x : ℝ → X} {S : Set X} {φ : X → ℝ} {C : ℝ} (hC : 0 < C)
    (hφ0 : ∀ y ∈ S, φ y = 0) (hLip : ∀ u v, |φ u - φ v| ≤ C * dist u v)
    (hx : ApproachesSet x S) :
    Tendsto (fun t ↦ φ (x t)) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [approachesSet_iff.mp hx (ε / C) (div_pos hε hC)] with t ⟨y, hyS, hdist⟩
  rw [Real.dist_eq, sub_zero, ← sub_zero (φ (x t)), ← hφ0 y hyS]
  exact (hLip (x t) y).trans_lt
    ((mul_lt_mul_of_pos_left hdist hC).trans_eq (mul_div_cancel₀ ε hC.ne'))

private lemma abs_apply_sub_le_dist {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |u j - v j| ≤ dist u v := by
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (u - v) j

private lemma tendsto_coord_zero_of_approachesSet {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))} (j : Fin n)
    (hj : ∀ y ∈ S, y j = 0) (hx : ApproachesSet x S) :
    Tendsto (fun t ↦ x t j) atTop (nhds 0) :=
  tendsto_zero_of_approachesSet zero_lt_one hj
    (fun u v ↦ by simpa only [one_mul] using abs_apply_sub_le_dist u v j) hx

private lemma tendsto_coord_add_zero_of_approachesSet {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set (EuclideanSpace ℝ (Fin n))} (j₁ j₂ : Fin n)
    (hj : ∀ y ∈ S, y j₁ + y j₂ = 0) (hx : ApproachesSet x S) :
    Tendsto (fun t ↦ x t j₁ + x t j₂) atTop (nhds 0) :=
  tendsto_zero_of_approachesSet zero_lt_two hj (fun u v ↦ by
    calc |(u j₁ + u j₂) - (v j₁ + v j₂)|
        = |(u j₁ - v j₁) + (u j₂ - v j₂)| := by ring_nf
      _ ≤ |u j₁ - v j₁| + |u j₂ - v j₂| := abs_add_le _ _
      _ ≤ dist u v + dist u v := add_le_add (abs_apply_sub_le_dist u v j₁)
          (abs_apply_sub_le_dist u v j₂)
      _ = 2 * dist u v := (two_mul _).symm) hx

end Helpers

/-! ### 1. Three-Dimensional Directed-Cycle System (`n = 3, m = 5`) -/

section Dim3Simulations

/-- For any coupling gain `k : ℝ` and adjacency matrix `A : Matrix (Fin 5) (Fin 5) ℝ`, no
unit-sphere Kuramoto solution driven by `sim3Omega` achieves complete phase synchronization. -/
theorem not_exists_hasCompletePhaseSync_sim3Omega (k : ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ) :
    ¬ ∃ r, IsKuramotoSphereSolution sim3Omega k A r ∧ HasCompletePhaseSync r :=
  not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot freqSyncSubspace_sim3Omega_eq_bot

/-- On the five-oscillator directed cycle `directedCycle5`, no unit-sphere Kuramoto solution driven
by `sim3Omega` achieves complete phase synchronization for any coupling gain `k : ℝ`. -/
theorem not_exists_hasCompletePhaseSync_sim3Omega_directedCycle5 (k : ℝ) :
    ¬ ∃ r, IsKuramotoSphereSolution sim3Omega k directedCycle5 r ∧ HasCompletePhaseSync r :=
  not_exists_hasCompletePhaseSync_sim3Omega k directedCycle5

/-- For every coupling gain `k : ℝ` and every unit-sphere initial configuration `r₀` in `ℝ³`, there
exists a unique global two-sided trajectory `r` of `kuramotoSphereField sim3Omega k directedCycle5`
starting at `r₀`, and `r` is a unit-sphere Kuramoto solution that fails to achieve complete phase
synchronization. -/
theorem existsUnique_trajectory_not_sync_sim3Omega (k : ℝ)
    {r₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hr₀ : ∀ i, ‖r₀ i‖ = 1) :
    ∃ r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3), r 0 = r₀ ∧
      IsODESolution univ (kuramotoSphereField sim3Omega k directedCycle5) r ∧
      IsKuramotoSphereSolution sim3Omega k directedCycle5 r ∧
      ¬ HasCompletePhaseSync r ∧
      ∀ r' : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3),
        r' 0 = r₀ →
        IsODESolution univ (kuramotoSphereField sim3Omega k directedCycle5) r' → r' = r := by
  obtain ⟨r, hr0, hr_ode, _, hr_sphere, hr_uniq⟩ :=
    existsUnique_isODESolution_kuramotoSphereField k directedCycle5 transpose_sim3Omega hr₀
  exact ⟨r, hr0, hr_ode, hr_sphere,
    fun hsync ↦ not_exists_hasCompletePhaseSync_sim3Omega_directedCycle5 k ⟨r, hr_sphere, hsync⟩,
    hr_uniq⟩

end Dim3Simulations

/-! ### 2. Four-Dimensional Directed-Cycle System (`n = 4, m = 5`) -/

section Dim4Simulations

/-- If a curve `x : ℝ → EuclideanSpace ℝ (Fin 4)` approaches `freqSyncSubspace sim4Omega` as
`t → +∞`, then both coordinate sums `x t 0 + x t 3` and `x t 1 + x t 2` converge to `0`. -/
theorem coord_sum_tendsto_zero_of_approachesSet_sim4Omega
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : ApproachesSet x (freqSyncSubspace sim4Omega : Set (EuclideanSpace ℝ (Fin 4)))) :
    Tendsto (fun t ↦ x t 0 + x t 3) atTop (nhds 0) ∧
      Tendsto (fun t ↦ x t 1 + x t 2) atTop (nhds 0) :=
  ⟨tendsto_coord_add_zero_of_approachesSet 0 3
      (fun y hy ↦ ((mem_freqSyncSubspace_sim4Omega_iff y).mp hy).1) hx,
    tendsto_coord_add_zero_of_approachesSet 1 2
      (fun y hy ↦ ((mem_freqSyncSubspace_sim4Omega_iff y).mp hy).2) hx⟩

/-- For every `0 < k`, any unit-sphere Kuramoto solution `r` of `(sim4Omega, k, directedCycle5)`
whose initial states have strictly positive inner product with a common vector
`p ∈ freqSyncSubspace sim4Omega` achieves complete phase synchronization, approaches
`freqSyncSubspace sim4Omega`, and satisfies `r t i 0 + r t i 3 → 0` and `r t i 1 + r t i 2 → 0` as
`t → +∞` for every oscillator `i`. -/
theorem sim4Omega_hasCompletePhaseSync_and_coord_sum_tendsto_zero {k : ℝ} (hk : 0 < k)
    {r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4)}
    (hr : IsKuramotoSphereSolution sim4Omega k directedCycle5 r)
    (hp : ∃ p ∈ freqSyncSubspace sim4Omega, ∀ i, 0 < inner ℝ p (r 0 i)) :
    HasCompletePhaseSync r ∧
      (∀ i, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace sim4Omega : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      (∀ i, Tendsto (fun t ↦ r t i 0 + r t i 3) atTop (nhds 0)) ∧
      (∀ i, Tendsto (fun t ↦ r t i 1 + r t i 2) atTop (nhds 0)) := by
  obtain ⟨hsync, happ⟩ := hasCompletePhaseSync_and_approaches_freqSyncSubspace hk
    transpose_sim4Omega isNonnegWeightMatrix_directedCycle5 isStronglyConnected_directedCycle5 hr hp
  exact ⟨hsync, happ,
    fun i ↦ (coord_sum_tendsto_zero_of_approachesSet_sim4Omega (happ i)).1,
    fun i ↦ (coord_sum_tendsto_zero_of_approachesSet_sim4Omega (happ i)).2⟩

/-- For every `0 < k`, there exists a unique global trajectory `r` of
`kuramotoSphereField sim4Omega k directedCycle5` initialized at `sim4Init` (whose five initial
states are pairwise distinct and all lie outside `freqSyncSubspace sim4Omega`), and `r` achieves
complete phase synchronization, approaches `freqSyncSubspace sim4Omega`, and has coordinate sums
`r t i 0 + r t i 3` and `r t i 1 + r t i 2` converging to `0` as `t → +∞`. -/
theorem existsUnique_sim4Init_hasCompletePhaseSync {k : ℝ} (hk : 0 < k) :
    ∃ r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4),
      r 0 = sim4Init ∧
      Function.Injective (r 0) ∧
      (∀ i, r 0 i ∉ freqSyncSubspace sim4Omega) ∧
      IsODESolution univ (kuramotoSphereField sim4Omega k directedCycle5) r ∧
      IsKuramotoSphereSolution sim4Omega k directedCycle5 r ∧
      HasCompletePhaseSync r ∧
      (∀ i, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace sim4Omega : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      (∀ i, Tendsto (fun t ↦ r t i 0 + r t i 3) atTop (nhds 0)) ∧
      (∀ i, Tendsto (fun t ↦ r t i 1 + r t i 2) atTop (nhds 0)) ∧
      ∀ r' : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4),
        r' 0 = sim4Init →
        IsODESolution univ (kuramotoSphereField sim4Omega k directedCycle5) r' → r' = r := by
  obtain ⟨r, hr0, hr_ode, hr_sphere, hsync, happ, hr_uniq⟩ :=
    existsUnique_hasCompletePhaseSync_of_exists_inner_pos hk transpose_sim4Omega
      isNonnegWeightMatrix_directedCycle5 isStronglyConnected_directedCycle5 norm_sim4Init
      ⟨sim4Basis₁, sim4Basis₁_mem_freqSyncSubspace, inner_sim4Basis₁_sim4Init_pos⟩
  exact ⟨r, hr0, hr0.symm ▸ injective_sim4Init, hr0.symm ▸ sim4Init_notMem_freqSyncSubspace,
    hr_ode, hr_sphere, hsync, happ,
    fun i ↦ (coord_sum_tendsto_zero_of_approachesSet_sim4Omega (happ i)).1,
    fun i ↦ (coord_sum_tendsto_zero_of_approachesSet_sim4Omega (happ i)).2,
    hr_uniq⟩

/-- Explicit global trajectory synchronization witness for `(sim4Omega, 9 / 10, directedCycle5)`
initialized at `sim4Init`. -/
theorem existsUnique_sim4Init_hasCompletePhaseSync_nine_tenths :
    ∃ r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4),
      r 0 = sim4Init ∧
      Function.Injective (r 0) ∧
      (∀ i, r 0 i ∉ freqSyncSubspace sim4Omega) ∧
      IsODESolution univ (kuramotoSphereField sim4Omega (9 / 10) directedCycle5) r ∧
      IsKuramotoSphereSolution sim4Omega (9 / 10) directedCycle5 r ∧
      HasCompletePhaseSync r ∧
      (∀ i, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace sim4Omega : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      (∀ i, Tendsto (fun t ↦ r t i 0 + r t i 3) atTop (nhds 0)) ∧
      (∀ i, Tendsto (fun t ↦ r t i 1 + r t i 2) atTop (nhds 0)) ∧
      ∀ r' : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4),
        r' 0 = sim4Init →
        IsODESolution univ (kuramotoSphereField sim4Omega (9 / 10) directedCycle5) r' → r' = r :=
  existsUnique_sim4Init_hasCompletePhaseSync (by norm_num)

/-- Explicit global trajectory synchronization witness for `(sim4Omega, 9 / 5, directedCycle5)`
initialized at `sim4Init`. -/
theorem existsUnique_sim4Init_hasCompletePhaseSync_nine_fifths :
    ∃ r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4),
      r 0 = sim4Init ∧
      Function.Injective (r 0) ∧
      (∀ i, r 0 i ∉ freqSyncSubspace sim4Omega) ∧
      IsODESolution univ (kuramotoSphereField sim4Omega (9 / 5) directedCycle5) r ∧
      IsKuramotoSphereSolution sim4Omega (9 / 5) directedCycle5 r ∧
      HasCompletePhaseSync r ∧
      (∀ i, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace sim4Omega : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      (∀ i, Tendsto (fun t ↦ r t i 0 + r t i 3) atTop (nhds 0)) ∧
      (∀ i, Tendsto (fun t ↦ r t i 1 + r t i 2) atTop (nhds 0)) ∧
      ∀ r' : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 4),
        r' 0 = sim4Init →
        IsODESolution univ (kuramotoSphereField sim4Omega (9 / 5) directedCycle5) r' → r' = r :=
  existsUnique_sim4Init_hasCompletePhaseSync (by norm_num)

/-- For every `0 < k`, there exists an open unit semisphere `S ⊆ EuclideanSpace ℝ (Fin 4)` from
which every unit-sphere Kuramoto solution of `(sim4Omega, k, directedCycle5)` achieves complete
phase synchronization. -/
theorem exists_unitSemisphere_sim4Omega_directedCycle5 {k : ℝ} (hk : 0 < k) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 4)), IsUnitSemisphere S ∧
      ∀ r, IsKuramotoSphereSolution sim4Omega k directedCycle5 r →
        (∀ i, r 0 i ∈ S) → HasCompletePhaseSync r :=
  (exists_unitSemisphere_forall_hasCompletePhaseSync_iff_rank_pos hk transpose_sim4Omega
    isNonnegWeightMatrix_directedCycle5 isStronglyConnected_directedCycle5).mpr
    rank_freqSyncSubspace_sim4Omega_pos

end Dim4Simulations

/-! ### 3. Five-Dimensional Directed-Cycle System (`n = 5, m = 5`) -/

section Dim5Simulations

/-- For the verbatim printed five-dimensional matrix family `sim5OmegaPrinted`, no unit-sphere
Kuramoto solution achieves complete phase synchronization for any coupling gain `k : ℝ` and
adjacency matrix `A : Matrix (Fin 5) (Fin 5) ℝ`. -/
theorem not_exists_hasCompletePhaseSync_sim5OmegaPrinted (k : ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ) :
    ¬ ∃ r, IsKuramotoSphereSolution sim5OmegaPrinted k A r ∧ HasCompletePhaseSync r :=
  not_exists_hasCompletePhaseSync_of_freqSyncSubspace_eq_bot
    freqSyncSubspace_sim5OmegaPrinted_eq_bot

/-- On `directedCycle5`, no unit-sphere Kuramoto solution driven by `sim5OmegaPrinted` achieves
complete phase synchronization for any coupling gain `k : ℝ`. -/
theorem not_exists_hasCompletePhaseSync_sim5OmegaPrinted_directedCycle5 (k : ℝ) :
    ¬ ∃ r, IsKuramotoSphereSolution sim5OmegaPrinted k directedCycle5 r ∧ HasCompletePhaseSync r :=
  not_exists_hasCompletePhaseSync_sim5OmegaPrinted k directedCycle5

/-- For every coupling gain `k : ℝ` and every unit-sphere initial configuration `r₀` in `ℝ⁵`, the
unique global trajectory of `kuramotoSphereField sim5OmegaPrinted k directedCycle5` starting at
`r₀` fails to achieve complete phase synchronization. -/
theorem existsUnique_trajectory_not_sync_sim5OmegaPrinted (k : ℝ)
    {r₀ : Fin 5 → EuclideanSpace ℝ (Fin 5)} (hr₀ : ∀ i, ‖r₀ i‖ = 1) :
    ∃ r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 5), r 0 = r₀ ∧
      IsODESolution univ (kuramotoSphereField sim5OmegaPrinted k directedCycle5) r ∧
      IsKuramotoSphereSolution sim5OmegaPrinted k directedCycle5 r ∧
      ¬ HasCompletePhaseSync r ∧
      ∀ r' : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 5),
        r' 0 = r₀ →
        IsODESolution univ (kuramotoSphereField sim5OmegaPrinted k directedCycle5) r' → r' = r := by
  obtain ⟨r, hr0, hr_ode, _, hr_sphere, hr_uniq⟩ :=
    existsUnique_isODESolution_kuramotoSphereField k directedCycle5 transpose_sim5OmegaPrinted hr₀
  exact ⟨r, hr0, hr_ode, hr_sphere,
    fun hsync ↦
      not_exists_hasCompletePhaseSync_sim5OmegaPrinted_directedCycle5 k ⟨r, hr_sphere, hsync⟩,
    hr_uniq⟩

/-- If a curve `x : ℝ → EuclideanSpace ℝ (Fin 5)` approaches `freqSyncSubspace sim5Omega` as
`t → +∞`, then its first three coordinates `x t 0`, `x t 1`, and `x t 2` each converge to `0`. -/
theorem first_three_tendsto_zero_of_approachesSet_sim5Omega
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ApproachesSet x (freqSyncSubspace sim5Omega : Set (EuclideanSpace ℝ (Fin 5)))) :
    Tendsto (fun t ↦ x t 0) atTop (nhds 0) ∧
      Tendsto (fun t ↦ x t 1) atTop (nhds 0) ∧
      Tendsto (fun t ↦ x t 2) atTop (nhds 0) :=
  ⟨tendsto_coord_zero_of_approachesSet 0
      (fun y hy ↦ ((mem_freqSyncSubspace_sim5Omega_iff y).mp hy).1) hx,
    tendsto_coord_zero_of_approachesSet 1
      (fun y hy ↦ ((mem_freqSyncSubspace_sim5Omega_iff y).mp hy).2.1) hx,
    tendsto_coord_zero_of_approachesSet 2
      (fun y hy ↦ ((mem_freqSyncSubspace_sim5Omega_iff y).mp hy).2.2) hx⟩

/-- For every `0 < k`, any unit-sphere Kuramoto solution `r` of `(sim5Omega, k, directedCycle5)`
whose initial states have strictly positive inner product with a common vector
`p ∈ freqSyncSubspace sim5Omega` achieves complete phase synchronization, approaches
`freqSyncSubspace sim5Omega`, and has its first three coordinates `r t i 0`, `r t i 1`, and
`r t i 2` converge to `0` as `t → +∞` for every oscillator `i`. -/
theorem sim5Omega_hasCompletePhaseSync_and_first_three_tendsto_zero {k : ℝ} (hk : 0 < k)
    {r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 5)}
    (hr : IsKuramotoSphereSolution sim5Omega k directedCycle5 r)
    (hp : ∃ p ∈ freqSyncSubspace sim5Omega, ∀ i, 0 < inner ℝ p (r 0 i)) :
    HasCompletePhaseSync r ∧
      (∀ i, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace sim5Omega : Set (EuclideanSpace ℝ (Fin 5)))) ∧
      (∀ i, Tendsto (fun t ↦ r t i 0) atTop (nhds 0) ∧
        Tendsto (fun t ↦ r t i 1) atTop (nhds 0) ∧
        Tendsto (fun t ↦ r t i 2) atTop (nhds 0)) := by
  obtain ⟨hsync, happ⟩ := hasCompletePhaseSync_and_approaches_freqSyncSubspace hk
    transpose_sim5Omega isNonnegWeightMatrix_directedCycle5 isStronglyConnected_directedCycle5 hr hp
  exact ⟨hsync, happ, fun i ↦ first_three_tendsto_zero_of_approachesSet_sim5Omega (happ i)⟩

/-- For every `0 < k`, there exists a unique global trajectory `r` of
`kuramotoSphereField sim5Omega k directedCycle5` initialized at `sim5Init` (whose five initial
states are pairwise distinct and all lie outside `freqSyncSubspace sim5Omega`), and `r` achieves
complete phase synchronization, approaches `freqSyncSubspace sim5Omega`, and has its first three
coordinates `r t i 0`, `r t i 1`, and `r t i 2` converge to `0` as `t → +∞`. -/
theorem existsUnique_sim5Init_hasCompletePhaseSync {k : ℝ} (hk : 0 < k) :
    ∃ r : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 5),
      r 0 = sim5Init ∧
      Function.Injective (r 0) ∧
      (∀ i, r 0 i ∉ freqSyncSubspace sim5Omega) ∧
      IsODESolution univ (kuramotoSphereField sim5Omega k directedCycle5) r ∧
      IsKuramotoSphereSolution sim5Omega k directedCycle5 r ∧
      HasCompletePhaseSync r ∧
      (∀ i, ApproachesSet (fun t ↦ r t i)
        (freqSyncSubspace sim5Omega : Set (EuclideanSpace ℝ (Fin 5)))) ∧
      (∀ i, Tendsto (fun t ↦ r t i 0) atTop (nhds 0) ∧
        Tendsto (fun t ↦ r t i 1) atTop (nhds 0) ∧
        Tendsto (fun t ↦ r t i 2) atTop (nhds 0)) ∧
      ∀ r' : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 5),
        r' 0 = sim5Init →
        IsODESolution univ (kuramotoSphereField sim5Omega k directedCycle5) r' → r' = r := by
  obtain ⟨r, hr0, hr_ode, hr_sphere, hsync, happ, hr_uniq⟩ :=
    existsUnique_hasCompletePhaseSync_of_exists_inner_pos hk transpose_sim5Omega
      isNonnegWeightMatrix_directedCycle5 isStronglyConnected_directedCycle5 norm_sim5Init
      ⟨EuclideanSpace.single 3 1, single_three_mem_freqSyncSubspace_sim5Omega,
        inner_single_three_sim5Init_pos⟩
  exact ⟨r, hr0, hr0.symm ▸ injective_sim5Init, hr0.symm ▸ sim5Init_notMem_freqSyncSubspace,
    hr_ode, hr_sphere, hsync, happ,
    fun i ↦ first_three_tendsto_zero_of_approachesSet_sim5Omega (happ i),
    hr_uniq⟩

/-- For every `0 < k`, there exists an open unit semisphere `S ⊆ EuclideanSpace ℝ (Fin 5)` from
which every unit-sphere Kuramoto solution of `(sim5Omega, k, directedCycle5)` achieves complete
phase synchronization. -/
theorem exists_unitSemisphere_sim5Omega_directedCycle5 {k : ℝ} (hk : 0 < k) :
    ∃ S : Set (EuclideanSpace ℝ (Fin 5)), IsUnitSemisphere S ∧
      ∀ r, IsKuramotoSphereSolution sim5Omega k directedCycle5 r →
        (∀ i, r 0 i ∈ S) → HasCompletePhaseSync r :=
  (exists_unitSemisphere_forall_hasCompletePhaseSync_iff_rank_pos hk transpose_sim5Omega
    isNonnegWeightMatrix_directedCycle5 isStronglyConnected_directedCycle5).mpr
    rank_freqSyncSubspace_sim5Omega_pos

end Dim5Simulations

end Papers.arxiv_2208_09995
