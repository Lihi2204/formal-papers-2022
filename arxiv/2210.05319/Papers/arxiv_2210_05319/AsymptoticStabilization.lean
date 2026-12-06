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

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2210_05319.SharpIllPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Asymptotic Stabilization, Torus Switching Counterexample, and Decaying-Weight Ill-Posedness

Formalizes Section 4 (`Concluding remarks`) of `arXiv:2210.05319v1` under
standard Lean axioms: the neighbor-set and velocity stabilization predicates and open Euclidean
stabilization question, exponential velocity alignment and acceleration decay for
isolated `(q + 1)`-clusters and unconditionally for `N = 2, q = 1`, the periodic flat-torus
eternal-switching counterexample refuting stabilization on `Torus2D 4`, and persistence of planar
non-uniqueness and perturbation instability for the communication-weighted sharp $q$-closest
system (`\eqref{phi-sys}`) with a smooth communication weight vanishing at infinity.

## Main declarations

- `HasNeighborStabilization`, `HasAccelerationDecay`, `SharpStabilizationQuestion`:
  eventual constancy of neighbor sets, asymptotic decay of accelerations $\dot{v}_i(t) \to 0$, and
  the global stabilization property on a normed state space.
- `cluster_velocity_exponential_convergence`,
  `acceleration_tendsto_zero_of_eventual_cluster_partition`, `two_particle_stabilization`:
  conservation of cluster mean velocity, exponential alignment at rate `-(q + 1) / q`, acceleration
  decay under eventual isolated `(q + 1)`-clustering, and unconditional stabilization for
  `N = 2, q = 1` under Cucker–Dong tie-breaking.
- `Torus2D`, `torusLiftPos`, `torusLiftVel`, `torusPos`, `torus_periodic_switching_counterexample`:
  globally $C^1$ five-agent trajectory on the flat torus `Torus2D 4` whose closest-neighbor set
  oscillates eternally between `{1}` and `{3}`, refuting neighbor stabilization, velocity
  convergence, and acceleration decay.
- `IsWeightedSharpQClosestSolution`, `smoothDecayingCommWeight`,
  `contDiff_smoothDecayingCommWeight`, `tendsto_smoothDecayingCommWeight_atTop`,
  `weighted_sharp_q_one_ill_posedness`:
  trajectories of the communication-weighted sharp system `\eqref{phi-sys}` and persistence of
  planar non-uniqueness and `t = 1` perturbation jump `2 * Real.exp (-1) > 1 / 10` for a smooth
  nonnegative weight `ψ` with `ψ(s) → 0` as `s → ∞`.

## Source correspondence

- `main.tex` (`arXiv:2210.05319v1`):
  - Torus non-stabilization remark (line 452) & Section 4 (`\label{sec:conc}`, Conjecture
    `\label{conj}`, lines 1051–1068): `HasNeighborStabilization`, `HasAccelerationDecay`,
    `SharpStabilizationQuestion`, `cluster_velocity_exponential_convergence`,
    `acceleration_tendsto_zero_of_eventual_cluster_partition`, `two_particle_stabilization`,
    `torus_periodic_switching_counterexample`.
  - Decaying communication-weight sharp system (`\eqref{phi-sys}`, lines 1071–1076):
    `IsWeightedSharpQClosestSolution`, `smoothDecayingCommWeight`,
    `weighted_sharp_q_one_ill_posedness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2210_05319

/-! ### Part 1: Stabilization Predicates, Isolated Cluster Alignment, and `N = 2` Stabilization -/

section StabilizationAndClusters

/-- Eventual stabilization of the topological interaction sets `neighbors (x t) i` after some
finite time `T₀ ≥ 0`. -/
def HasNeighborStabilization {N : ℕ} {X : Type*}
    (neighbors : (Fin N → X) → Fin N → Finset (Fin N)) (x : ℝ → Fin N → X) : Prop :=
  ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ i : Fin N, ∃ S : Finset (Fin N), ∀ t : ℝ, T₀ ≤ t → neighbors (x t) i = S

theorem hasNeighborStabilization_def {N : ℕ} {X : Type*}
    (neighbors : (Fin N → X) → Fin N → Finset (Fin N)) (x : ℝ → Fin N → X) :
    HasNeighborStabilization neighbors x = (∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ i : Fin N, ∃ S : Finset (Fin N), ∀ t : ℝ, T₀ ≤ t → neighbors (x t) i = S) := by rfl

@[simp, grind =]
theorem hasNeighborStabilization_iff {N : ℕ} {X : Type*}
    (neighbors : (Fin N → X) → Fin N → Finset (Fin N)) (x : ℝ → Fin N → X) :
    HasNeighborStabilization neighbors x ↔ ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ i : Fin N, ∃ S : Finset (Fin N), ∀ t : ℝ, T₀ ≤ t → neighbors (x t) i = S := Iff.rfl

/-- Asymptotic decay of agent accelerations `v'_i(t) → 0` as `t → ∞`. -/
def HasAccelerationDecay {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℝ → Fin N → V) : Prop :=
  ∀ i : Fin N, Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ v s i) t) atTop (nhds 0)

theorem hasAccelerationDecay_def {N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℝ → Fin N → V) : HasAccelerationDecay v =
      (∀ i : Fin N, Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ v s i) t) atTop (nhds 0)) := by rfl

@[simp, grind =]
theorem hasAccelerationDecay_iff {N : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : ℝ → Fin N → V) :
    HasAccelerationDecay v ↔
      ∀ i : Fin N, Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ v s i) t) atTop (nhds 0) := Iff.rfl

/-- Global neighbor-set and velocity stabilization property on a normed state
space `V`: along every global trajectory `(x, v)` on `[0, ∞)` solving the sharp $q$-closest ODE
`IsSharpQClosestSolution (neighbors q) q (Set.Ici 0) x v` (`1 ≤ q ≤ N - 1`), the neighbor sets
stabilize in finite time and every agent's acceleration decays to zero as `t → ∞`. -/
def SharpStabilizationQuestion (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : ∀ {N : ℕ}, ℕ → (Fin N → V) → Fin N → Finset (Fin N)) : Prop :=
  ∀ ⦃N q : ℕ⦄, 1 ≤ q → q ≤ N - 1 → ∀ x v : ℝ → Fin N → V,
    IsSharpQClosestSolution (neighbors q) q (Set.Ici 0) x v →
      HasNeighborStabilization (neighbors q) x ∧ HasAccelerationDecay v

theorem sharpStabilizationQuestion_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : ∀ {N : ℕ}, ℕ → (Fin N → V) → Fin N → Finset (Fin N)) :
    SharpStabilizationQuestion V neighbors =
      (∀ ⦃N q : ℕ⦄, 1 ≤ q → q ≤ N - 1 → ∀ x v : ℝ → Fin N → V,
        IsSharpQClosestSolution (neighbors q) q (Set.Ici 0) x v →
          HasNeighborStabilization (neighbors q) x ∧ HasAccelerationDecay v) := by rfl

@[simp, grind =]
theorem sharpStabilizationQuestion_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {neighbors : ∀ {N : ℕ}, ℕ → (Fin N → V) → Fin N → Finset (Fin N)} :
    SharpStabilizationQuestion V neighbors ↔
      ∀ ⦃N q : ℕ⦄, 1 ≤ q → q ≤ N - 1 → ∀ x v : ℝ → Fin N → V,
        IsSharpQClosestSolution (neighbors q) q (Set.Ici 0) x v →
          HasNeighborStabilization (neighbors q) x ∧ HasAccelerationDecay v := Iff.rfl

private lemma eq_at_left_of_hasDerivWithinAt_Ici_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → V} {T₀ t : ℝ} (ht : T₀ ≤ t)
    (hf : ∀ s ∈ Set.Ici T₀, HasDerivWithinAt f 0 (Set.Ici T₀) s) : f t = f T₀ :=
  (convex_Ici T₀).is_const_of_fderivWithin_eq_zero (fun τ hτ ↦ (hf τ hτ).differentiableWithinAt)
    (fun τ hτ ↦ by
      rw [(hf τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici T₀ τ hτ)]; ext; simp)
    (Set.mem_Ici.mpr ht) Set.self_mem_Ici

/-- Exponential convergence of velocities inside an isolated `(q + 1)`-cluster `C` on `[T₀, ∞)`:
the cluster mean velocity is conserved, each `i ∈ C` converges exponentially at rate
`-(q + 1 : ℝ) / (q : ℝ)` to the cluster mean, and `deriv (fun s ↦ v s i) t → 0` as `t → ∞`. -/
theorem cluster_velocity_exponential_convergence {N q : ℕ} (hq : 0 < q)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : (Fin N → V) → Fin N → Finset (Fin N)) (x v : ℝ → Fin N → V)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hsol : IsSharpQClosestSolution neighbors q (Set.Ici 0) x v)
    {C : Finset (Fin N)} (hC_card : C.card = q + 1)
    (hC_nb : ∀ t : ℝ, T₀ ≤ t → ∀ i ∈ C, neighbors (x t) i = C.erase i) :
    let m : V := ((q + 1 : ℝ))⁻¹ • ∑ j ∈ C, v T₀ j
    (∀ t : ℝ, T₀ ≤ t → ∀ i ∈ C,
      v t i = m + Real.exp (-((q + 1 : ℝ) / (q : ℝ)) * (t - T₀)) • (v T₀ i - m)) ∧
      ∀ i ∈ C, Tendsto (fun t : ℝ ↦ deriv (fun s ↦ v s i) t) atTop (nhds 0) := by
  intro m; have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq1_ne : (q + 1 : ℝ) ≠ 0 := by positivity
  have hforce : ∀ t : ℝ, T₀ ≤ t → ∀ i ∈ C, sharpQClosestForce neighbors q (x t) (v t) i =
      -(q : ℝ)⁻¹ • (((q + 1 : ℝ)) • v t i - ∑ j ∈ C, v t j) := fun t ht i hi ↦ by
    rw [sharpQClosestForce_def, hC_nb t ht i hi, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem hi, hC_card, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℝ,
      eq_sub_of_add_eq' (Finset.add_sum_erase C (fun j ↦ v t j) hi)]; congr 1; module
  have hsum_const : ∀ t : ℝ, T₀ ≤ t → ∑ j ∈ C, v t j = ((q + 1 : ℝ)) • m := fun t ht ↦ by
    rw [eq_at_left_of_hasDerivWithinAt_Ici_zero (f := fun s ↦ ∑ j ∈ C, v s j) ht fun s hs ↦ by
      have hs' : T₀ ≤ s := Set.mem_Ici.mp hs
      rw [show (0 : V) = ∑ i ∈ C, sharpQClosestForce neighbors q (x s) (v s) i by
        rw [Finset.sum_congr rfl fun i hi ↦ hforce s hs' i hi, ← Finset.smul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, hC_card, ← Nat.cast_smul_eq_nsmul ℝ,
          Nat.cast_add, Nat.cast_one, ← Finset.smul_sum, sub_self, smul_zero]]
      exact HasDerivWithinAt.fun_sum fun i _ ↦
        (hsol.hasDerivWithinAt_vel s (le_trans hT₀ hs') i).mono (Set.Ici_subset_Ici.mpr hT₀)]
    dsimp [m]; rw [smul_inv_smul₀ hq1_ne]
  let r : ℝ := (q + 1 : ℝ) / (q : ℝ)
  have hvel : ∀ t : ℝ, T₀ ≤ t → ∀ i ∈ C,
      v t i = m + Real.exp (-r * (t - T₀)) • (v T₀ i - m) := fun t ht i hi ↦ by
    let w : ℝ → V := fun s ↦ Real.exp (r * (s - T₀)) • (v s i - m)
    have hw_eq : w t = w T₀ := eq_at_left_of_hasDerivWithinAt_Ici_zero ht fun s hs ↦ by
      have hs' : T₀ ≤ s := Set.mem_Ici.mp hs
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (r * (τ - T₀)))
          (Real.exp (r * (s - T₀)) * r) (Set.Ici T₀) s := by
        simpa [mul_comm] using
          (((hasDerivAt_id' s).sub_const T₀).const_mul r).exp.hasDerivWithinAt
      have hv_sub : HasDerivWithinAt (fun τ ↦ v τ i - m) (-(r • (v s i - m))) (Set.Ici T₀) s := by
        have hv1 := (hsol.hasDerivWithinAt_vel s (le_trans hT₀ hs') i).mono
          (Set.Ici_subset_Ici.mpr hT₀)
        rw [hforce s hs' i hi, hsum_const s hs', show -(q : ℝ)⁻¹ •
          (((q + 1 : ℝ)) • v s i - ((q + 1 : ℝ)) • m) = -(r • (v s i - m)) by
          dsimp [r]; rw [← smul_sub, smul_smul]; field_simp [hq_ne]; rw [neg_smul]] at hv1
        exact hv1.sub_const m
      convert hexp.smul hv_sub using 1; rw [smul_neg, mul_smul, neg_add_cancel]
    have hmul := congrArg (fun u : V ↦ Real.exp (-r * (t - T₀)) • u)
      (hw_eq.trans (by dsimp [w]; simp : w T₀ = v T₀ i - m))
    dsimp [w] at hmul; rw [smul_smul, ← Real.exp_add,
      show -r * (t - T₀) + r * (t - T₀) = 0 by ring, Real.exp_zero, one_smul] at hmul
    exact eq_add_of_sub_eq' hmul
  refine ⟨hvel, fun i hi ↦ ?_⟩
  have harg : Tendsto (fun t : ℝ ↦ -r * (t - T₀)) atTop atBot := by
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by dsimp [r]; positivity))
        (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id)
  have htend : Tendsto (fun t : ℝ ↦ -(r * Real.exp (-r * (t - T₀))) • (v T₀ i - m))
      atTop (nhds 0) := by
    simpa using
      (((Real.tendsto_exp_atBot.comp harg).const_mul r).neg).smul_const (v T₀ i - m)
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop T₀] with t ht
  have hd0 := (hsol.hasDerivWithinAt_vel t (le_trans hT₀ ht.le) i).hasDerivAt
    (Ici_mem_nhds (lt_of_le_of_lt hT₀ ht))
  rw [hforce t ht.le i hi, hsum_const t ht.le, hvel t ht.le i hi] at hd0
  have hd1 : HasDerivAt (fun s ↦ v s i)
      (-(r * Real.exp (-r * (t - T₀))) • (v T₀ i - m)) t := by
    convert hd0 using 1
    rw [← smul_sub, add_sub_cancel_left, smul_smul, smul_smul]
    exact congrArg (fun c : ℝ ↦ c • (v T₀ i - m)) (by dsimp [r]; field_simp [hq_ne])
  exact hd1.deriv.symm

/-- Whenever a global solution's interaction sets eventually partition the agents into isolated
`(q + 1)`-clusters, neighbor sets stabilize and every agent's acceleration decays to zero as
`t → ∞`. -/
theorem acceleration_tendsto_zero_of_eventual_cluster_partition {N q : ℕ} (hq : 0 < q)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : (Fin N → V) → Fin N → Finset (Fin N)) (x v : ℝ → Fin N → V)
    (hsol : IsSharpQClosestSolution neighbors q (Set.Ici 0) x v)
    (hpart : ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ i : Fin N, ∃ C : Finset (Fin N),
      i ∈ C ∧ C.card = q + 1 ∧ ∀ t : ℝ, T₀ ≤ t → ∀ j ∈ C, neighbors (x t) j = C.erase j) :
    HasNeighborStabilization neighbors x ∧ HasAccelerationDecay v := by
  rcases hpart with ⟨T₀, hT₀, hC⟩
  refine ⟨⟨T₀, hT₀, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · rcases hC i with ⟨C, hi, _, hnb⟩
    exact ⟨C.erase i, fun t ht ↦ hnb t ht i hi⟩
  · rcases hC i with ⟨C, hi, hcard, hnb⟩
    exact (cluster_velocity_exponential_convergence hq neighbors x v hT₀ hsol hcard hnb).2 i hi

/-- Unconditional two-particle stabilization (`N = 2, q = 1`): under Cucker–Dong tie-breaking,
both agents maintain constant mutual neighbor sets for all `t`, align exponentially at rate `-2`
to their conserved average velocity, and satisfy `HasAccelerationDecay v`. -/
theorem two_particle_stabilization {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x v : ℝ → Fin 2 → V)
    (hsol : IsSharpQClosestSolution (cuckerDongNeighbors 1) 1 (Set.Ici 0) x v) :
    HasNeighborStabilization (cuckerDongNeighbors 1) x ∧
      (∀ t : ℝ, 0 ≤ t → v t 0 - v t 1 = Real.exp (-2 * t) • (v 0 0 - v 0 1)) ∧
      HasAccelerationDecay v := by
  have hnb : ∀ (y : Fin 2 → V) (i : Fin 2),
      cuckerDongNeighbors 1 y i = (Finset.univ : Finset (Fin 2)).erase i := fun y i ↦
    Finset.eq_of_subset_of_card_le
      (fun u hu ↦ Finset.mem_erase.mpr ⟨(mem_cuckerDongNeighbors.mp hu).1, Finset.mem_univ u⟩)
      (by rw [card_cuckerDongNeighbors_eq y i (by omega)]; fin_cases i <;> decide)
  have hconv := cluster_velocity_exponential_convergence zero_lt_one (cuckerDongNeighbors 1) x v
    le_rfl hsol (C := Finset.univ) (by decide) (fun t _ i _ ↦ hnb (x t) i)
  refine ⟨⟨0, le_rfl, fun i ↦ ⟨(Finset.univ : Finset (Fin 2)).erase i, fun t _ ↦ hnb (x t) i⟩⟩,
    fun t ht ↦ ?_, fun i ↦ hconv.2 i (Finset.mem_univ i)⟩
  rw [hconv.1 t ht 0 (Finset.mem_univ 0), hconv.1 t ht 1 (Finset.mem_univ 1),
    show -(((1 : ℕ) + 1 : ℝ) / ((1 : ℕ) : ℝ)) * (t - 0) = -2 * t by norm_num]; module

end StabilizationAndClusters

/-! ### Part 2: Periodic Flat-Torus Eternal-Switching Counterexample -/

section TorusCounterexample

/-- Two-dimensional flat torus `ℝ/Lℤ × ℝ/Lℤ` equipped with the Euclidean `L²` product metric. -/
abbrev Torus2D (L : ℝ) := WithLp 2 (AddCircle L × AddCircle L)
/-- Amplitude constant `2 / (1 + e⁻²)` ensuring $C^1$ matching at switching times `t = 2k`. -/
def torusC0 : ℝ := 2 / (1 + Real.exp (-2))
/-- Vertical coordinate of agent `0` on the `k`-th inter-switching segment `[2k, 2k + 2]`. -/
def torusSegY (k : ℤ) (t : ℝ) : ℝ := (if Even k then (1 : ℝ) else -1) *
  ((t - 2 * (k : ℝ)) - 2 + torusC0 * Real.exp (-(t - 2 * (k : ℝ))))
/-- Vertical velocity of agent `0` on the `k`-th inter-switching segment `[2k, 2k + 2]`. -/
def torusSegVy (k : ℤ) (t : ℝ) : ℝ :=
  (if Even k then (1 : ℝ) else -1) * (1 - torusC0 * Real.exp (-(t - 2 * (k : ℝ))))
/-- Lifted planar position trajectory of the five-agent periodic torus counterexample. -/
def torusLiftPos (t : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 (torusSegY ⌊t / 2⌋ t)
  | 1 => planarVec (1 / 2) (t - 1) | 2 => planarVec (3 / 5) (t - 1)
  | 3 => planarVec (-1 / 2) (-t - 1) | 4 => planarVec (-3 / 5) (-t - 1)
/-- Lifted planar velocity trajectory of the five-agent periodic torus counterexample. -/
def torusLiftVel (t : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => planarVec 0 (torusSegVy ⌊t / 2⌋ t)
  | 1 => planarVec 0 1 | 2 => planarVec 0 1 | 3 => planarVec 0 (-1) | 4 => planarVec 0 (-1)
/-- Projected five-agent trajectory on the flat torus `Torus2D 4`. -/
def torusPos (t : ℝ) (i : Fin 5) : Torus2D 4 :=
  WithLp.toLp 2 ((↑((torusLiftPos t i).ofLp 0) : AddCircle (4 : ℝ)),
    (↑((torusLiftPos t i).ofLp 1) : AddCircle (4 : ℝ)))

private lemma addCircle4_norm_coe_of_abs_le {z : ℝ} (hz : |z| ≤ 2) :
    ‖(z : AddCircle (4 : ℝ))‖ = |z| :=
  (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr
    (by simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 4)] using show |z| ≤ 4 / 2 by linarith)
private lemma addCircle4_coe_add_four_mul (z : ℝ) (m : ℤ) :
    ((z + 4 * (m : ℝ) : ℝ) : AddCircle (4 : ℝ)) = (z : AddCircle (4 : ℝ)) := by
  have hm : ((4 * (m : ℝ) : ℝ) : AddCircle (4 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (4 : ℝ)).mpr ⟨m, by rw [zsmul_eq_mul, mul_comm]⟩
  rw [AddCircle.coe_add, hm, add_zero]
private lemma torusC0_bounds : 1 < torusC0 ∧ torusC0 < 2 := by
  have he0 := Real.exp_pos (-2 : ℝ)
  have he1 := Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0); dsimp [torusC0]
  exact ⟨(one_lt_div (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

private lemma torusSeg_boundary (k : ℤ) :
    torusSegY k (2 * ((k + 1 : ℤ) : ℝ)) = torusSegY (k + 1) (2 * ((k + 1 : ℤ) : ℝ)) ∧
      torusSegVy k (2 * ((k + 1 : ℤ) : ℝ)) = torusSegVy (k + 1) (2 * ((k + 1 : ℤ) : ℝ)) := by
  have hev : (if Even (k + 1) then (1 : ℝ) else -1) = -(if Even k then (1 : ℝ) else -1) := by
    by_cases hk : Even k <;> simp [hk]
  have hc : torusC0 * (1 + Real.exp (-2)) = 2 := by
    dsimp [torusC0]; have : 1 + Real.exp (-2) ≠ 0 := by positivity
    field_simp [this]
  dsimp [torusSegY, torusSegVy]
  rw [sub_self, show 2 * ((k + 1 : ℤ) : ℝ) - 2 * (k : ℝ) = 2 by push_cast; ring,
    hev, neg_zero, Real.exp_zero]
  exact ⟨by linear_combination (if Even k then (1 : ℝ) else -1) * hc,
    by linear_combination -(if Even k then (1 : ℝ) else -1) * hc⟩
private lemma hasDerivAt_torusSeg (k : ℤ) (t : ℝ) :
    HasDerivAt (torusSegY k) (torusSegVy k t) t ∧ HasDerivAt (torusSegVy k)
      ((if Even k then (1 : ℝ) else -1) * (torusC0 * Real.exp (-(t - 2 * (k : ℝ))))) t := by
  have h1 : HasDerivAt (fun τ ↦ -(τ - 2 * (k : ℝ))) (-1) t :=
    ((hasDerivAt_id' t).sub_const (2 * (k : ℝ))).neg
  have hy : HasDerivAt (fun τ ↦ (τ - 2 * (k : ℝ)) - 2 + torusC0 * Real.exp (-(τ - 2 * (k : ℝ))))
      (1 - torusC0 * Real.exp (-(t - 2 * (k : ℝ)))) t := by
    convert (((hasDerivAt_id' t).sub_const (2 * (k : ℝ))).sub_const 2).fun_add
      (h1.exp.const_mul torusC0) using 1
    ring
  have hvy : HasDerivAt (fun τ ↦ 1 - torusC0 * Real.exp (-(τ - 2 * (k : ℝ))))
      (torusC0 * Real.exp (-(t - 2 * (k : ℝ)))) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub (h1.exp.const_mul torusC0) using 1
    ring
  exact ⟨hy.const_mul _, hvy.const_mul _⟩
private lemma torusLift_eq_on_Icc (k : ℤ) {t : ℝ} (ht1 : 2 * (k : ℝ) ≤ t)
    (ht2 : t ≤ 2 * ((k + 1 : ℤ) : ℝ)) :
    (torusLiftPos t 0).ofLp 1 = torusSegY k t ∧ (torusLiftVel t 0).ofLp 1 = torusSegVy k t := by
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · have hfl : ⌊(2 * ((k + 1 : ℤ) : ℝ)) / 2⌋ = k + 1 := by
      rw [show (2 * ((k + 1 : ℤ) : ℝ)) / 2 = ((k + 1 : ℤ) : ℝ) by ring, Int.floor_intCast]
    simp only [torusLiftPos, torusLiftVel, planarVec_ofLp_one, hfl]
    exact ⟨(torusSeg_boundary k).1.symm, (torusSeg_boundary k).2.symm⟩
  · have hfl : ⌊t / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by push_cast at hlt; linarith⟩
    simp [torusLiftPos, torusLiftVel, hfl]

private lemma torusLiftPos_hasDerivAt (t : ℝ) (i : Fin 5) :
    HasDerivAt (fun τ ↦ torusLiftPos τ i) (torusLiftVel t i) t := by
  match i with
  | 0 =>
    refine hasDerivAt_planarVec (hasDerivAt_const t 0) ?_
    set k := ⌊t / 2⌋; have hfl := Int.floor_eq_iff.mp (rfl : ⌊t / 2⌋ = k)
    have hseg : ∀ (j : ℤ) {x : ℝ}, 2 * (j : ℝ) ≤ x → x ≤ 2 * ((j + 1 : ℤ) : ℝ) →
        HasDerivWithinAt (fun τ ↦ (torusLiftPos τ 0).ofLp 1) (torusSegVy j x)
          (Set.Icc (2 * (j : ℝ)) (2 * ((j + 1 : ℤ) : ℝ))) x := fun j {x} hx1 hx2 ↦
      ((hasDerivAt_torusSeg j x).1.hasDerivWithinAt).congr
        (fun τ (hτ : τ ∈ Set.Icc _ _) ↦ (torusLift_eq_on_Icc j hτ.1 hτ.2).1)
        (torusLift_eq_on_Icc j hx1 hx2).1
    have hIcc1 := hseg k (by linarith) (by push_cast; linarith)
    rcases eq_or_lt_of_le (show 2 * (k : ℝ) ≤ t by linarith) with hEq | hgt
    · have hIcc1' : HasDerivWithinAt (fun τ ↦ (torusLiftPos τ 0).ofLp 1)
          (torusSegVy k (2 * (k : ℝ)))
          (Set.Icc (2 * (k : ℝ)) (2 * ((k + 1 : ℤ) : ℝ))) (2 * (k : ℝ)) := by
        simpa only [← hEq] using hIcc1
      have hIcc0 := hseg (k - 1) (x := 2 * (k : ℝ))
        (by push_cast; linarith) (by push_cast; linarith)
      simp only [sub_add_cancel] at hIcc0
      have hb := (torusSeg_boundary (k - 1)).2; simp only [sub_add_cancel] at hb; rw [hb] at hIcc0
      have hu := hIcc0.union hIcc1'
      rw [Set.Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)] at hu
      have hhd := hu.hasDerivAt (Icc_mem_nhds (by push_cast; linarith) (by push_cast; linarith))
      simpa only [← hEq, torusLiftPos, planarVec_ofLp_one] using hhd
    · simpa only [torusLiftPos, planarVec_ofLp_one] using
        hIcc1.hasDerivAt (Icc_mem_nhds hgt (by push_cast; linarith))
  | 1 => exact hasDerivAt_planarVec (hasDerivAt_const t _) ((hasDerivAt_id' t).sub_const 1)
  | 2 => exact hasDerivAt_planarVec (hasDerivAt_const t _) ((hasDerivAt_id' t).sub_const 1)
  | 3 => exact hasDerivAt_planarVec (hasDerivAt_const t _) ((hasDerivAt_id' t).neg.sub_const 1)
  | 4 => exact hasDerivAt_planarVec (hasDerivAt_const t _) ((hasDerivAt_id' t).neg.sub_const 1)

private lemma torus_y_dist_lt {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 2) :
    ‖((torusC0 * Real.exp (-s) - 1 : ℝ) : AddCircle (4 : ℝ))‖ <
      ‖((2 * s - 1 + torusC0 * Real.exp (-s) : ℝ) : AddCircle (4 : ℝ))‖ := by
  have ⟨hc1, hc2⟩ := torusC0_bounds; have hexp_pos := Real.exp_pos (-s)
  have hexp_le1 := Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)
  have hexp_ge : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hc_pos := mul_pos (zero_lt_one.trans hc1) hexp_pos
  have hc_prod : torusC0 * Real.exp (-s) < 2 := by nlinarith
  have hw_lt1 : |torusC0 * Real.exp (-s) - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [addCircle4_norm_coe_of_abs_le (by linarith)]
  set u := 2 * s - 1 + torusC0 * Real.exp (-s); have hu_pos : 0 < u := by dsimp [u]; nlinarith
  have hexp_half : ¬ (s ≤ 1) → Real.exp (-s) ≤ 1 / 2 := fun hs1 ↦ by
    have := Real.add_one_le_exp s; have hmul := Real.exp_add (-s) s
    rw [neg_add_cancel, Real.exp_zero] at hmul; nlinarith
  have hu_lt4 : u < 4 := by
    dsimp [u]; exact if hs1 : s ≤ 1 then by linarith else by have := hexp_half hs1; nlinarith
  by_cases hu2 : u ≤ 2
  · rw [addCircle4_norm_coe_of_abs_le (by rw [abs_of_pos hu_pos]; exact hu2), abs_of_pos hu_pos]
    exact abs_lt.mpr ⟨by dsimp [u]; nlinarith, by dsimp [u]; nlinarith⟩
  · have hu4 := addCircle4_coe_add_four_mul (u - 4) 1
    rw [Int.cast_one, mul_one, sub_add_cancel] at hu4
    rw [hu4, addCircle4_norm_coe_of_abs_le
      (by rw [abs_of_neg (show u - 4 < 0 by linarith)]; linarith),
      abs_of_neg (show u - 4 < 0 by linarith)]
    refine abs_lt.mpr ⟨by dsimp [u]; linarith, ?_⟩
    dsimp [u]; exact if hs1 : s ≤ 1 then by linarith else by have := hexp_half hs1; nlinarith

private abbrev torusDelta (d : Fin 2) (t : ℝ) (a b : Fin 5) : AddCircle (4 : ℝ) :=
  (((torusLiftPos t a).ofLp d - (torusLiftPos t b).ofLp d : ℝ) : AddCircle (4 : ℝ))
private lemma torusDistSq (t : ℝ) (a b : Fin 5) : dist (torusPos t a) (torusPos t b) ^ 2 =
    ‖torusDelta 0 t a b‖ ^ 2 + ‖torusDelta 1 t a b‖ ^ 2 := by
  have : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]; simp [torusPos, torusDelta]
private lemma torus_agent0_closest {t : ℝ} {w_ac u_ac : AddCircle (4 : ℝ)} {j₁ j₂ j₃ j₄ : Fin 5}
    (hx₁ : ‖torusDelta 0 t 0 j₁‖ = 1 / 2) (hx₂ : ‖torusDelta 0 t 0 j₂‖ = 3 / 5)
    (hx₃ : ‖torusDelta 0 t 0 j₃‖ = 1 / 2) (hx₄ : ‖torusDelta 0 t 0 j₄‖ = 3 / 5)
    (hy₁ : torusDelta 1 t 0 j₁ = w_ac) (hy₂ : torusDelta 1 t 0 j₂ = w_ac)
    (hy₃ : torusDelta 1 t 0 j₃ = u_ac) (hy₄ : torusDelta 1 t 0 j₄ = u_ac)
    (hU_sq : ‖w_ac‖ ^ 2 < ‖u_ac‖ ^ 2) (hj₁ : j₁ ≠ 0)
    (hm_cases : ∀ m : Fin 5, m ≠ 0 → m = j₁ ∨ m = j₂ ∨ m = j₃ ∨ m = j₄) :
    strictClosestNeighbors 1 (torusPos t) 0 = {j₁} := by
  refine strictClosestNeighbors_one_eq_singleton j₁ hj₁ fun m hm0 hmj₁ ↦
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [torusDistSq t 0 j₁, torusDistSq t 0 m, hx₁, hy₁]
  rcases hm_cases m hm0 with rfl | rfl | rfl | rfl
  · exact absurd rfl hmj₁
  · rw [hx₂, hy₂]; linarith
  · rw [hx₃, hy₃]; linarith
  · rw [hx₄, hy₄]; linarith

private lemma torus_strictClosestNeighbors {t : ℝ} (hne : ∀ k : ℤ, t ≠ 2 * (k : ℝ)) :
    strictClosestNeighbors 1 (torusPos t) 0 = (if Even ⌊t / 2⌋ then {1} else {3}) ∧
      strictClosestNeighbors 1 (torusPos t) 1 = {2} ∧
      strictClosestNeighbors 1 (torusPos t) 2 = {1} ∧
      strictClosestNeighbors 1 (torusPos t) 3 = {4} ∧
      strictClosestNeighbors 1 (torusPos t) 4 = {3} := by
  have hpair : dist (torusPos t 1) (torusPos t 2) ^ 2 = (1 / 10 : ℝ) ^ 2 ∧
      dist (torusPos t 3) (torusPos t 4) ^ 2 = (1 / 10 : ℝ) ^ 2 := by
    constructor
    all_goals
      rw [torusDistSq]
      dsimp only [torusDelta]
      simp only [torusLiftPos, planarVec_ofLp_zero, planarVec_ofLp_one, sub_self,
        AddCircle.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      rw [addCircle4_norm_coe_of_abs_le (by norm_num)]
      norm_num
  have hcl_single : ∀ (S : Finset (Fin 5)) (a b : Fin 5), (S = {1, 2} ∨ S = {3, 4}) →
      a ∈ S → b ∈ S → b ≠ a → dist (torusPos t a) (torusPos t b) ^ 2 = (1 / 10 : ℝ) ^ 2 →
      strictClosestNeighbors 1 (torusPos t) a = {b} := fun S a b hS ha hb hba hp ↦
    strictClosestNeighbors_one_eq_singleton b hba fun m hma hmb ↦
      (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by
        have hmS : m ∉ S := by rcases hS with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
          fin_cases m <;> simp at ha hb hba hma hmb ⊢
        have hlow : (1 / 4 : ℝ) ≤ dist (torusPos t a) (torusPos t m) ^ 2 := by
          have hy0 := sq_nonneg ‖torusDelta 1 t a m‖; rw [torusDistSq]
          rcases hS with rfl | rfl <;>
            (fin_cases a <;> fin_cases m <;> simp at ha hmS <;> dsimp only [torusDelta] <;>
              simp only [torusLiftPos, planarVec_ofLp_zero] <;>
              (rw [addCircle4_norm_coe_of_abs_le (by norm_num)]; nlinarith))
        linarith)
  refine ⟨?_, hcl_single {1, 2} 1 2 (Or.inl rfl) (by decide) (by decide) (by decide) hpair.1,
    hcl_single {1, 2} 2 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (by rw [dist_comm]; exact hpair.1),
    hcl_single {3, 4} 3 4 (Or.inr rfl) (by decide) (by decide) (by decide) hpair.2,
    hcl_single {3, 4} 4 3 (Or.inr rfl) (by decide) (by decide) (by decide)
      (by rw [dist_comm]; exact hpair.2)⟩
  set k := ⌊t / 2⌋; set s := t - 2 * (k : ℝ); have hfl := Int.floor_eq_iff.mp (rfl : ⌊t / 2⌋ = k)
  have hs_pos : 0 < s := (eq_or_lt_of_le (show 2 * (k : ℝ) ≤ t by linarith)).elim
    (fun hEq ↦ absurd hEq.symm (hne k)) (fun hgt ↦ by dsimp [s]; linarith)
  have hU_sq : ‖((torusC0 * Real.exp (-s) - 1 : ℝ) : AddCircle (4 : ℝ))‖ ^ 2 <
      ‖((2 * s - 1 + torusC0 * Real.exp (-s) : ℝ) : AddCircle (4 : ℝ))‖ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                     exact torus_y_dist_lt hs_pos (by dsimp [s]; linarith))
  have hx : ‖torusDelta 0 t 0 1‖ = 1 / 2 ∧ ‖torusDelta 0 t 0 2‖ = 3 / 5 ∧
      ‖torusDelta 0 t 0 3‖ = 1 / 2 ∧ ‖torusDelta 0 t 0 4‖ = 3 / 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [torusDelta]
      simp only [torusLiftPos, planarVec_ofLp_zero]
      rw [addCircle4_norm_coe_of_abs_le (by norm_num)]
      norm_num
  have hy_eq : ∀ (j : Fin 5) (z : ℝ) (n : ℤ),
      (if Even k then (1 : ℝ) else -1) * (s - 2 + torusC0 * Real.exp (-s)) -
        (torusLiftPos t j).ofLp 1 = z + 4 * (n : ℝ) →
      torusDelta 1 t 0 j = (z : AddCircle (4 : ℝ)) := fun j z n h ↦ by
    dsimp only [torusDelta, torusLiftPos, torusSegY]; simp only [planarVec_ofLp_one]
    change (((if Even k then (1 : ℝ) else -1) * (s - 2 + torusC0 * Real.exp (-s)) -
      (torusLiftPos t j).ofLp 1 : ℝ) : AddCircle (4 : ℝ)) = _; rw [h, addCircle4_coe_add_four_mul]
  by_cases hev : Even k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]; rcases hev with ⟨m, hm⟩
    have ht_eq : t = 4 * (m : ℝ) + s := by dsimp [s]; rw [hm]; push_cast; ring
    have hy01 := hy_eq 1 (torusC0 * Real.exp (-s) - 1) (-m) (by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h)]; simp [torusLiftPos, ht_eq]; ring)
    have hy02 := hy_eq 2 (torusC0 * Real.exp (-s) - 1) (-m) (by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h)]; simp [torusLiftPos, ht_eq]; ring)
    have hy03 := hy_eq 3 (2 * s - 1 + torusC0 * Real.exp (-s)) m (by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h)]; simp [torusLiftPos, ht_eq]; ring)
    have hy04 := hy_eq 4 (2 * s - 1 + torusC0 * Real.exp (-s)) m (by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h)]; simp [torusLiftPos, ht_eq]; ring)
    exact torus_agent0_closest hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hy01 hy02 hy03 hy04 hU_sq (by decide)
      (fun m' hm0 ↦ by fin_cases m' <;> simp at hm0 ⊢)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
    rcases Int.not_even_iff_odd.mp hev with ⟨m, hm⟩
    have ht_eq : t = 4 * (m : ℝ) + 2 + s := by dsimp [s]; rw [hm]; push_cast; ring
    have hy03 := hy_eq 3 (-(torusC0 * Real.exp (-s) - 1)) (m + 1) (by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]; simp [torusLiftPos, ht_eq]; ring)
    have hy04 := hy_eq 4 (-(torusC0 * Real.exp (-s) - 1)) (m + 1) (by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]; simp [torusLiftPos, ht_eq]; ring)
    have hy01 := hy_eq 1 (-(2 * s - 1 + torusC0 * Real.exp (-s))) (-m) (by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]; simp [torusLiftPos, ht_eq]; ring)
    have hy02 := hy_eq 2 (-(2 * s - 1 + torusC0 * Real.exp (-s))) (-m) (by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]; simp [torusLiftPos, ht_eq]; ring)
    rw [AddCircle.coe_neg] at hy03 hy04 hy01 hy02
    exact torus_agent0_closest hx.2.2.1 hx.2.2.2 hx.1 hx.2.1 hy03 hy04 hy01 hy02
      (by simpa only [norm_neg] using hU_sq) (by decide)
      (fun m' hm0 ↦ by fin_cases m' <;> simp at hm0 ⊢)

private lemma torusLiftVel_hasDerivAt {t : ℝ} (hne : ∀ k : ℤ, t ≠ 2 * (k : ℝ)) (i : Fin 5) :
    HasDerivAt (fun τ ↦ torusLiftVel τ i)
      (sharpQClosestForce (strictClosestNeighbors 1) 1 (torusPos t) (torusLiftVel t) i) t := by
  rcases torus_strictClosestNeighbors hne with ⟨h0, h1, h2, h3, h4⟩; rw [sharpQClosestForce_def]
  have hconst : ∀ (a b : Fin 5), strictClosestNeighbors 1 (torusPos t) a = {b} →
      torusLiftVel t a = torusLiftVel t b → (∀ τ, torusLiftVel τ a = torusLiftVel t a) →
      HasDerivAt (fun τ ↦ torusLiftVel τ a)
        (-((1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ strictClosestNeighbors 1 (torusPos t) a,
          (torusLiftVel t a - torusLiftVel t j)) t := fun a b hnb heq hc ↦ by
    rw [hnb, Finset.sum_singleton, heq, sub_self, smul_zero, funext hc]
    exact hasDerivAt_const t _
  match i with
  | 0 =>
    set k := ⌊t / 2⌋; have hfl := Int.floor_eq_iff.mp (rfl : ⌊t / 2⌋ = k)
    have hgt : 2 * (k : ℝ) < t := (eq_or_lt_of_le (show 2 * (k : ℝ) ≤ t by linarith)).elim
      (fun hEq ↦ absurd hEq.symm (hne k)) id
    have hlt : t < 2 * ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hdv := hasDerivAt_planarVec (hasDerivAt_const t 0)
      (((hasDerivAt_torusSeg k t).2.hasDerivWithinAt.congr
        (fun τ (hτ : τ ∈ Set.Icc _ _) ↦ (torusLift_eq_on_Icc k hτ.1 hτ.2).2)
        (torusLift_eq_on_Icc k hgt.le hlt.le).2).hasDerivAt (Icc_mem_nhds hgt hlt))
    rw [show (fun τ ↦ torusLiftVel τ 0) = fun τ ↦ planarVec 0 ((torusLiftVel τ 0).ofLp 1) from
      funext fun τ ↦ by ext j; fin_cases j <;> simp [torusLiftVel], h0]
    convert hdv using 1
    have hv0 : torusLiftVel t 0 = planarVec 0 ((if Even k then (1 : ℝ) else -1) *
      (1 - torusC0 * Real.exp (-(t - 2 * (k : ℝ))))) := rfl
    by_cases hev : Even k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), Finset.sum_singleton, hv0,
        show torusLiftVel t 1 = planarVec 0 1 from rfl,
        ite_eq_left_iff.mpr (fun h ↦ absurd hev h), planarVec_sub, neg_smul, planarVec_smul,
        planarVec_neg, planarVec_eq_iff]
      exact ⟨by norm_num, by push_cast; ring⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), Finset.sum_singleton, hv0,
        show torusLiftVel t 3 = planarVec 0 (-1) from rfl,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hev), planarVec_sub, neg_smul, planarVec_smul,
        planarVec_neg, planarVec_eq_iff]
      exact ⟨by norm_num, by push_cast; ring⟩
  | 1 => exact hconst 1 2 h1 rfl fun _ ↦ rfl
  | 2 => exact hconst 2 1 h2 rfl fun _ ↦ rfl
  | 3 => exact hconst 3 4 h3 rfl fun _ ↦ rfl
  | 4 => exact hconst 4 3 h4 rfl fun _ ↦ rfl

/-- Periodic flat-torus eternal-switching counterexample on `Torus2D (4 : ℝ)`: a globally $C^1$
five-agent trajectory solving the sharp $q = 1$ alignment ODE on every inter-switching interval
`(2k, 2k + 2)` whose closest-neighbor set `strictClosestNeighbors 1` (and `cuckerDongNeighbors 1`)
oscillates eternally between `{1}` and `{3}`, so neither neighbor sets, velocities, nor
accelerations stabilize as `t → ∞`. -/
theorem torus_periodic_switching_counterexample :
    (∀ t : ℝ, ∀ i : Fin 5, HasDerivAt (fun τ ↦ torusLiftPos τ i) (torusLiftVel t i) t) ∧
      (∀ t : ℝ, (∀ k : ℤ, t ≠ 2 * (k : ℝ)) →
        strictClosestNeighbors 1 (torusPos t) 0 = (if Even ⌊t / 2⌋ then {1} else {3}) ∧
        cuckerDongNeighbors 1 (torusPos t) 0 = (if Even ⌊t / 2⌋ then {1} else {3}) ∧
        ∀ i : Fin 5, HasDerivAt (fun τ ↦ torusLiftVel τ i)
          (sharpQClosestForce (strictClosestNeighbors 1) 1 (torusPos t) (torusLiftVel t) i) t) ∧
      ¬ HasNeighborStabilization (strictClosestNeighbors 1) torusPos ∧
      ¬ HasNeighborStabilization (cuckerDongNeighbors 1) torusPos ∧
      (¬ ∃ v_lim : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun t : ℝ ↦ torusLiftVel t 0) atTop (nhds v_lim)) ∧
      ¬ HasAccelerationDecay torusLiftVel := by
  have hCD0 : ∀ t : ℝ, (∀ k : ℤ, t ≠ 2 * (k : ℝ)) →
      cuckerDongNeighbors 1 (torusPos t) 0 = (if Even ⌊t / 2⌋ then {1} else {3}) := fun t hne ↦ by
    have hs := (torus_strictClosestNeighbors hne).1
    exact (cuckerDongNeighbors_eq_strictClosestNeighbors_of_card_le (by omega)
      (by rw [hs]; split_ifs <;> simp)).trans hs
  have hmid : ∀ m : ℕ, (∀ k : ℤ, (4 * (m : ℝ) + 1) ≠ 2 * (k : ℝ)) ∧
      (∀ k : ℤ, (4 * (m : ℝ) + 3) ≠ 2 * (k : ℝ)) ∧
      ⌊(4 * (m : ℝ) + 1) / 2⌋ = 2 * (m : ℤ) ∧ ⌊(4 * (m : ℝ) + 3) / 2⌋ = 2 * (m : ℤ) + 1 :=
    fun m ↦ ⟨fun k hEq ↦ by have : (4 * (m : ℤ) + 1 : ℤ) = 2 * k := by exact_mod_cast hEq;
                            omega,
      fun k hEq ↦ by have : (4 * (m : ℤ) + 3 : ℤ) = 2 * k := by exact_mod_cast hEq;
                     omega,
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  have hno_stab : ∀ nb : (Fin 5 → Torus2D 4) → Fin 5 → Finset (Fin 5),
      (∀ t, (∀ k : ℤ, t ≠ 2 * (k : ℝ)) →
        nb (torusPos t) 0 = (if Even ⌊t / 2⌋ then {1} else {3})) →
      ¬ HasNeighborStabilization nb torusPos := fun nb hnb ⟨T₀, _, hstab⟩ ↦ by
    rcases hstab 0 with ⟨S, hS⟩; obtain ⟨m, hm⟩ := exists_nat_ge T₀
    obtain ⟨hne1, hne3, hfl1, hfl3⟩ := hmid m
    have h1 := (hnb _ hne1).symm.trans (hS _ (by linarith))
    have h3 := (hnb _ hne3).symm.trans (hS _ (by linarith))
    rw [hfl1, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul _) h)] at h1
    rw [hfl3, ite_eq_right_iff.mpr
      (fun h ↦ absurd h (Int.even_add_one.not_left.mpr (even_two_mul _)))] at h3
    exact absurd (Finset.ext_iff.mp (h1.trans h3.symm) 1) (by decide)
  have hv1 : ∀ m : ℕ, torusLiftVel (4 * (m : ℝ) + 1) 0 =
      planarVec 0 (1 - torusC0 * Real.exp (-1)) := fun m ↦ by
    dsimp only [torusLiftVel, torusSegVy]
    rw [(hmid m).2.2.1, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul _) h), one_mul]
    congr 3; push_cast; ring_nf
  have hv3 : ∀ m : ℕ, torusLiftVel (4 * (m : ℝ) + 3) 0 =
      planarVec 0 (-(1 - torusC0 * Real.exp (-1))) := fun m ↦ by
    dsimp only [torusLiftVel, torusSegVy]; rw [(hmid m).2.2.2, ite_eq_right_iff.mpr
      (fun h ↦ absurd h (Int.even_add_one.not_left.mpr (even_two_mul _))), neg_one_mul]
    congr 3; push_cast; ring_nf
  have hseq : ∀ c : ℝ, Tendsto (fun m : ℕ ↦ 4 * (m : ℝ) + c) atTop atTop := fun c ↦
    tendsto_atTop_add_const_right atTop c
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  refine ⟨torusLiftPos_hasDerivAt,
    fun t hne ↦ ⟨(torus_strictClosestNeighbors hne).1, hCD0 t hne, torusLiftVel_hasDerivAt hne⟩,
    hno_stab _ (fun _ hne ↦ (torus_strictClosestNeighbors hne).1), hno_stab _ hCD0,
    fun ⟨v_lim, hlim⟩ ↦ ?_, fun hdec ↦ ?_⟩
  · have hlim1 := hlim.comp (hseq 1); have hlim3 := hlim.comp (hseq 3)
    simp only [Function.comp_def, hv1] at hlim1; simp only [Function.comp_def, hv3] at hlim3
    have heq := planarVec_eq_iff.mp
      ((tendsto_const_nhds_iff.mp hlim1).trans (tendsto_const_nhds_iff.mp hlim3).symm)
    have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp (1 : ℝ); have hmul := Real.exp_add (-1) 1
      rw [neg_add_cancel, Real.exp_zero] at hmul; nlinarith
    have := mul_le_mul_of_nonneg_left hexp_half (zero_le_one.trans torusC0_bounds.1.le)
    nlinarith [torusC0_bounds.2, heq.2]
  · have hd1 : ∀ m : ℕ, deriv (fun s : ℝ ↦ torusLiftVel s 0) (4 * (m : ℝ) + 1) =
        planarVec 0 (torusC0 * Real.exp (-1)) := fun m ↦ by
      obtain ⟨hne1, _, hfl1, _⟩ := hmid m
      rw [(torusLiftVel_hasDerivAt hne1 0).deriv, sharpQClosestForce_def,
        (torus_strictClosestNeighbors hne1).1, hfl1,
        ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul _) h), Finset.sum_singleton, hv1 m,
        show torusLiftVel (4 * (m : ℝ) + 1) 1 = planarVec 0 1 from rfl,
        planarVec_sub, neg_smul, planarVec_smul, planarVec_neg, planarVec_eq_iff]
      constructor
      · norm_num
      · push_cast
        ring
    have hlim1 := (hdec 0).comp (hseq 1)
    simp only [Function.comp_def, hd1] at hlim1
    have hlim0 : planarVec 0 (torusC0 * Real.exp (-1)) = planarVec 0 0 := by
      rw [← planarVec_zero] at hlim1
      exact tendsto_const_nhds_iff.mp hlim1
    have heq := planarVec_eq_iff.mp hlim0
    linarith [heq.2, mul_pos (zero_lt_one.trans torusC0_bounds.1) (Real.exp_pos (-1))]

end TorusCounterexample

/-! ### Part 3: Communication-Weighted Sharp System (`\eqref{phi-sys}`) and Ill-Posedness -/

section WeightedSharpSystem

/-- Trajectory `(x, v)` solving the communication-weighted sharp $q$-closest ODE system
`\eqref{phi-sys}` on `s ⊆ ℝ` with scalar communication weight `ψ : ℝ → ℝ`. -/
structure IsWeightedSharpQClosestSolution {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (neighbors : (ι → V) → ι → Finset ι) (ψ : ℝ → ℝ) (q : ℕ) (s : Set ℝ)
    (x v : ℝ → ι → V) : Prop where
  /-- Position trajectory is continuous on `closure s`. -/
  continuousOn_pos : ContinuousOn x (closure s)
  /-- Velocity trajectory is continuous on `closure s`. -/
  continuousOn_vel : ContinuousOn v (closure s)
  /-- Position derivative within `s` equals velocity. -/
  hasDerivWithinAt_pos : ∀ t ∈ s, ∀ i : ι, HasDerivWithinAt (fun τ ↦ x τ i) (v t i) s t
  /-- Velocity derivative within `s` equals `weightedSharpQClosestForce`. -/
  hasDerivWithinAt_vel : ∀ t ∈ s, ∀ i : ι,
    HasDerivWithinAt (fun τ ↦ v τ i)
      (weightedSharpQClosestForce neighbors ψ q (x t) (v t) i) s t

private def commWeightBump : ContDiffBump (0 : ℝ) :=
  ⟨5, 6, by norm_num, by norm_num⟩

/-- Smooth nonnegative scalar communication weight `ψ : ℝ → ℝ` equal to `1` on `[-5, 5]` and
vanishing for `|s| ≥ 6` (in particular `ψ(s) → 0` as `s → ∞`). -/
def smoothDecayingCommWeight (s : ℝ) : ℝ := commWeightBump s

/-- `smoothDecayingCommWeight` is $C^\infty$ on `ℝ`. -/
theorem contDiff_smoothDecayingCommWeight :
    ContDiff ℝ (⊤ : ℕ∞) smoothDecayingCommWeight :=
  commWeightBump.contDiff

/-- `smoothDecayingCommWeight` is pointwise nonnegative. -/
theorem smoothDecayingCommWeight_nonneg (s : ℝ) : 0 ≤ smoothDecayingCommWeight s :=
  commWeightBump.nonneg' s

/-- `smoothDecayingCommWeight s → 0` as `s → ∞`. -/
theorem tendsto_smoothDecayingCommWeight_atTop :
    Tendsto smoothDecayingCommWeight atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (6 : ℝ)] with s hs
  symm
  exact commWeightBump.zero_of_le_dist (by
    change (6 : ℝ) ≤ dist s 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact hs)

private lemma smoothDecayingCommWeight_eq_one_of_dist_le {X : Type*} [PseudoMetricSpace X]
    {a b : X} (hd : dist a b ≤ 5) : smoothDecayingCommWeight (dist a b) = 1 :=
  commWeightBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hd)

private lemma dist_example1BranchPos_le_five {σ_s ε t : ℝ} (hσ : σ_s = 1 ∨ σ_s = -1)
    (hε : |ε| ≤ 1 / 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 5) :
    dist (example1BranchPos 1 σ_s 0 ε t i) (example1BranchPos 1 σ_s 0 ε t j) ≤ 5 := by
  have hd_lo : 0 ≤ t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t)) := by
    have hexp := Real.add_one_le_exp (-1 * t)
    linarith
  have hd_hi : t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t)) ≤ 1 := by
    have hexp := Real.exp_pos (-1 * t)
    have hexp1 : Real.exp (-1 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    linarith [ht.2]
  obtain ⟨hε1, hε2⟩ := abs_le.mp hε
  have hy0 : |ε + σ_s * (t - (1 : ℝ)⁻¹ * (1 - Real.exp (-1 * t)))| ≤ 3 / 2 := by
    rcases hσ with rfl | rfl <;> (rw [abs_le]; constructor <;> linarith)
  have hcoord : ∀ k : Fin 5, |(example1BranchPos 1 σ_s 0 ε t k).ofLp 0| ≤ 3 / 2 ∧
      |(example1BranchPos 1 σ_s 0 ε t k).ofLp 1| ≤ 3 / 2 := fun k ↦ by
    fin_cases k <;> simp only [example1BranchPos_def, planarVec_ofLp_zero, planarVec_ofLp_one]
    · exact ⟨by norm_num, hy0⟩
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    · exact ⟨by norm_num, abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  obtain ⟨hxi1, hxi2⟩ := abs_le.mp (hcoord i).1
  obtain ⟨hyi1, hyi2⟩ := abs_le.mp (hcoord i).2
  obtain ⟨hxj1, hxj2⟩ := abs_le.mp (hcoord j).1
  obtain ⟨hyj1, hyj2⟩ := abs_le.mp (hcoord j).2
  refine (sq_le_sq₀ dist_nonneg (by norm_num)).mp ?_
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ((example1BranchPos 1 σ_s 0 ε t i).ofLp 0 -
      (example1BranchPos 1 σ_s 0 ε t j).ofLp 0),
    sq_nonneg ((example1BranchPos 1 σ_s 0 ε t i).ofLp 1 -
      (example1BranchPos 1 σ_s 0 ε t j).ofLp 1)]

/-- Ill-posedness of the communication-weighted sharp $q$-closest system `\eqref{phi-sys}`: for the
$C^\infty$ nonnegative scalar weight `ψ = smoothDecayingCommWeight` satisfying
`Tendsto ψ atTop (nhds 0)`, two distinct trajectories start at `(example1InitPos, example1InitVel)`
and solve `IsWeightedSharpQClosestSolution (strictClosestNeighbors 1) ψ 1 (Set.Ioc 0 1)`, while
vertical perturbations `x_0(0) = (0, ε)` (`0 < |ε| ≤ 1/2`) exhibit a `t = 1` limit jump
`2 * Real.exp (-1) > 1 / 10`. -/
theorem weighted_sharp_q_one_ill_posedness :
    let ψ := smoothDecayingCommWeight
    let xPos := fun ε ↦ example1BranchPos 1 1 0 ε; let vPos := example1BranchVel 1 1
    let xNeg := fun ε ↦ example1BranchPos 1 (-1) 0 ε; let vNeg := example1BranchVel 1 (-1)
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ s : ℝ, 0 ≤ ψ s) ∧ Tendsto ψ atTop (nhds 0) ∧
      xPos 0 0 = example1InitPos ∧ vPos 0 = example1InitVel ∧
      xNeg 0 0 = example1InitPos ∧ vNeg 0 = example1InitVel ∧
      IsWeightedSharpQClosestSolution (strictClosestNeighbors 1) ψ 1 (Set.Ioc 0 1) (xPos 0) vPos ∧
      IsWeightedSharpQClosestSolution (strictClosestNeighbors 1) ψ 1 (Set.Ioc 0 1) (xNeg 0) vNeg ∧
      (∀ ε, 0 < ε → ε ≤ 1 / 2 →
        IsWeightedSharpQClosestSolution (strictClosestNeighbors 1) ψ 1
          (Set.Ioc 0 1) (xPos ε) vPos) ∧
      (∀ ε, -1 / 2 ≤ ε → ε < 0 →
        IsWeightedSharpQClosestSolution (strictClosestNeighbors 1) ψ 1
          (Set.Ioc 0 1) (xNeg ε) vNeg) ∧
      Tendsto (fun ε : ℝ ↦ xPos ε 1 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (planarVec 0 (Real.exp (-1)))) ∧
      Tendsto (fun ε : ℝ ↦ xNeg ε 1 0) (nhdsWithin 0 (Set.Iio 0))
        (nhds (planarVec 0 (-Real.exp (-1)))) ∧
      1 / 10 < ‖planarVec 0 (Real.exp (-1)) - planarVec 0 (-Real.exp (-1))‖ := by
  intro ψ xPos vPos xNeg vNeg
  have hex := example1_repaired_q_one_nonuniqueness_and_instability
  have hclos : closure (Set.Ioc (0 : ℝ) 1) ⊆ closure (Set.Ioi (0 : ℝ)) :=
    closure_mono Set.Ioc_subset_Ioi_self
  have hlift : ∀ {σ_s ε : ℝ}, (σ_s = 1 ∨ σ_s = -1) → |ε| ≤ 1 / 2 →
      IsSharpQClosestSolution (strictClosestNeighbors 1) 1 (Set.Ioi 0)
        (example1BranchPos 1 σ_s 0 ε) (example1BranchVel 1 σ_s) →
      IsWeightedSharpQClosestSolution (strictClosestNeighbors 1) ψ 1 (Set.Ioc 0 1)
        (example1BranchPos 1 σ_s 0 ε) (example1BranchVel 1 σ_s) := by
    intro σ_s ε hσ hε hs
    refine ⟨hs.continuousOn_pos.mono hclos, hs.continuousOn_vel.mono hclos,
      fun t ht i ↦ (hs.hasDerivWithinAt_pos t ht.1 i).mono Set.Ioc_subset_Ioi_self,
      fun t ht i ↦ ?_⟩
    have hEq : weightedSharpQClosestForce (strictClosestNeighbors 1) ψ 1
        (example1BranchPos 1 σ_s 0 ε t) (example1BranchVel 1 σ_s t) i =
        sharpQClosestForce (strictClosestNeighbors 1) 1
          (example1BranchPos 1 σ_s 0 ε t) (example1BranchVel 1 σ_s t) i := by
      rw [weightedSharpQClosestForce_def, sharpQClosestForce_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change smoothDecayingCommWeight
          (dist (example1BranchPos 1 σ_s 0 ε t i) (example1BranchPos 1 σ_s 0 ε t j)) • _ = _
      rw [smoothDecayingCommWeight_eq_one_of_dist_le
        (dist_example1BranchPos_le_five hσ hε ⟨ht.1.le, ht.2⟩ i j), one_smul]
    rw [hEq]
    exact (hs.hasDerivWithinAt_vel t ht.1 i).mono Set.Ioc_subset_Ioi_self
  exact ⟨contDiff_smoothDecayingCommWeight, smoothDecayingCommWeight_nonneg,
    tendsto_smoothDecayingCommWeight_atTop,
    hex.1, hex.2.1, hex.2.2.1, hex.2.2.2.1,
    hlift (Or.inl rfl) (by norm_num) hex.2.2.2.2.1,
    hlift (Or.inr rfl) (by norm_num) hex.2.2.2.2.2.1,
    fun ε hε0 hε1 ↦ hlift (Or.inl rfl) (by rw [abs_of_pos hε0]; exact hε1)
      (hex.2.2.2.2.2.2.2.1 ε hε0),
    fun ε hε1 hε0 ↦ hlift (Or.inr rfl) (by rw [abs_of_neg hε0]; linarith)
      (hex.2.2.2.2.2.2.2.2.1 ε hε0),
    hex.2.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end WeightedSharpSystem

end Papers.arxiv_2210_05319
