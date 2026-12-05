module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Aleksander S. Mikhaylov,
   Victor S. Mikhaylov, Abdon E. Choque-Rivero, "Discretization of the wave equation on a metric
   graph", arXiv:2210.09274, https://arxiv.org/abs/2210.09274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Variational Derivation of Discrete Wave Equations and Node Conditions on Graphs

This module formalizes Section 3 and Conclusion 4.1 of Avdonin, Mikhaylov, Mikhaylov, and
Choque-Rivero (*Discretization of the wave equation on a metric graph*, arXiv:2210.09274):
1. **Discrete graph carrier and half-edge indexing**: `halfEdge`, `endpointIdx`, `neighborIdx`,
   `DiscreteGraphWaveField`, and `IsDiscreteVertexContinuous` on a finite metric graph `G`
   equipped with positive edge subdivision counts `N : BEdge → ℕ`.
2. **Discrete energies, action, and first variation**: `discreteKineticEnergy` (with general
   vertex masses `m : V → ℝ`), `discretePotentialEnergy`, `discreteAction`,
   `discreteFirstVariation`, `IsAdmissibleVariation`, and the exact discrete summation-by-parts
   identity `discreteFirstVariation_eq`.
3. **Variational characterization and nodal mass specializations**: `stationaryDiscreteAction_iff`,
   together with the four nodal mass regimes `kirchhoff_m_zero_iff` (`m = 0`),
   `kirchhoff_m_neg_one_iff` (`m v = -1`), `kirchhoff_m_matching_iff`
   (`m v = (deg(v) - 2) / 2`), and `kirchhoff_m_matching_deg_two_iff` (`deg(v) = 2`).
4. **Direct discrete graph wave problem and star-graph solution**: `IsDiscreteGraphWaveSolution`
   and an explicit non-trivial eternal wave solution `star3ImpulseWave` on the `3`-star graph
   `star3Graph` with `3` subdivisions per edge.

## Main declarations

- `halfEdge`, `endpointIdx`, `neighborIdx`
- `DiscreteGraphWaveField`, `IsDiscreteVertexContinuous`
- `discreteKineticEnergy`, `discretePotentialEnergy`, `discreteAction`, `discreteFirstVariation`
- `IsAdmissibleVariation`, `discreteFirstVariation_eq`, `stationaryDiscreteAction_iff`
- `kirchhoff_m_zero_iff`, `kirchhoff_m_neg_one_iff`, `kirchhoff_m_matching_iff`,
  `kirchhoff_m_matching_deg_two_iff`
- `IsDiscreteGraphWaveSolution`, `star3Graph`, `star3ImpulseWave`,
  `star3ImpulseWave_isSolution`

## Source correspondence

- `wileyNJD-AMA.tex` (arXiv:2210.09274):
  - Section 3: `DiscreteGraphWaveField`,
    `IsDiscreteVertexContinuous`, `endpointIdx`, `neighborIdx`, `discreteKineticEnergy`,
    `discretePotentialEnergy`, `discreteAction`, `discreteFirstVariation`.
  - Section 3 (, , , Remark 3.1
    ): `discreteFirstVariation_eq`, `stationaryDiscreteAction_iff`.
  - Section 3 (Remarks 3.2–3.4, , ,
    ): `kirchhoff_m_zero_iff`, `kirchhoff_m_neg_one_iff`,
    `kirchhoff_m_matching_iff`, `kirchhoff_m_matching_deg_two_iff`.
  - Section 4 & Conclusion 4.1 (–):
    `IsDiscreteGraphWaveSolution`, `star3Graph`, `star3ImpulseWave`,
    `star3ImpulseWave_isSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09274

section HalfEdgeIndexing

variable {V BEdge : Type*} {G : MetricGraph V BEdge Empty}

/-- Finite type structure on `G.IncidHalfEdge v` induced by `G.incidHalfEdgeEquivSum v`. -/
@[instance_reducible]
def instFintypeDiscreteIncidHalfEdge [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (v : V) : Fintype (G.IncidHalfEdge v) :=
  Fintype.ofEquiv _ (G.incidHalfEdgeEquivSum v).symm

/-- Underlying bounded edge of an oriented incident half-edge at vertex `v`. -/
def halfEdge {v : V} : G.IncidHalfEdge v → BEdge
  | .outEdge e _ => e
  | .inEdge e _ => e
/-- Definitional unfolding of `halfEdge` on an outgoing half-edge. -/
@[simp, grind =] lemma halfEdge_outEdge {v : V} (e : BEdge) (h : G.src e = v) :
    halfEdge (.outEdge e h : G.IncidHalfEdge v) = e := rfl
/-- Definitional unfolding of `halfEdge` on an incoming half-edge. -/
@[simp, grind =] lemma halfEdge_inEdge {v : V} (e : BEdge) (h : G.tgt e = v) :
    halfEdge (.inEdge e h : G.IncidHalfEdge v) = e := rfl

/-- Spatial grid index (`0` or `N e`) at the vertex endpoint of an incident half-edge. -/
def endpointIdx (N : BEdge → ℕ) {v : V} : G.IncidHalfEdge v → ℕ
  | .outEdge _ _ => 0
  | .inEdge e _ => N e
/-- Endpoint spatial index of an outgoing half-edge is `0`. -/
@[simp, grind =] lemma endpointIdx_outEdge (N : BEdge → ℕ) {v : V} (e : BEdge) (h : G.src e = v) :
    endpointIdx N (.outEdge e h : G.IncidHalfEdge v) = 0 := rfl
/-- Endpoint spatial index of an incoming half-edge is `N e`. -/
@[simp, grind =] lemma endpointIdx_inEdge (N : BEdge → ℕ) {v : V} (e : BEdge) (h : G.tgt e = v) :
    endpointIdx N (.inEdge e h : G.IncidHalfEdge v) = N e := rfl

/-- Adjacent spatial grid index (`1` or `N e - 1`) one step away from the vertex endpoint along an
incident half-edge. -/
def neighborIdx (N : BEdge → ℕ) {v : V} : G.IncidHalfEdge v → ℕ
  | .outEdge _ _ => 1
  | .inEdge e _ => N e - 1
/-- Adjacent interior spatial index of an outgoing half-edge is `1`. -/
@[simp, grind =] lemma neighborIdx_outEdge (N : BEdge → ℕ) {v : V} (e : BEdge) (h : G.src e = v) :
    neighborIdx N (.outEdge e h : G.IncidHalfEdge v) = 1 := rfl
/-- Adjacent interior spatial index of an incoming half-edge is `N e - 1`. -/
@[simp, grind =] lemma neighborIdx_inEdge (N : BEdge → ℕ) {v : V} (e : BEdge) (h : G.tgt e = v) :
    neighborIdx N (.inEdge e h : G.IncidHalfEdge v) = N e - 1 := rfl

end HalfEdgeIndexing

attribute [local instance] instFintypeDiscreteIncidHalfEdge

section DiscreteWaveField

variable {V BEdge : Type*}

/-- Space-time discrete displacement field on a subdivided metric graph `G` with edge
subdivisions `N : BEdge → ℕ` and discrete time `t : ℤ`. -/
@[ext]
structure DiscreteGraphWaveField (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ) where
  /-- Edge displacement $u^e_{j, t} \in \mathbb{R}$ at grid node $j \in \{0, \dots, N_e\}$ and
  time $t \in \mathbb{Z}$. -/
  uEdge : BEdge → ℕ → ℤ → ℝ
  /-- Vertex displacement $u(v, t) \in \mathbb{R}$ at vertex $v \in V$ and
  time $t \in \mathbb{Z}$. -/
  uVert : V → ℤ → ℝ
/-- Vertex continuity of a discrete wave field: every incident half-edge agrees at its endpoint
index with the displacement at its incident vertex. -/
def IsDiscreteVertexContinuous {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (u : DiscreteGraphWaveField G N) : Prop :=
  ∀ (v : V) (h : G.IncidHalfEdge v) (t : ℤ),
    u.uEdge (halfEdge h) (endpointIdx N h) t = u.uVert v t
/-- Definitional unfolding of `IsDiscreteVertexContinuous`. -/
lemma isDiscreteVertexContinuous_def {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (u : DiscreteGraphWaveField G N) :
    IsDiscreteVertexContinuous u ↔
      ∀ (v : V) (h : G.IncidHalfEdge v) (t : ℤ),
        u.uEdge (halfEdge h) (endpointIdx N h) t = u.uVert v t := Iff.rfl
/-- Characterization of vertex continuity in terms of edge source and target endpoints. -/
theorem isDiscreteVertexContinuous_iff_endpoints {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (u : DiscreteGraphWaveField G N) :
    IsDiscreteVertexContinuous u ↔
      ∀ (e : BEdge) (t : ℤ),
        u.uEdge e 0 t = u.uVert (G.src e) t ∧ u.uEdge e (N e) t = u.uVert (G.tgt e) t := by
  refine ⟨fun hc e t ↦ ⟨hc (G.src e) (.outEdge e rfl) t, hc (G.tgt e) (.inEdge e rfl) t⟩, ?_⟩
  intro h v η t
  cases η with
  | outEdge e he => simpa [he] using (h e t).1
  | inEdge e he => simpa [he] using (h e t).2
  | ray r _ => nomatch r
end DiscreteWaveField

section DiscreteEnergiesAndAction
variable {V BEdge : Type*}

/-- Discrete kinetic energy $T_D(t)$ at time step `t` with vertex mass adjustments `m : V → ℝ`
(`m = 0` gives unit vertex weights `1 + 0 = 1`). -/
noncomputable def discreteKineticEnergy [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (m : V → ℝ) (u : DiscreteGraphWaveField G N) (t : ℤ) : ℝ :=
  (∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1), (u.uEdge e j t - u.uEdge e j (t - 1)) ^ 2 / 2) +
    ∑ v : V, (1 + m v) * ((u.uVert v t - u.uVert v (t - 1)) ^ 2 / 2)
/-- Definitional unfolding of `discreteKineticEnergy`. -/
lemma discreteKineticEnergy_def [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (m : V → ℝ) (u : DiscreteGraphWaveField G N) (t : ℤ) :
    discreteKineticEnergy G N m u t =
      (∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1), (u.uEdge e j t - u.uEdge e j (t - 1)) ^ 2 / 2) +
        ∑ v : V, (1 + m v) * ((u.uVert v t - u.uVert v (t - 1)) ^ 2 / 2) := rfl

/-- Discrete potential energy $U_D(t)$ at time step `t`. -/
noncomputable def discretePotentialEnergy [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (u : DiscreteGraphWaveField G N) (t : ℤ) : ℝ :=
  ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e), (u.uEdge e j t - u.uEdge e (j - 1) t) ^ 2 / 2
/-- Definitional unfolding of `discretePotentialEnergy`. -/
lemma discretePotentialEnergy_def [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (u : DiscreteGraphWaveField G N) (t : ℤ) :
    discretePotentialEnergy G N u t =
      ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e), (u.uEdge e j t - u.uEdge e (j - 1) t) ^ 2 / 2 := rfl

/-- Discrete action functional $S[u] = \sum_{t=1}^T T_D(t) - \sum_{t=0}^T U_D(t)$ on `[0, T]`. -/
noncomputable def discreteAction [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (m : V → ℝ) (T : ℕ) (u : DiscreteGraphWaveField G N) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, discreteKineticEnergy G N m u (t : ℤ)) -
    ∑ t ∈ Finset.Icc 0 T, discretePotentialEnergy G N u (t : ℤ)
/-- Definitional unfolding of `discreteAction`. -/
lemma discreteAction_def [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (m : V → ℝ) (T : ℕ) (u : DiscreteGraphWaveField G N) :
    discreteAction G N m T u =
      (∑ t ∈ Finset.Icc 1 T, discreteKineticEnergy G N m u (t : ℤ)) -
        ∑ t ∈ Finset.Icc 0 T, discretePotentialEnergy G N u (t : ℤ) := rfl

/-- First variation $\delta S[u, h]$ of the discrete action along variation `h`. -/
noncomputable def discreteFirstVariation [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (m : V → ℝ) (T : ℕ) (u h : DiscreteGraphWaveField G N) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
      (u.uEdge e j (t : ℤ) - u.uEdge e j ((t : ℤ) - 1)) *
        (h.uEdge e j (t : ℤ) - h.uEdge e j ((t : ℤ) - 1))) +
    (∑ t ∈ Finset.Icc 1 T, ∑ v : V,
      (1 + m v) * (u.uVert v (t : ℤ) - u.uVert v ((t : ℤ) - 1)) *
        (h.uVert v (t : ℤ) - h.uVert v ((t : ℤ) - 1))) -
    ∑ t ∈ Finset.Icc 0 T, ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
      (u.uEdge e j (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) *
        (h.uEdge e j (t : ℤ) - h.uEdge e (j - 1) (t : ℤ))
/-- Definitional unfolding of `discreteFirstVariation`. -/
lemma discreteFirstVariation_def [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (m : V → ℝ) (T : ℕ) (u h : DiscreteGraphWaveField G N) :
    discreteFirstVariation G N m T u h =
      (∑ t ∈ Finset.Icc 1 T, ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
          (u.uEdge e j (t : ℤ) - u.uEdge e j ((t : ℤ) - 1)) *
            (h.uEdge e j (t : ℤ) - h.uEdge e j ((t : ℤ) - 1))) +
        (∑ t ∈ Finset.Icc 1 T, ∑ v : V,
          (1 + m v) * (u.uVert v (t : ℤ) - u.uVert v ((t : ℤ) - 1)) *
            (h.uVert v (t : ℤ) - h.uVert v ((t : ℤ) - 1))) -
        ∑ t ∈ Finset.Icc 0 T, ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
          (u.uEdge e j (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) *
            (h.uEdge e j (t : ℤ) - h.uEdge e (j - 1) (t : ℤ)) := rfl

/-- Admissibility of a discrete variation `h`: vertex-continuous, vanishing at initial time `0`,
final time `T`, and on boundary vertices `Γ`. -/
def IsAdmissibleVariation {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (Γ : Set V) (T : ℕ) (h : DiscreteGraphWaveField G N) : Prop :=
  IsDiscreteVertexContinuous h ∧
    (∀ (e : BEdge) (j : ℕ), h.uEdge e j 0 = 0) ∧
    (∀ v : V, h.uVert v 0 = 0) ∧
    (∀ (e : BEdge) (j : ℕ), h.uEdge e j (T : ℤ) = 0) ∧
    (∀ v : V, h.uVert v (T : ℤ) = 0) ∧
    (∀ v ∈ Γ, ∀ t : ℤ, h.uVert v t = 0)
/-- Definitional unfolding of `IsAdmissibleVariation`. -/
lemma isAdmissibleVariation_def {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (Γ : Set V) (T : ℕ) (h : DiscreteGraphWaveField G N) :
    IsAdmissibleVariation Γ T h ↔
      IsDiscreteVertexContinuous h ∧
        (∀ (e : BEdge) (j : ℕ), h.uEdge e j 0 = 0) ∧
        (∀ v : V, h.uVert v 0 = 0) ∧
        (∀ (e : BEdge) (j : ℕ), h.uEdge e j (T : ℤ) = 0) ∧
        (∀ v : V, h.uVert v (T : ℤ) = 0) ∧
        (∀ v ∈ Γ, ∀ t : ℤ, h.uVert v t = 0) := Iff.rfl

end DiscreteEnergiesAndAction

section DiscreteVariationalCalculus

variable {V BEdge : Type*} [Fintype V] [DecidableEq V] [Fintype BEdge]

private lemma sum_Icc_time_sbp {T : ℕ} (hT : 1 ≤ T) (a b : ℤ → ℝ) (hb0 : b 0 = 0)
    (hbT : b (T : ℤ) = 0) :
    ∑ t ∈ Finset.Icc 1 T, (a (t : ℤ) - a ((t : ℤ) - 1)) * (b (t : ℤ) - b ((t : ℤ) - 1)) =
      ∑ t ∈ Finset.Icc 1 (T - 1),
        -(a ((t : ℤ) + 1) + a ((t : ℤ) - 1) - 2 * a (t : ℤ)) * b (t : ℤ) := by
  have hsplit :
      ∑ t ∈ Finset.Icc 1 T, (a (t : ℤ) - a ((t : ℤ) - 1)) * (b (t : ℤ) - b ((t : ℤ) - 1)) =
        (∑ t ∈ Finset.Icc 1 T, (a (t : ℤ) - a ((t : ℤ) - 1)) * b (t : ℤ)) -
          ∑ t ∈ Finset.Icc 1 T, (a (t : ℤ) - a ((t : ℤ) - 1)) * b ((t : ℤ) - 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have h1 : ∑ t ∈ Finset.Icc 1 T, (a (t : ℤ) - a ((t : ℤ) - 1)) * b (t : ℤ) =
      ∑ t ∈ Finset.Icc 1 (T - 1), (a (t : ℤ) - a ((t : ℤ) - 1)) * b (t : ℤ) := by
    rw [show Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp; omega), hbT, mul_zero, zero_add]
  have hshift :
      ∑ t ∈ Finset.Icc 1 T, (a (t : ℤ) - a ((t : ℤ) - 1)) * b ((t : ℤ) - 1) =
        ∑ s ∈ Finset.Icc 0 (T - 1), (a ((s : ℤ) + 1) - a (s : ℤ)) * b (s : ℤ) := by
    refine Finset.sum_nbij' (fun t ↦ t - 1) (fun s ↦ s + 1)
      (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
      (fun s hs ↦ by simp only [Finset.mem_Icc] at hs ⊢; omega)
      (fun t ht ↦ by simp only [Finset.mem_Icc] at ht; omega) (fun s _ ↦ by omega) fun t ht ↦ ?_
    simp only [Finset.mem_Icc] at ht
    rw [Int.ofNat_sub ht.1]; ring_nf
  have h2 : ∑ s ∈ Finset.Icc 0 (T - 1), (a ((s : ℤ) + 1) - a (s : ℤ)) * b (s : ℤ) =
      ∑ t ∈ Finset.Icc 1 (T - 1), (a ((t : ℤ) + 1) - a (t : ℤ)) * b (t : ℤ) := by
    rw [show Finset.Icc 0 (T - 1) = insert 0 (Finset.Icc 1 (T - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, hb0, mul_zero, zero_add]
  rw [hsplit, h1, hshift, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma sum_Icc_space_sbp {n : ℕ} (hn : 1 ≤ n) (x y : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, (x j - x (j - 1)) * (y j - y (j - 1)) =
      (∑ j ∈ Finset.Icc 1 (n - 1), ((x j - x (j - 1)) - (x (j + 1) - x j)) * y j) +
        (x 0 - x 1) * y 0 + (x n - x (n - 1)) * y n := by
  have hsplit : ∑ j ∈ Finset.Icc 1 n, (x j - x (j - 1)) * (y j - y (j - 1)) =
      (∑ j ∈ Finset.Icc 1 n, (x j - x (j - 1)) * y j) -
        ∑ j ∈ Finset.Icc 1 n, (x j - x (j - 1)) * y (j - 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∑ j ∈ Finset.Icc 1 n, (x j - x (j - 1)) * y j =
      (x n - x (n - 1)) * y n + ∑ j ∈ Finset.Icc 1 (n - 1), (x j - x (j - 1)) * y j := by
    rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp; omega)]
  have hshift : ∑ j ∈ Finset.Icc 1 n, (x j - x (j - 1)) * y (j - 1) =
      ∑ k ∈ Finset.Icc 0 (n - 1), (x (k + 1) - x k) * y k := by
    refine Finset.sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega) (fun k _ ↦ by omega) fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
  have h2 : ∑ k ∈ Finset.Icc 0 (n - 1), (x (k + 1) - x k) * y k =
      (x 1 - x 0) * y 0 + ∑ j ∈ Finset.Icc 1 (n - 1), (x (j + 1) - x j) * y j := by
    rw [show Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
  have hsub : (∑ j ∈ Finset.Icc 1 (n - 1), (x j - x (j - 1)) * y j) -
      ∑ j ∈ Finset.Icc 1 (n - 1), (x (j + 1) - x j) * y j =
      ∑ j ∈ Finset.Icc 1 (n - 1), ((x j - x (j - 1)) - (x (j + 1) - x j)) * y j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, h1, hshift, h2]; linarith

private lemma sum_vertex_halfEdge_eq_sum_edges (G : MetricGraph V BEdge Empty)
    (f : ∀ v : V, G.IncidHalfEdge v → ℝ) :
    ∑ v : V, ∑ η : G.IncidHalfEdge v, f v η =
      ∑ e : BEdge, (f (G.src e) (.outEdge e rfl) + f (G.tgt e) (.inEdge e rfl)) := by
  have hv : ∀ v : V, ∑ η : G.IncidHalfEdge v, f v η =
      (∑ e : BEdge, if h : G.src e = v then f v (.outEdge e h) else 0) +
        ∑ e : BEdge, if h : G.tgt e = v then f v (.inEdge e h) else 0 := by
    intro v
    rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm]
    simp only [Fintype.sum_sum_type,
      MetricGraph.incidHalfEdgeEquivSum_symm_inl,
      MetricGraph.incidHalfEdgeEquivSum_symm_inr_inl]
    have hout :
        ∑ a : { e : BEdge // G.src e = v }, f v (.outEdge a.1 a.2) =
          ∑ e : BEdge, if h : G.src e = v then f v (.outEdge e h) else 0 := by
      have hfilt :
          (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
            if h : G.src e = v then f v (.outEdge e h) else 0) =
          ∑ e : BEdge, if h : G.src e = v then f v (.outEdge e h) else 0 :=
        Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he; simp [he]
      rw [← hfilt]; symm
      refine Finset.sum_bij
        (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : { e : BEdge // G.src e = v }))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩) fun e he ↦ ?_
      have h : G.src e = v := (Finset.mem_filter.mp he).2; simp [h]
    have hin :
        ∑ a : { e : BEdge // G.tgt e = v }, f v (.inEdge a.1 a.2) =
          ∑ e : BEdge, if h : G.tgt e = v then f v (.inEdge e h) else 0 := by
      have hfilt :
          (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
            if h : G.tgt e = v then f v (.inEdge e h) else 0) =
          ∑ e : BEdge, if h : G.tgt e = v then f v (.inEdge e h) else 0 :=
        Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he; simp [he]
      rw [← hfilt]; symm
      refine Finset.sum_bij
        (fun e he ↦ (⟨e, (Finset.mem_filter.mp he).2⟩ : { e : BEdge // G.tgt e = v }))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩) fun e he ↦ ?_
      have h : G.tgt e = v := (Finset.mem_filter.mp he).2; simp [h]
    have hray :
        ∑ r : { r : Empty // G.rayOrigin r = v },
          f v ((G.incidHalfEdgeEquivSum v).symm (.inr (.inr r))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ nomatch r.1
    rw [hout, hin, hray, add_zero]
  simp_rw [hv, Finset.sum_add_distrib]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  have hditeT : ∀ {P : Prop} [Decidable P] (h : P) {a : P → ℝ} {b : ¬ P → ℝ},
      (if hp : P then a hp else b hp) = a h := by
    intro P _ h a b; split_ifs; rfl
  have hditeF : ∀ {P : Prop} [Decidable P] (h : ¬ P) {a : P → ℝ} {b : ¬ P → ℝ},
      (if hp : P then a hp else b hp) = b h := by
    intro P _ h a b; split_ifs; rfl
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (G.src e)]
    · exact hditeT rfl
    · intro v _ hvne; exact hditeF (Ne.symm hvne)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single (G.tgt e)]
    · exact hditeT rfl
    · intro v _ hvne; exact hditeF (Ne.symm hvne)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Exact discrete summation-by-parts formula for the first variation $\delta S[u, h]$ over
`1 ≤ t ≤ T - 1` for a vertex-continuous field `u` and an admissible variation `h`. -/
theorem discreteFirstVariation_eq {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (hN : ∀ e : BEdge, 1 ≤ N e) (m : V → ℝ) {T : ℕ} (hT : 1 ≤ T) (Γ : Set V)
    {u h : DiscreteGraphWaveField G N} (hu : IsDiscreteVertexContinuous u)
    (hh : IsAdmissibleVariation Γ T h) :
    discreteFirstVariation G N m T u h =
      ∑ t ∈ Finset.Icc 1 (T - 1),
        ((∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
          -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
            u.uEdge e (j + 1) (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) * h.uEdge e j (t : ℤ)) +
         ∑ v : V,
           (-(1 + m v) * u.uVert v ((t : ℤ) + 1) - (1 + m v) * u.uVert v ((t : ℤ) - 1) +
             (2 + 2 * m v - (G.vertexDegree v : ℝ)) * u.uVert v (t : ℤ) +
             ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) (t : ℤ)) *
           h.uVert v (t : ℤ)) := by
  rcases hh with ⟨hhCont, hhEdge0, hhVert0, hhEdgeT, hhVertT, _⟩
  rw [discreteFirstVariation_def]
  have hkinEdge :
      ∑ t ∈ Finset.Icc 1 T, ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        (u.uEdge e j (t : ℤ) - u.uEdge e j ((t : ℤ) - 1)) *
          (h.uEdge e j (t : ℤ) - h.uEdge e j ((t : ℤ) - 1)) =
      ∑ t ∈ Finset.Icc 1 (T - 1), ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
          2 * u.uEdge e j (t : ℤ)) * h.uEdge e j (t : ℤ) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    simp_rw [fun e j ↦ sum_Icc_time_sbp hT (u.uEdge e j) (h.uEdge e j) (hhEdge0 e j) (hhEdgeT e j)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hkinVert :
      ∑ t ∈ Finset.Icc 1 T, ∑ v : V,
        (1 + m v) * (u.uVert v (t : ℤ) - u.uVert v ((t : ℤ) - 1)) *
          (h.uVert v (t : ℤ) - h.uVert v ((t : ℤ) - 1)) =
      ∑ t ∈ Finset.Icc 1 (T - 1), ∑ v : V,
        (1 + m v) * -(u.uVert v ((t : ℤ) + 1) + u.uVert v ((t : ℤ) - 1) -
          2 * u.uVert v (t : ℤ)) * h.uVert v (t : ℤ) := by
    rw [Finset.sum_comm]
    have hvert1 : ∀ v : V,
        ∑ t ∈ Finset.Icc 1 T, (1 + m v) * (u.uVert v (t : ℤ) - u.uVert v ((t : ℤ) - 1)) *
          (h.uVert v (t : ℤ) - h.uVert v ((t : ℤ) - 1)) =
        (1 + m v) * ∑ t ∈ Finset.Icc 1 T,
          (u.uVert v (t : ℤ) - u.uVert v ((t : ℤ) - 1)) *
            (h.uVert v (t : ℤ) - h.uVert v ((t : ℤ) - 1)) := fun v ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hvert1, fun v ↦ sum_Icc_time_sbp hT (u.uVert v) (h.uVert v) (hhVert0 v) (hhVertT v),
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpotTime :
      ∑ t ∈ Finset.Icc 0 T, ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
        (u.uEdge e j (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) *
          (h.uEdge e j (t : ℤ) - h.uEdge e (j - 1) (t : ℤ)) =
      ∑ t ∈ Finset.Icc 1 (T - 1), ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
        (u.uEdge e j (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) *
          (h.uEdge e j (t : ℤ) - h.uEdge e (j - 1) (t : ℤ)) := by
    rw [show Finset.Icc 0 T = insert 0 (Finset.Icc 1 T) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp),
      show Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp; omega)]
    have hzero0 : ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
        (u.uEdge e j (0 : ℕ) - u.uEdge e (j - 1) (0 : ℕ)) *
          (h.uEdge e j (0 : ℕ) - h.uEdge e (j - 1) (0 : ℕ)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hhEdge0]
    have hzeroT : ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
        (u.uEdge e j (T : ℤ) - u.uEdge e (j - 1) (T : ℤ)) *
          (h.uEdge e j (T : ℤ) - h.uEdge e (j - 1) (T : ℤ)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hhEdgeT]
    rw [hzero0, hzeroT, zero_add, zero_add]
  have hpotSpace : ∀ t : ℤ,
      ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e),
        (u.uEdge e j t - u.uEdge e (j - 1) t) * (h.uEdge e j t - h.uEdge e (j - 1) t) =
      (∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        ((u.uEdge e j t - u.uEdge e (j - 1) t) - (u.uEdge e (j + 1) t - u.uEdge e j t)) *
          h.uEdge e j t) +
      ∑ v : V, ∑ η : G.IncidHalfEdge v,
        (u.uEdge (halfEdge η) (endpointIdx N η) t - u.uEdge (halfEdge η) (neighborIdx N η) t) *
          h.uVert v t := by
    intro t
    simp_rw [fun e ↦ sum_Icc_space_sbp (hN e) (fun j ↦ u.uEdge e j t) (fun j ↦ h.uEdge e j t)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, sum_vertex_halfEdge_eq_sum_edges]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h0 := hhCont (G.src e) (.outEdge e rfl) t
    have hN' := hhCont (G.tgt e) (.inEdge e rfl) t
    simp only [halfEdge_outEdge, endpointIdx_outEdge, neighborIdx_outEdge,
      halfEdge_inEdge, endpointIdx_inEdge, neighborIdx_inEdge] at h0 hN' ⊢
    rw [h0, hN']
  rw [hkinEdge, hkinVert, hpotTime]
  simp_rw [hpotSpace]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hedgeComb :
      (∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
          2 * u.uEdge e j (t : ℤ)) * h.uEdge e j (t : ℤ)) -
      (∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        ((u.uEdge e j (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) -
          (u.uEdge e (j + 1) (t : ℤ) - u.uEdge e j (t : ℤ))) * h.uEdge e j (t : ℤ)) =
      ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
          u.uEdge e (j + 1) (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) * h.uEdge e j (t : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvertComb :
      (∑ v : V, (1 + m v) * -(u.uVert v ((t : ℤ) + 1) + u.uVert v ((t : ℤ) - 1) -
          2 * u.uVert v (t : ℤ)) * h.uVert v (t : ℤ)) -
      (∑ v : V, ∑ η : G.IncidHalfEdge v,
        (u.uEdge (halfEdge η) (endpointIdx N η) (t : ℤ) -
          u.uEdge (halfEdge η) (neighborIdx N η) (t : ℤ)) * h.uVert v (t : ℤ)) =
      ∑ v : V,
        (-(1 + m v) * u.uVert v ((t : ℤ) + 1) - (1 + m v) * u.uVert v ((t : ℤ) - 1) +
          (2 + 2 * m v - (G.vertexDegree v : ℝ)) * u.uVert v (t : ℤ) +
          ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) (t : ℤ)) *
        h.uVert v (t : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hend : ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (endpointIdx N η) (t : ℤ) =
        (G.vertexDegree v : ℝ) * u.uVert v (t : ℤ) := by
      simp_rw [hu v _ (t : ℤ)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        MetricGraph.vertexDegree_def, Nat.card_eq_fintype_card]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hend]
    ring
  linarith

private noncomputable def edgeSpike (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (e₀ : BEdge) (j₀ : ℕ) (t₀ : ℤ) : DiscreteGraphWaveField G N := by
  classical
  exact ⟨fun e j t ↦ if e = e₀ ∧ j = j₀ ∧ t = t₀ then 1 else 0, fun _ _ ↦ 0⟩

private noncomputable def vertSpike (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (v₀ : V) (t₀ : ℤ) : DiscreteGraphWaveField G N := by
  classical
  exact
    ⟨fun e j t ↦
      if t = t₀ then
        if j = 0 ∧ G.src e = v₀ then 1 else if j = N e ∧ G.tgt e = v₀ then 1 else 0
      else 0,
     fun v t ↦ if v = v₀ ∧ t = t₀ then 1 else 0⟩

/-- Hamilton's principle of least action on the discrete graph: vanishing of
`discreteFirstVariation` for all admissible variations `h` holds if and only if `u` satisfies the
discrete wave equation at interior edge points and the generalized Kirchhoff nodal condition at
internal vertices `v ∉ Γ`. -/
theorem stationaryDiscreteAction_iff {G : MetricGraph V BEdge Empty} {N : BEdge → ℕ}
    (hN : ∀ e : BEdge, 1 ≤ N e) (m : V → ℝ) {T : ℕ} (hT : 1 ≤ T) (Γ : Set V)
    {u : DiscreteGraphWaveField G N} (hu : IsDiscreteVertexContinuous u) :
    (∀ h : DiscreteGraphWaveField G N,
        IsAdmissibleVariation Γ T h → discreteFirstVariation G N m T u h = 0) ↔
      (∀ (e : BEdge) (j : ℕ), 1 ≤ j → j ≤ N e - 1 → ∀ t ∈ Finset.Icc 1 (T - 1),
        -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
          u.uEdge e (j + 1) (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) = 0) ∧
      (∀ v ∉ Γ, ∀ t ∈ Finset.Icc 1 (T - 1),
        -(1 + m v) * u.uVert v ((t : ℤ) + 1) - (1 + m v) * u.uVert v ((t : ℤ) - 1) +
          (2 + 2 * m v - (G.vertexDegree v : ℝ)) * u.uVert v (t : ℤ) +
          ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) (t : ℤ) = 0) := by
  classical
  refine ⟨fun hstat ↦ ⟨?_, ?_⟩, fun ⟨hwave, hkirch⟩ h hh ↦ ?_⟩
  · intro e₀ j₀ hj₀1 hj₀N t₀ ht₀
    simp only [Finset.mem_Icc] at ht₀
    have hadm : IsAdmissibleVariation Γ T (edgeSpike G N e₀ j₀ (t₀ : ℤ)) := by
      refine ⟨?_, ?_, fun _ ↦ rfl, ?_, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      · intro v η t
        cases η with
        | outEdge e _ =>
          have hne : (0 : ℕ) ≠ j₀ := by omega
          simp [edgeSpike, halfEdge_outEdge, endpointIdx_outEdge, hne]
        | inEdge e _ =>
          by_cases he : e = e₀
          · subst he
            have hNe := hN e
            have hne : N e ≠ j₀ := by omega
            simp [edgeSpike, halfEdge_inEdge, endpointIdx_inEdge, hne]
          · simp [edgeSpike, halfEdge_inEdge, endpointIdx_inEdge, he]
        | ray r _ => nomatch r
      · intro e j
        have htne : (0 : ℤ) ≠ (t₀ : ℤ) := by omega
        simp [edgeSpike, htne]
      · intro e j
        have htne : (T : ℤ) ≠ (t₀ : ℤ) := by omega
        simp [edgeSpike, htne]
    have h0 := hstat _ hadm
    rw [discreteFirstVariation_eq hN m hT Γ hu hadm] at h0
    have hvert0 : ∀ t ∈ Finset.Icc 1 (T - 1),
        ∑ v : V, (-(1 + m v) * u.uVert v ((t : ℤ) + 1) - (1 + m v) * u.uVert v ((t : ℤ) - 1) +
          (2 + 2 * m v - (G.vertexDegree v : ℝ)) * u.uVert v (t : ℤ) +
          ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) (t : ℤ)) *
          (edgeSpike G N e₀ j₀ (t₀ : ℤ)).uVert v (t : ℤ) = 0 :=
      fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [edgeSpike]
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [hvert0 t ht, add_zero]] at h0
    rw [Finset.sum_eq_single t₀] at h0
    · rw [Finset.sum_eq_single e₀] at h0
      · rw [Finset.sum_eq_single j₀] at h0
        · simpa [edgeSpike] using h0
        · intro j _ hjne
          simp only [edgeSpike, hjne, and_false, false_and, ↓reduceIte, mul_zero]
        · intro hjmem; exact absurd (Finset.mem_Icc.mpr ⟨hj₀1, hj₀N⟩) hjmem
      · intro e _ hene
        simp only [edgeSpike, hene, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · intro hemem; exact absurd (Finset.mem_univ e₀) hemem
    · intro t _ htne
      have htne' : (t : ℤ) ≠ (t₀ : ℤ) := by omega
      simp only [edgeSpike, htne', and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · intro htmem; exact absurd (Finset.mem_Icc.mpr ht₀) htmem
  · intro v₀ hv₀ t₀ ht₀
    simp only [Finset.mem_Icc] at ht₀
    have hadm : IsAdmissibleVariation Γ T (vertSpike G N v₀ (t₀ : ℤ)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v η t
        cases η with
        | outEdge e he =>
          have hNe := hN e
          simp only [vertSpike, halfEdge_outEdge, endpointIdx_outEdge, he]
          by_cases ht : t = (t₀ : ℤ)
          · subst ht
            have h0N : (0 : ℕ) ≠ N e := by omega
            by_cases hv : v = v₀ <;> simp [h0N, hv]
          · simp [ht]
        | inEdge e he =>
          have hNe := hN e
          simp only [vertSpike, halfEdge_inEdge, endpointIdx_inEdge, he]
          by_cases ht : t = (t₀ : ℤ)
          · subst ht
            have hN0 : N e ≠ 0 := by omega
            by_cases hv : v = v₀ <;> simp [hN0, hv]
          · simp [ht]
        | ray r _ => nomatch r
      · intro e j
        have htne : (0 : ℤ) ≠ (t₀ : ℤ) := by omega
        simp [vertSpike, htne]
      · intro v
        have htne : (0 : ℤ) ≠ (t₀ : ℤ) := by omega
        simp [vertSpike, htne]
      · intro e j
        have htne : (T : ℤ) ≠ (t₀ : ℤ) := by omega
        simp [vertSpike, htne]
      · intro v
        have htne : (T : ℤ) ≠ (t₀ : ℤ) := by omega
        simp [vertSpike, htne]
      · intro v hv t
        have hvne : v ≠ v₀ := fun hveq ↦ hv₀ (hveq ▸ hv)
        simp [vertSpike, hvne]
    have h0 := hstat _ hadm
    rw [discreteFirstVariation_eq hN m hT Γ hu hadm] at h0
    have hedge0 : ∀ t ∈ Finset.Icc 1 (T - 1),
        ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
          -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
            u.uEdge e (j + 1) (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) *
          (vertSpike G N v₀ (t₀ : ℤ)).uEdge e j (t : ℤ) = 0 := by
      intro t _
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by omega
      have hjN : j ≠ N e := by omega
      simp [vertSpike, hj0, hjN]
    rw [Finset.sum_congr rfl fun t ht ↦ by rw [hedge0 t ht, zero_add]] at h0
    rw [Finset.sum_eq_single t₀] at h0
    · rw [Finset.sum_eq_single v₀] at h0
      · simpa [vertSpike] using h0
      · intro v _ hvne
        simp only [vertSpike, hvne, false_and, ↓reduceIte, mul_zero]
      · intro hvmem; exact absurd (Finset.mem_univ v₀) hvmem
    · intro t _ htne
      have htne' : (t : ℤ) ≠ (t₀ : ℤ) := by omega
      simp only [vertSpike, htne', and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · intro htmem; exact absurd (Finset.mem_Icc.mpr ht₀) htmem
  · rw [discreteFirstVariation_eq hN m hT Γ hu hh]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have he0 : ∑ e : BEdge, ∑ j ∈ Finset.Icc 1 (N e - 1),
        -(u.uEdge e j ((t : ℤ) + 1) + u.uEdge e j ((t : ℤ) - 1) -
          u.uEdge e (j + 1) (t : ℤ) - u.uEdge e (j - 1) (t : ℤ)) * h.uEdge e j (t : ℤ) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; rw [hwave e j hj.1 hj.2 t ht, zero_mul]
    have hv0 : ∑ v : V,
        (-(1 + m v) * u.uVert v ((t : ℤ) + 1) - (1 + m v) * u.uVert v ((t : ℤ) - 1) +
          (2 + 2 * m v - (G.vertexDegree v : ℝ)) * u.uVert v (t : ℤ) +
          ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) (t : ℤ)) *
        h.uVert v (t : ℤ) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        by_cases hv : v ∈ Γ
        · rw [hh.2.2.2.2.2 v hv (t : ℤ), mul_zero]
        · rw [hkirch v hv t ht, zero_mul]
    rw [he0, hv0, add_zero]

end DiscreteVariationalCalculus

section NodalMassSpecializations
variable {V BEdge : Type*} [DecidableEq V] [Fintype BEdge]
/-- Specialization of the nodal condition for zero additional vertex mass (`m v = 0`, unit
default vertex weight `1`). -/
theorem kirchhoff_m_zero_iff (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (u : DiscreteGraphWaveField G N) (v : V) (t : ℤ) :
    -(1 + (0 : ℝ)) * u.uVert v (t + 1) - (1 + (0 : ℝ)) * u.uVert v (t - 1) +
      (2 + 2 * (0 : ℝ) - (G.vertexDegree v : ℝ)) * u.uVert v t +
      ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0 ↔
    -u.uVert v (t + 1) - u.uVert v (t - 1) +
      (2 - (G.vertexDegree v : ℝ)) * u.uVert v t +
      ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0 := by
  constructor <;> intro h <;> linarith
/-- Specialization of the nodal condition for `m v = -1` (canceling the unit vertex weight),
yielding the discrete Kirchhoff balance $\sum_{\eta} (u^\eta_{\mathrm{nbr}, t} - u(v, t)) = 0$. -/
theorem kirchhoff_m_neg_one_iff (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (u : DiscreteGraphWaveField G N) (v : V) (t : ℤ) :
    -(1 + (-1 : ℝ)) * u.uVert v (t + 1) - (1 + (-1 : ℝ)) * u.uVert v (t - 1) +
      (2 + 2 * (-1 : ℝ) - (G.vertexDegree v : ℝ)) * u.uVert v t +
      ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0 ↔
    ∑ η : G.IncidHalfEdge v, (u.uEdge (halfEdge η) (neighborIdx N η) t - u.uVert v t) = 0 := by
  have hsum : ∑ η : G.IncidHalfEdge v, (u.uEdge (halfEdge η) (neighborIdx N η) t - u.uVert v t) =
      (∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t) -
        (G.vertexDegree v : ℝ) * u.uVert v t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      MetricGraph.vertexDegree_def, Nat.card_eq_fintype_card]
  rw [hsum]; constructor <;> intro h <;> linarith
/-- Specialization of the nodal condition for the reflection/transmission-matching mass
$m_v = (\mathrm{deg}(v) - 2)/2$. -/
theorem kirchhoff_m_matching_iff (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (u : DiscreteGraphWaveField G N) (v : V) (t : ℤ) :
    -(1 + ((G.vertexDegree v : ℝ) - 2) / 2) * u.uVert v (t + 1) -
      (1 + ((G.vertexDegree v : ℝ) - 2) / 2) * u.uVert v (t - 1) +
      (2 + 2 * (((G.vertexDegree v : ℝ) - 2) / 2) - (G.vertexDegree v : ℝ)) * u.uVert v t +
      ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0 ↔
    -((G.vertexDegree v : ℝ) / 2) * u.uVert v (t + 1) -
      ((G.vertexDegree v : ℝ) / 2) * u.uVert v (t - 1) +
      ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0 := by
  have heq :
      -(1 + ((G.vertexDegree v : ℝ) - 2) / 2) * u.uVert v (t + 1) -
        (1 + ((G.vertexDegree v : ℝ) - 2) / 2) * u.uVert v (t - 1) +
        (2 + 2 * (((G.vertexDegree v : ℝ) - 2) / 2) - (G.vertexDegree v : ℝ)) * u.uVert v t +
        ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t =
      -((G.vertexDegree v : ℝ) / 2) * u.uVert v (t + 1) -
        ((G.vertexDegree v : ℝ) / 2) * u.uVert v (t - 1) +
        ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t := by ring
  rw [heq]
/-- At an internal vertex `v` of degree `2` with distinct incident half-edges `h₁ ≠ h₂`, the
matching mass is `0` and the matching Kirchhoff condition reduces to the 1D wave stencil across
the two incident edges. -/
theorem kirchhoff_m_matching_deg_two_iff (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (u : DiscreteGraphWaveField G N) (v : V) (t : ℤ) (hdeg : G.vertexDegree v = 2)
    (h₁ h₂ : G.IncidHalfEdge v) (hne : h₁ ≠ h₂) :
    ((G.vertexDegree v : ℝ) - 2) / 2 = 0 ∧
      (-((G.vertexDegree v : ℝ) / 2) * u.uVert v (t + 1) -
          ((G.vertexDegree v : ℝ) / 2) * u.uVert v (t - 1) +
          ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0 ↔
        -u.uVert v (t + 1) - u.uVert v (t - 1) +
          u.uEdge (halfEdge h₁) (neighborIdx N h₁) t +
          u.uEdge (halfEdge h₂) (neighborIdx N h₂) t = 0) := by
  classical
  have hdegR : (G.vertexDegree v : ℝ) = 2 := by exact_mod_cast hdeg
  refine ⟨by rw [hdegR]; norm_num, ?_⟩
  have huniv : (Finset.univ : Finset (G.IncidHalfEdge v)) = {h₁, h₂} := by
    refine (Finset.eq_univ_of_card {h₁, h₂} ?_).symm
    rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, ← MetricGraph.vertexDegree_def, hdeg]
  have hsum : ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t =
      u.uEdge (halfEdge h₁) (neighborIdx N h₁) t +
        u.uEdge (halfEdge h₂) (neighborIdx N h₂) t := by rw [huniv, Finset.sum_pair hne]
  rw [hdegR, hsum]; constructor <;> intro h <;> linarith
end NodalMassSpecializations

section DirectDiscreteProblemAndWitness
variable {V BEdge : Type*} [Fintype V] [DecidableEq V] [Fintype BEdge]
/-- Direct discrete wave problem on a subdivided metric graph `G` with boundary vertices `Γ`,
boundary forcing `f`, and matching Kirchhoff nodal conditions at internal vertices `v ∉ Γ`. -/
def IsDiscreteGraphWaveSolution (G : MetricGraph V BEdge Empty) (N : BEdge → ℕ)
    (Γ : Set V) (f : V → ℤ → ℝ) (u : DiscreteGraphWaveField G N) : Prop :=
  (∀ (e : BEdge) (j : ℕ), 1 ≤ j → j ≤ N e - 1 → ∀ t : ℤ, 0 ≤ t →
    u.uEdge e j (t + 1) + u.uEdge e j (t - 1) -
      u.uEdge e (j + 1) t - u.uEdge e (j - 1) t = 0) ∧
  IsDiscreteVertexContinuous u ∧
  (∀ v ∈ Γ, ∀ t : ℤ, 1 ≤ t → u.uVert v t = f v t) ∧
  ((∀ (e : BEdge) (j : ℕ), 1 ≤ j → j ≤ N e - 1 → u.uEdge e j 0 = 0 ∧ u.uEdge e j (-1) = 0) ∧
    (∀ v ∉ Γ, u.uVert v 0 = 0 ∧ u.uVert v (-1) = 0)) ∧
  (∀ v ∉ Γ, ∀ t : ℤ, 0 ≤ t →
    -((G.vertexDegree v : ℝ) / 2) * u.uVert v (t + 1) -
      ((G.vertexDegree v : ℝ) / 2) * u.uVert v (t - 1) +
      ∑ η : G.IncidHalfEdge v, u.uEdge (halfEdge η) (neighborIdx N η) t = 0)
/-- The `3`-star metric graph `S_3` with boundary vertices `0, 1, 2`, center vertex `3`, and three
unit-length edges directed from each boundary vertex to the center. -/
def star3Graph : MetricGraph (Fin 4) (Fin 3) Empty :=
  MetricGraph.ofEdgeLen (fun e : Fin 3 ↦ e.castSucc) (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    Empty.elim
/-- Center vertex `3` of `star3Graph` has degree `3`. -/
theorem star3Graph_vertexDegree_center : star3Graph.vertexDegree 3 = 3 := by
  rw [MetricGraph.vertexDegree_eq_card_filter_add]
  have h1 : Finset.card {e : Fin 3 | star3Graph.src e = 3} = 0 := by decide
  have h2 : Finset.card {e : Fin 3 | star3Graph.tgt e = 3} = 3 := by decide
  have h3 : Finset.card {r : Empty | star3Graph.rayOrigin r = 3} = 0 := by decide
  rw [h1, h2, h3]
/-- Time-stepping recurrence on `star3Graph` with `3` subdivisions per edge from a unit boundary
impulse at vertex `0` at step `n = 1` (`t = 0`). -/
noncomputable def star3Step : ℕ → (Fin 3 → ℕ → ℝ) × (Fin 4 → ℝ)
  | 0 => (fun _ _ ↦ 0, fun _ ↦ 0)
  | 1 => (fun e j ↦ if e = 0 ∧ j = 0 then 1 else 0, fun v ↦ if v = 0 then 1 else 0)
  | n + 2 =>
    let prev := star3Step (n + 1)
    let prev2 := star3Step n
    let centerVal : ℝ := (2 / 3 : ℝ) * (prev.1 0 2 + prev.1 1 2 + prev.1 2 2) - prev2.2 3
    (fun e j ↦
      if j = 0 then 0 else if j = 3 then centerVal
      else prev.1 e (j + 1) + prev.1 e (j - 1) - prev2.1 e j,
     fun v ↦ if v = 3 then centerVal else 0)
/-- Non-trivial discrete wave field on `star3Graph` with `3` subdivisions per edge generated by a
unit boundary impulse at vertex `0` at time `t = 0`. -/
noncomputable def star3ImpulseWave : DiscreteGraphWaveField star3Graph (fun _ ↦ 3) where
  uEdge e j t := if -1 ≤ t then (star3Step (t + 1).toNat).1 e j else 0
  uVert v t := if -1 ≤ t then (star3Step (t + 1).toNat).2 v else 0

private lemma star3Step_endpoints (n : ℕ) (e : Fin 3) :
    (star3Step n).1 e 0 = (star3Step n).2 e.castSucc ∧ (star3Step n).1 e 3 = (star3Step n).2 3 := by
  cases n with
  | zero => simp [star3Step]
  | succ n =>
    cases n with
    | zero => fin_cases e <;> simp [star3Step]
    | succ n => fin_cases e <;> simp [star3Step]

/-- `star3ImpulseWave` is a genuine, non-trivial solution of `IsDiscreteGraphWaveSolution` on
`star3Graph` with `3` subdivisions per edge (taking the value `2 / 3` at the center vertex `3` at
time `t = 3`). -/
theorem star3ImpulseWave_isSolution :
    IsDiscreteGraphWaveSolution star3Graph (fun _ ↦ 3) {v : Fin 4 | v ≠ 3}
      (fun _ _ ↦ 0) star3ImpulseWave ∧
    star3ImpulseWave.uVert 3 3 = 2 / 3 := by
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro e j hj1 hj2 t ht
    dsimp only at hj2
    have hj0 : j ≠ 0 := by omega
    have hj3 : j ≠ 3 := by omega
    simp only [star3ImpulseWave, show (-1 : ℤ) ≤ t + 1 by omega, show (-1 : ℤ) ≤ t by omega,
      show (-1 : ℤ) ≤ t - 1 by omega, ↓reduceIte,
      show (t + 1 + 1).toNat = (t - 1 + 1).toNat + 2 by omega,
      show (t + 1).toNat = (t - 1 + 1).toNat + 1 by omega, star3Step, hj0, hj3]
    ring
  · rw [isDiscreteVertexContinuous_iff_endpoints]
    intro e t
    simp only [star3ImpulseWave]
    split_ifs with ht
    · exact star3Step_endpoints (t + 1).toNat e
    · exact ⟨rfl, rfl⟩
  · intro v hv t ht
    have hv3 : v ≠ 3 := hv
    have hge : (-1 : ℤ) ≤ t := by omega
    cases t with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast] at hge ht ⊢
      have hn : 1 ≤ n := by omega
      have hidx : ((n : ℤ) + 1).toNat = (n - 1) + 2 := by omega
      simp only [star3ImpulseWave, hge, hidx, star3Step, hv3, ↓reduceIte]
    | negSucc n => omega
  · intro e j hj1 hj2
    have hj0 : j ≠ 0 := by omega
    simp only [star3ImpulseWave, show (-1 : ℤ) ≤ 0 by norm_num, le_rfl,
      show ((0 : ℤ) + 1).toNat = 1 from rfl, show ((-1 : ℤ) + 1).toNat = 0 from rfl,
      star3Step, hj0, and_false, ↓reduceIte, and_self]
  · intro v hv
    have hv3 : v = 3 := by by_contra hne; exact hv hne
    subst hv3
    simp only [star3ImpulseWave, show (-1 : ℤ) ≤ 0 by norm_num, le_rfl,
      show ((0 : ℤ) + 1).toNat = 1 from rfl, show ((-1 : ℤ) + 1).toNat = 0 from rfl,
      star3Step, ↓reduceIte, and_true]
    split_ifs with h3
    · exact absurd h3 (by decide)
    · rfl
  · intro v hv t ht
    have hv3 : v = 3 := by by_contra hne; exact hv hne
    subst hv3
    have hdeg : (star3Graph.vertexDegree 3 : ℝ) = 3 := by
      exact_mod_cast star3Graph_vertexDegree_center
    have hsum : ∑ η : star3Graph.IncidHalfEdge 3,
        star3ImpulseWave.uEdge (halfEdge η) (neighborIdx (fun _ ↦ 3) η) t =
        star3ImpulseWave.uEdge 0 2 t + star3ImpulseWave.uEdge 1 2 t +
          star3ImpulseWave.uEdge 2 2 t := by
      rw [← Equiv.sum_comp (star3Graph.incidHalfEdgeEquivSum 3).symm]
      simp only [Fintype.sum_sum_type]
      have hout : IsEmpty { e : Fin 3 // star3Graph.src e = 3 } :=
        ⟨fun e ↦ by fin_cases e⟩
      have hray : IsEmpty { r : Empty // star3Graph.rayOrigin r = 3 } :=
        ⟨fun r ↦ nomatch r.1⟩
      rw [Finset.sum_eq_zero (fun e _ ↦ hout.elim e),
        Finset.sum_eq_zero (fun r _ ↦ hray.elim r), zero_add, add_zero]
      have hin : ∑ e : { e : Fin 3 // star3Graph.tgt e = 3 }, star3ImpulseWave.uEdge e.1 2 t =
          ∑ e : Fin 3, star3ImpulseWave.uEdge e 2 t :=
        Finset.sum_nbij' (fun e ↦ e.1) (fun e ↦ ⟨e, rfl⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      simp only [MetricGraph.incidHalfEdgeEquivSum_symm_inr_inl, halfEdge_inEdge,
        neighborIdx_inEdge]
      rw [hin, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        ← add_assoc]
    rw [hdeg, hsum]
    simp only [star3ImpulseWave, show (-1 : ℤ) ≤ t + 1 by omega, show (-1 : ℤ) ≤ t by omega,
      show (-1 : ℤ) ≤ t - 1 by omega, show (t + 1 + 1).toNat = (t - 1 + 1).toNat + 2 by omega,
      show (t + 1).toNat = (t - 1 + 1).toNat + 1 by omega, star3Step, ↓reduceIte]
    ring
  · simp only [star3ImpulseWave, show (-1 : ℤ) ≤ 3 by norm_num, ↓reduceIte,
      show ((3 : ℤ) + 1).toNat = 4 from rfl, star3Step]
    norm_num

end DirectDiscreteProblemAndWitness

end Papers.arxiv_2210_09274
