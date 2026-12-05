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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_09274.DiscreteGraphWave

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transmission and Reflection of Waves at an Internal Star Node

This module formalizes Section 4 ("Transmission and reflection of waves at the internal node") of
Avdonin, Mikhaylov, Mikhaylov, and Choque-Rivero (*Discretization of the wave equation on a metric
graph*, arXiv:2210.09274):

1. **Continuous metric star graph `S_k` and D'Alembert scattering**: `starMetricGraph`,
   `starMetricGraph_vertexDegree_center`, `starMetricGraph_vertexDegree_outer`,
   `continuousStarScatteringWave`, and `continuousStarScattering_solves`, establishing that an
   incoming pulse along edge `0` splits at the central node into a transmitted wave of amplitude
   `2 / k` on each outgoing edge `i ≠ 0` and a reflected wave of amplitude `-(k - 2) / k` on edge
   `0`.
2. **Discrete 3-star impulse propagation tables**: `table1Wave`, `table2Wave`, and `table3Wave`
   (on `star3Graph` with `N = 3` subdivisions per edge), together with `table1Wave_entries`,
   `table2Wave_entries`, `table3Wave_entries`, and their governing discrete nodal conditions
   (`table1Wave_satisfies_system`, `table2Wave_satisfies_system`, `table3Wave_isSolution`),
   contrasting dispersion under `m = -1`, exponential growth under `m = 0`, and exact single-cycle
   reflection/transmission under the matching mass `m = (deg - 2) / 2`.
3. **General discrete `k`-star single-cycle scattering**: `discreteStarPulseWave`,
   `discreteStarPulseField`, and `discreteStarPulseWave_isSolution`, proving that for every
   `2 ≤ k` and `2 ≤ N`, the matching Kirchhoff condition reproduces the exact continuous
   reflection coefficient `-(k - 2) / k` and transmission coefficient `2 / k` without dispersion.

## Main declarations

- `starMetricGraph`, `starMetricGraph_vertexDegree_center`, `starMetricGraph_vertexDegree_outer`
- `continuousStarScatteringWave`, `continuousStarScattering_solves`
- `table1Wave`, `table2Wave`, `table3Wave`
- `table1Wave_entries`, `table2Wave_entries`, `table3Wave_entries`
- `table1Wave_satisfies_system`, `table2Wave_satisfies_system`, `table3Wave_isSolution`
- `discreteStarPulseWave`, `discreteStarPulseField`, `discreteStarPulseWave_isSolution`

## Source correspondence

- `wileyNJD-AMA.tex` (Section 4, `arXiv:2210.09274`):
  - Star graph $S_k$ and continuous D'Alembert scattering: `starMetricGraph`,
    `starMetricGraph_vertexDegree_center`, `starMetricGraph_vertexDegree_outer`,
    `continuousStarScatteringWave`, `continuousStarScattering_solves`.
  - Discrete 3-star systems (–), nodal conditions, and propagation tables
    (including ): `table1Wave`, `table2Wave`, `table3Wave`, `table1Wave_entries`,
    `table2Wave_entries`, `table3Wave_entries`, `table1Wave_satisfies_system`,
    `table2Wave_satisfies_system`, `table3Wave_isSolution`.
  - General $k$-star single-cycle discrete scattering under :
    `discreteStarPulseWave`, `discreteStarPulseField`, `discreteStarPulseWave_isSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09274

attribute [local instance] instFintypeDiscreteIncidHalfEdge

section ContinuousStarScattering

/-- The metric star graph $S_k$ with outer vertices `Fin.castSucc i` ($i \in \mathrm{Fin}\,k$),
central vertex `Fin.last k`, and edges $e_i$ directed from `Fin.castSucc i` to `Fin.last k` of
positive lengths `len i`. -/
def starMetricGraph (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i) :
    MetricGraph (Fin (k + 1)) (Fin k) Empty :=
  MetricGraph.ofEdgeLen (fun i : Fin k ↦ i.castSucc) (fun _ ↦ Fin.last k) len hlen Empty.elim

/-- Definitional unfolding of `starMetricGraph`. -/
lemma starMetricGraph_def (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i) :
    starMetricGraph k len hlen =
      MetricGraph.ofEdgeLen (fun i : Fin k ↦ i.castSucc) (fun _ ↦ Fin.last k) len hlen
        Empty.elim := rfl

/-- Source vertex of edge `i` in `starMetricGraph` is the outer vertex `i.castSucc`. -/
@[simp, grind =] lemma starMetricGraph_src (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i)
    (i : Fin k) : (starMetricGraph k len hlen).src i = i.castSucc := rfl

/-- Target vertex of every edge in `starMetricGraph` is the central vertex `Fin.last k`. -/
@[simp, grind =] lemma starMetricGraph_tgt (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i)
    (i : Fin k) : (starMetricGraph k len hlen).tgt i = Fin.last k := rfl

/-- Length of edge `i` in `starMetricGraph` is `len i`. -/
@[simp, grind =] lemma starMetricGraph_edgeLen (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i)
    (i : Fin k) : (starMetricGraph k len hlen).edgeLen i = len i := rfl

/-- The central vertex `Fin.last k` of $S_k$ has degree `k`. -/
theorem starMetricGraph_vertexDegree_center (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i) :
    (starMetricGraph k len hlen).vertexDegree (Fin.last k) = k := by
  rw [MetricGraph.vertexDegree_eq_card_filter_add]
  have hsrc : ({e : Fin k | (starMetricGraph k len hlen).src e = Fin.last k} : Finset (Fin k)) =
      ∅ := by ext e; simp [Fin.castSucc_ne_last]
  have htgt : ({e : Fin k | (starMetricGraph k len hlen).tgt e = Fin.last k} : Finset (Fin k)) =
      Finset.univ := by ext e; simp
  have hray : ({r : Empty | (starMetricGraph k len hlen).rayOrigin r = Fin.last k} :
      Finset Empty) = ∅ := by ext r; nomatch r
  rw [hsrc, htgt, hray]
  simp

/-- Every outer vertex `Fin.castSucc i` of $S_k$ has degree `1`. -/
theorem starMetricGraph_vertexDegree_outer (k : ℕ) (len : Fin k → ℝ) (hlen : ∀ i, 0 < len i)
    (i : Fin k) :
    (starMetricGraph k len hlen).vertexDegree i.castSucc = 1 := by
  rw [MetricGraph.vertexDegree_eq_card_filter_add]
  have hsrc : ({e : Fin k | (starMetricGraph k len hlen).src e = i.castSucc} : Finset (Fin k)) =
      {i} := by ext e; simp [Fin.castSucc_inj]
  have htgt : ({e : Fin k | (starMetricGraph k len hlen).tgt e = i.castSucc} : Finset (Fin k)) =
      ∅ := by ext e; simp [(Fin.castSucc_ne_last i).symm]
  have hray : ({r : Empty | (starMetricGraph k len hlen).rayOrigin r = i.castSucc} :
      Finset Empty) = ∅ := by ext r; nomatch r
  rw [hsrc, htgt, hray]
  simp

/-- D'Alembert incoming, reflected, and transmitted wave field on the metric star graph $S_k$
(`2 ≤ k`) generated by an incoming boundary profile `ψ : ℝ → ℝ` at outer vertex `0`:
- on edge `0`: $u^0(x, t) = \psi(t - x) - \frac{k - 2}{k} \psi(t + x - 2 \ell_0)$,
- on edge `i` (`i.1 ≠ 0`): $u^i(x, t) = \frac{2}{k} \psi(t + x - \ell_0 - \ell_i)$. -/
noncomputable def continuousStarScatteringWave (k : ℕ) (hk : 2 ≤ k) (len : Fin k → ℝ)
    (ψ : ℝ → ℝ) (i : Fin k) (x t : ℝ) : ℝ :=
  if i.1 = 0 then
    ψ (t - x) - ((k : ℝ) - 2) / (k : ℝ) * ψ (t + x - 2 * len ⟨0, by omega⟩)
  else
    (2 / (k : ℝ)) * ψ (t + x - len ⟨0, by omega⟩ - len i)

/-- Definitional unfolding of `continuousStarScatteringWave`. -/
lemma continuousStarScatteringWave_def (k : ℕ) (hk : 2 ≤ k) (len : Fin k → ℝ) (ψ : ℝ → ℝ)
    (i : Fin k) (x t : ℝ) :
    continuousStarScatteringWave k hk len ψ i x t =
      if i.1 = 0 then
        ψ (t - x) - ((k : ℝ) - 2) / (k : ℝ) * ψ (t + x - 2 * len ⟨0, by omega⟩)
      else
        (2 / (k : ℝ)) * ψ (t + x - len ⟨0, by omega⟩ - len i) := rfl

/-- Evaluation of `continuousStarScatteringWave` on the incoming edge `i.1 = 0`. -/
@[simp, grind =] lemma continuousStarScatteringWave_of_val_zero (k : ℕ) (hk : 2 ≤ k)
    (len : Fin k → ℝ) (ψ : ℝ → ℝ) {i : Fin k} (hi : i.1 = 0) (x t : ℝ) :
    continuousStarScatteringWave k hk len ψ i x t =
      ψ (t - x) - ((k : ℝ) - 2) / (k : ℝ) * ψ (t + x - 2 * len ⟨0, by omega⟩) := by
  simp [continuousStarScatteringWave, hi]

/-- Evaluation of `continuousStarScatteringWave` on an outgoing edge `i.1 ≠ 0`. -/
@[simp, grind =] lemma continuousStarScatteringWave_of_val_ne_zero (k : ℕ) (hk : 2 ≤ k)
    (len : Fin k → ℝ) (ψ : ℝ → ℝ) {i : Fin k} (hi : i.1 ≠ 0) (x t : ℝ) :
    continuousStarScatteringWave k hk len ψ i x t =
      (2 / (k : ℝ)) * ψ (t + x - len ⟨0, by omega⟩ - len i) := by
  simp [continuousStarScatteringWave, hi]

private lemma diffAt_sub_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (t - y)) x :=
  (hf (t - x)).comp x ((differentiableAt_const t).sub differentiableAt_id)

private lemma diffAt_add_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t a x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ f (t + y - a)) x :=
  (hf (t + x - a)).comp x (((differentiableAt_const t).add differentiableAt_id).sub_const a)

private lemma diffAt_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (b t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (s - b)) t :=
  (hf (t - b)).comp t (differentiableAt_id.sub_const b)

private lemma deriv_comp_sub_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun y ↦ f (t - y)) x = -deriv f (t - x) := by
  have h1 : HasDerivAt (fun y ↦ t - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub t
  have h2 : HasDerivAt (fun y ↦ f (t - y)) (deriv f (t - x) * (-1)) x :=
    (hf (t - x)).hasDerivAt.comp x h1
  simpa using h2.deriv

private lemma deriv_comp_add_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t a x : ℝ) :
    deriv (fun y ↦ f (t + y - a)) x = deriv f (t + x - a) := by
  have h1 : HasDerivAt (fun y ↦ t + y - a) 1 x := by
    simpa using ((hasDerivAt_id x).const_add t).sub_const a
  have h2 : HasDerivAt (fun y ↦ f (t + y - a)) (deriv f (t + x - a) * 1) x :=
    (hf (t + x - a)).hasDerivAt.comp x h1
  simpa using h2.deriv

private lemma deriv_comp_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (b t : ℝ) :
    deriv (fun s ↦ f (s - b)) t = deriv f (t - b) := by
  have h1 : HasDerivAt (fun s ↦ s - b) 1 t := by
    simpa using (hasDerivAt_id t).sub_const b
  have h2 : HasDerivAt (fun s ↦ f (s - b)) (deriv f (t - b) * 1) t :=
    (hf (t - b)).hasDerivAt.comp t h1
  simpa using h2.deriv

/-- For any $C^2$ incoming profile `ψ : ℝ → ℝ` supported in `(0, 2l)` (with `l ≤ len i` for all
`i`), `continuousStarScatteringWave` solves the 1D wave equation on every edge, satisfies
continuity and Kirchhoff balance at the central vertex `Fin.last k`, and satisfies the boundary
conditions `u^0(0, t) = ψ t` and `u^i(0, t) = 0` (`i.1 ≠ 0`) for `t < len 0 + l`. -/
theorem continuousStarScattering_solves {k : ℕ} (hk : 2 ≤ k) {len : Fin k → ℝ}
    {l : ℝ} (hl : ∀ i, l ≤ len i) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : Function.support ψ ⊆ Set.Ioo 0 (2 * l)) :
    let u := continuousStarScatteringWave k hk len ψ
    (∀ (i : Fin k) (x t : ℝ),
      deriv (fun s ↦ deriv (fun τ ↦ u i x τ) s) t -
        deriv (fun y ↦ deriv (fun ξ ↦ u i ξ t) y) x = 0) ∧
    (∀ (i : Fin k) (t : ℝ),
      u i (len i) t = (2 / (k : ℝ)) * ψ (t - len ⟨0, by omega⟩)) ∧
    (∀ t : ℝ, ∑ i : Fin k, (-deriv (fun x ↦ u i x t) (len i)) = 0) ∧
    (∀ t : ℝ, t < len ⟨0, by omega⟩ + l →
      u ⟨0, by omega⟩ 0 t = ψ t ∧ ∀ i : Fin k, i.1 ≠ 0 → u i 0 t = 0) := by
  dsimp only
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hψ2 : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hψ).2.2.differentiable (by decide)
  let e₀ : Fin k := ⟨0, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x t
    by_cases hi : i.1 = 0
    · set c : ℝ := ((k : ℝ) - 2) / (k : ℝ)
      have hu_t : (fun τ ↦ continuousStarScatteringWave k hk len ψ i x τ) =
          fun τ ↦ ψ (τ - x) - c * ψ (τ - (2 * len e₀ - x)) := by
        ext τ
        rw [continuousStarScatteringWave_of_val_zero k hk len ψ hi]
        exact congrArg (fun z ↦ ψ (τ - x) - c * ψ z) (by ring)
      have hu_x : (fun ξ ↦ continuousStarScatteringWave k hk len ψ i ξ t) =
          fun ξ ↦ ψ (t - ξ) - c * ψ (t + ξ - 2 * len e₀) :=
        funext fun ξ ↦ continuousStarScatteringWave_of_val_zero k hk len ψ hi ξ t
      rw [hu_t, hu_x]
      have hd1_t : (fun s ↦ deriv (fun τ ↦ ψ (τ - x) - c * ψ (τ - (2 * len e₀ - x))) s) =
          fun s ↦ deriv ψ (s - x) - c * deriv ψ (s - (2 * len e₀ - x)) := by
        ext s
        have ha := diffAt_sub_const hψ1 x s
        have hb := diffAt_sub_const hψ1 (2 * len e₀ - x) s
        rw [deriv_fun_sub ha (hb.const_mul c), deriv_const_mul c hb,
          deriv_comp_sub_const hψ1 x s, deriv_comp_sub_const hψ1 (2 * len e₀ - x) s]
      have hd1_x : (fun y ↦ deriv (fun ξ ↦ ψ (t - ξ) - c * ψ (t + ξ - 2 * len e₀)) y) =
          fun y ↦ -deriv ψ (t - y) - c * deriv ψ (t + y - 2 * len e₀) := by
        ext y
        have ha := diffAt_sub_left hψ1 t y
        have hb := diffAt_add_sub hψ1 t (2 * len e₀) y
        rw [deriv_fun_sub ha (hb.const_mul c), deriv_const_mul c hb,
          deriv_comp_sub_left hψ1 t y, deriv_comp_add_sub hψ1 t (2 * len e₀) y]
      rw [hd1_t, hd1_x]
      have ha2_t := diffAt_sub_const hψ2 x t
      have hb2_t := diffAt_sub_const hψ2 (2 * len e₀ - x) t
      have ha2_x : DifferentiableAt ℝ (fun y ↦ -deriv ψ (t - y)) x :=
        (diffAt_sub_left hψ2 t x).fun_neg
      have hb2_x := diffAt_add_sub hψ2 t (2 * len e₀) x
      have hneg_x : deriv (fun y ↦ -deriv ψ (t - y)) x = deriv (deriv ψ) (t - x) := by
        have h1 : HasDerivAt (fun y ↦ -deriv ψ (t - y)) (-(deriv (deriv ψ) (t - x) * (-1))) x :=
          ((hψ2 (t - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub t)).neg
        simpa using h1.deriv
      rw [deriv_fun_sub ha2_t (hb2_t.const_mul c), deriv_const_mul c hb2_t,
        deriv_fun_sub ha2_x (hb2_x.const_mul c), deriv_const_mul c hb2_x,
        deriv_comp_sub_const hψ2 x t, deriv_comp_sub_const hψ2 (2 * len e₀ - x) t,
        hneg_x, deriv_comp_add_sub hψ2 t (2 * len e₀) x]
      have harg : t - (2 * len e₀ - x) = t + x - 2 * len e₀ := by ring
      rw [harg]; ring
    · set c : ℝ := 2 / (k : ℝ)
      set a : ℝ := len e₀ + len i
      have hu_t : (fun τ ↦ continuousStarScatteringWave k hk len ψ i x τ) =
          fun τ ↦ c * ψ (τ - (a - x)) := by
        ext τ
        rw [continuousStarScatteringWave_of_val_ne_zero k hk len ψ hi]
        exact congrArg (fun z ↦ c * ψ z) (by dsimp [a]; ring)
      have hu_x : (fun ξ ↦ continuousStarScatteringWave k hk len ψ i ξ t) =
          fun ξ ↦ c * ψ (t + ξ - a) := by
        ext ξ
        rw [continuousStarScatteringWave_of_val_ne_zero k hk len ψ hi]
        exact congrArg (fun z ↦ c * ψ z) (by dsimp [a]; ring)
      rw [hu_t, hu_x]
      have hd1_t : (fun s ↦ deriv (fun τ ↦ c * ψ (τ - (a - x))) s) =
          fun s ↦ c * deriv ψ (s - (a - x)) := by
        ext s
        rw [deriv_const_mul c (diffAt_sub_const hψ1 (a - x) s),
          deriv_comp_sub_const hψ1 (a - x) s]
      have hd1_x : (fun y ↦ deriv (fun ξ ↦ c * ψ (t + ξ - a)) y) =
          fun y ↦ c * deriv ψ (t + y - a) := by
        ext y
        rw [deriv_const_mul c (diffAt_add_sub hψ1 t a y), deriv_comp_add_sub hψ1 t a y]
      rw [hd1_t, hd1_x,
        deriv_const_mul c (diffAt_sub_const hψ2 (a - x) t),
        deriv_const_mul c (diffAt_add_sub hψ2 t a x),
        deriv_comp_sub_const hψ2 (a - x) t, deriv_comp_add_sub hψ2 t a x]
      have harg : t - (a - x) = t + x - a := by ring
      rw [harg]; ring
  · intro i t
    by_cases hi : i.1 = 0
    · have hieq : i = e₀ := Fin.ext hi
      rw [continuousStarScatteringWave_of_val_zero k hk len ψ hi, hieq]
      have harg : t + len e₀ - 2 * len e₀ = t - len e₀ := by ring
      rw [harg]
      have hcoeff : (1 : ℝ) - ((k : ℝ) - 2) / (k : ℝ) = 2 / (k : ℝ) := by field_simp; ring
      linear_combination hcoeff * ψ (t - len e₀)
    · rw [continuousStarScatteringWave_of_val_ne_zero k hk len ψ hi]
      have harg : t + len i - len e₀ - len i = t - len e₀ := by ring
      rw [harg]
  · intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
    have h0 : -deriv (fun x ↦ continuousStarScatteringWave k hk len ψ e₀ x t) (len e₀) =
        (1 + ((k : ℝ) - 2) / (k : ℝ)) * deriv ψ (t - len e₀) := by
      have hu : (fun x ↦ continuousStarScatteringWave k hk len ψ e₀ x t) =
          fun x ↦ ψ (t - x) - (((k : ℝ) - 2) / (k : ℝ)) * ψ (t + x - 2 * len e₀) :=
        funext fun x ↦ continuousStarScatteringWave_of_val_zero k hk len ψ rfl x t
      rw [hu]
      have ha := diffAt_sub_left hψ1 t (len e₀)
      have hb := diffAt_add_sub hψ1 t (2 * len e₀) (len e₀)
      rw [deriv_fun_sub ha (hb.const_mul _), deriv_const_mul _ hb,
        deriv_comp_sub_left hψ1 t (len e₀), deriv_comp_add_sub hψ1 t (2 * len e₀) (len e₀)]
      have harg : t + len e₀ - 2 * len e₀ = t - len e₀ := by ring
      rw [harg]; ring
    have hrest : ∀ i ∈ Finset.univ.erase e₀,
        -deriv (fun x ↦ continuousStarScatteringWave k hk len ψ i x t) (len i) =
          -(2 / (k : ℝ)) * deriv ψ (t - len e₀) := by
      intro i hi
      have hine : i.1 ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
      have hu : (fun x ↦ continuousStarScatteringWave k hk len ψ i x t) =
          fun x ↦ (2 / (k : ℝ)) * ψ (t + x - (len e₀ + len i)) := by
        ext x
        rw [continuousStarScatteringWave_of_val_ne_zero k hk len ψ hine]
        exact congrArg (fun z ↦ (2 / (k : ℝ)) * ψ z) (by ring)
      rw [hu, deriv_const_mul _ (diffAt_add_sub hψ1 t (len e₀ + len i) (len i)),
        deriv_comp_add_sub hψ1 t (len e₀ + len i) (len i)]
      have harg : t + len i - (len e₀ + len i) = t - len e₀ := by ring
      rw [harg]; ring
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hbal : (1 + ((k : ℝ) - 2) / (k : ℝ)) - ((k : ℝ) - 1) * (2 / (k : ℝ)) = 0 := by
      have h1 : 1 + ((k : ℝ) - 2) / (k : ℝ) = (2 * (k : ℝ) - 2) / (k : ℝ) := by
        rw [one_add_div hk0, div_eq_div_iff hk0 hk0]; ring
      have h2 : ((k : ℝ) - 1) * (2 / (k : ℝ)) = (2 * (k : ℝ) - 2) / (k : ℝ) := by
        rw [← mul_div_assoc]; congr 1; ring
      rw [h1, h2, sub_self]
    have hsum : (1 + ((k : ℝ) - 2) / (k : ℝ)) * deriv ψ (t - len e₀) +
        ((k : ℝ) - 1) * (-(2 / (k : ℝ)) * deriv ψ (t - len e₀)) =
        ((1 + ((k : ℝ) - 2) / (k : ℝ)) - ((k : ℝ) - 1) * (2 / (k : ℝ))) *
          deriv ψ (t - len e₀) := by ring
    rw [hsum, hbal, zero_mul]
  · intro t ht
    have hψ_nonpos : ∀ s : ℝ, s ≤ 0 → ψ s = 0 := by
      intro s hs
      by_contra hne
      have hmem := hsupp (Function.mem_support.mpr hne)
      linarith [hmem.1]
    refine ⟨?_, ?_⟩
    · rw [continuousStarScatteringWave_of_val_zero k hk len ψ rfl]
      have hle : t + 0 - 2 * len e₀ ≤ 0 := by linarith [hl e₀]
      rw [hψ_nonpos _ hle]
      simp
    · intro i hi
      rw [continuousStarScatteringWave_of_val_ne_zero k hk len ψ hi]
      have hle : t + 0 - len e₀ - len i ≤ 0 := by linarith [hl i]
      rw [hψ_nonpos _ hle, mul_zero]

end ContinuousStarScattering

section DiscreteThreeStarTables

/-- Recursive time-stepping for Table 1 on `star3Graph` (`N = 3`) under the discrete Kirchhoff
condition `(u^0_{2,t} - u^0_{3,t}) + (u^1_{2,t} - u^1_{3,t}) + (u^2_{2,t} - u^2_{3,t}) = 0`
(`m = -1`). -/
noncomputable def table1Step : ℕ → (Fin 3 → ℕ → ℝ) × (Fin 4 → ℝ)
  | 0 => (fun _ _ ↦ 0, fun _ ↦ 0)
  | 1 => (fun e j ↦ if e = 0 ∧ j = 0 then 1 else 0, fun v ↦ if v = 0 then 1 else 0)
  | n + 2 =>
    let prev := table1Step (n + 1)
    let prev2 := table1Step n
    let edgeVal (e : Fin 3) (j : ℕ) : ℝ := prev.1 e (j + 1) + prev.1 e (j - 1) - prev2.1 e j
    let centerVal : ℝ := (edgeVal 0 2 + edgeVal 1 2 + edgeVal 2 2) / 3
    (fun e j ↦ if j = 0 then 0 else if j = 3 then centerVal else edgeVal e j,
     fun v ↦ if v = 3 then centerVal else 0)

/-- Discrete 3-star impulse wave field for Table 1 (`m = -1`). -/
noncomputable def table1Wave : DiscreteGraphWaveField star3Graph (fun _ ↦ 3) where
  uEdge e j t := if -1 ≤ t then (table1Step (t + 1).toNat).1 e j else 0
  uVert v t := if -1 ≤ t then (table1Step (t + 1).toNat).2 v else 0

/-- Recursive time-stepping for Table 2 on `star3Graph` (`N = 3`) under the unit-vertex-mass
nodal condition `-u^0_{3,t+1} - u^0_{3,t-1} - u^0_{3,t} + u^0_{2,t} + u^1_{2,t} + u^2_{2,t} = 0`
(`m = 0`). -/
noncomputable def table2Step : ℕ → (Fin 3 → ℕ → ℝ) × (Fin 4 → ℝ)
  | 0 => (fun _ _ ↦ 0, fun _ ↦ 0)
  | 1 => (fun e j ↦ if e = 0 ∧ j = 0 then 1 else 0, fun v ↦ if v = 0 then 1 else 0)
  | n + 2 =>
    let prev := table2Step (n + 1)
    let prev2 := table2Step n
    let centerVal : ℝ := prev.1 0 2 + prev.1 1 2 + prev.1 2 2 - prev.2 3 - prev2.2 3
    (fun e j ↦
      if j = 0 then 0 else if j = 3 then centerVal
      else prev.1 e (j + 1) + prev.1 e (j - 1) - prev2.1 e j,
     fun v ↦ if v = 3 then centerVal else 0)

/-- Discrete 3-star impulse wave field for Table 2 (`m = 0`). -/
noncomputable def table2Wave : DiscreteGraphWaveField star3Graph (fun _ ↦ 3) where
  uEdge e j t := if -1 ≤ t then (table2Step (t + 1).toNat).1 e j else 0
  uVert v t := if -1 ≤ t then (table2Step (t + 1).toNat).2 v else 0

/-- Discrete 3-star impulse wave field for Table 3 (`m = (3 - 2) / 2 = 1 / 2`), coinciding with
`star3ImpulseWave`. -/
noncomputable def table3Wave : DiscreteGraphWaveField star3Graph (fun _ ↦ 3) := star3ImpulseWave

/-- Definitional equality between `table3Wave` and `star3ImpulseWave`. -/
lemma table3Wave_def : table3Wave = star3ImpulseWave := rfl

private noncomputable def table3Step : ℕ → (Fin 3 → ℕ → ℝ) × (Fin 4 → ℝ)
  | 0 => (fun _ _ ↦ 0, fun _ ↦ 0)
  | 1 => (fun e j ↦ if e = 0 ∧ j = 0 then 1 else 0, fun v ↦ if v = 0 then 1 else 0)
  | n + 2 =>
    let prev := table3Step (n + 1)
    let prev2 := table3Step n
    let centerVal : ℝ := (2 / 3 : ℝ) * (prev.1 0 2 + prev.1 1 2 + prev.1 2 2) - prev2.2 3
    (fun e j ↦
      if j = 0 then 0 else if j = 3 then centerVal
      else prev.1 e (j + 1) + prev.1 e (j - 1) - prev2.1 e j,
     fun v ↦ if v = 3 then centerVal else 0)

private lemma table3Step_eq_star3Step : ∀ n : ℕ, table3Step n = star3Step n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h1 := table3Step_eq_star3Step (n + 1)
    have h0 := table3Step_eq_star3Step n
    dsimp only [table3Step]
    rw [h1, h0]; rfl

private lemma table1Step_endpoints (n : ℕ) (e : Fin 3) :
    (table1Step n).1 e 0 = (table1Step n).2 e.castSucc ∧
      (table1Step n).1 e 3 = (table1Step n).2 3 := by
  cases n with
  | zero => simp [table1Step]
  | succ n =>
    cases n with
    | zero => fin_cases e <;> simp [table1Step]
    | succ n => fin_cases e <;> simp [table1Step]

private lemma table2Step_endpoints (n : ℕ) (e : Fin 3) :
    (table2Step n).1 e 0 = (table2Step n).2 e.castSucc ∧
      (table2Step n).1 e 3 = (table2Step n).2 3 := by
  cases n with
  | zero => simp [table2Step]
  | succ n =>
    cases n with
    | zero => fin_cases e <;> simp [table2Step]
    | succ n => fin_cases e <;> simp [table2Step]

private lemma table3Step_endpoints (n : ℕ) (e : Fin 3) :
    (table3Step n).1 e 0 = (table3Step n).2 e.castSucc ∧
      (table3Step n).1 e 3 = (table3Step n).2 3 := by
  cases n with
  | zero => simp [table3Step]
  | succ n =>
    cases n with
    | zero => fin_cases e <;> simp [table3Step]
    | succ n => fin_cases e <;> simp [table3Step]

/-- `table1Wave` satisfies the interior discrete wave equation, vertex continuity, unit boundary
impulse at `t = 0`, zero initial data at `t = 0, -1`, and the `m = -1` discrete Kirchhoff
balance `(u^0_{2,t} - u^0_{3,t}) + (u^1_{2,t} - u^1_{3,t}) + (u^2_{2,t} - u^2_{3,t}) = 0` for all
`t ≥ 0`. -/
theorem table1Wave_satisfies_system :
    (∀ (e : Fin 3) (j : ℕ), 1 ≤ j → j ≤ 2 → ∀ t : ℤ, 0 ≤ t →
      table1Wave.uEdge e j (t + 1) + table1Wave.uEdge e j (t - 1) -
        table1Wave.uEdge e (j + 1) t - table1Wave.uEdge e (j - 1) t = 0) ∧
    IsDiscreteVertexContinuous table1Wave ∧
    (table1Wave.uEdge 0 0 0 = 1 ∧ table1Wave.uEdge 1 0 0 = 0 ∧ table1Wave.uEdge 2 0 0 = 0 ∧
      ∀ (e : Fin 3) (t : ℤ), 1 ≤ t → table1Wave.uEdge e 0 t = 0) ∧
    (∀ (e : Fin 3) (j : ℕ), 1 ≤ j → j ≤ 3 →
      table1Wave.uEdge e j 0 = 0 ∧ table1Wave.uEdge e j (-1) = 0) ∧
    (∀ t : ℤ, 0 ≤ t →
      (table1Wave.uEdge 0 2 t - table1Wave.uEdge 0 3 t) +
        (table1Wave.uEdge 1 2 t - table1Wave.uEdge 1 3 t) +
        (table1Wave.uEdge 2 2 t - table1Wave.uEdge 2 3 t) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e j hj1 hj2 t ht
    have hj0 : j ≠ 0 := by omega
    have hj3 : j ≠ 3 := by omega
    simp only [table1Wave, show (-1 : ℤ) ≤ t + 1 by omega, show (-1 : ℤ) ≤ t by omega,
      show (-1 : ℤ) ≤ t - 1 by omega, ↓reduceIte,
      show (t + 1 + 1).toNat = (t - 1 + 1).toNat + 2 by omega,
      show (t + 1).toNat = (t - 1 + 1).toNat + 1 by omega, table1Step, hj0, hj3]
    ring
  · rw [isDiscreteVertexContinuous_iff_endpoints]
    intro e t
    simp only [table1Wave]
    split_ifs with ht
    · exact table1Step_endpoints (t + 1).toNat e
    · exact ⟨rfl, rfl⟩
  · refine ⟨by simp [table1Wave, table1Step], by simp [table1Wave, table1Step],
      by simp [table1Wave, table1Step], fun e t ht ↦ ?_⟩
    have hge : (-1 : ℤ) ≤ t := by omega
    cases t with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast] at hge ht ⊢
      have hidx : ((n : ℤ) + 1).toNat = (n - 1) + 2 := by omega
      simp [table1Wave, hge, hidx, table1Step]
    | negSucc n => omega
  · intro e j hj1 hj2
    have hj0 : j ≠ 0 := by omega
    simp [table1Wave, table1Step, hj0]
  · intro t ht
    cases t with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast] at ht ⊢
      cases n with
      | zero => simp [table1Wave, table1Step]
      | succ m =>
        have hge : (-1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
        have hidx : (((m + 1 : ℕ) : ℤ) + 1).toNat = m + 2 := by omega
        have h23 : (2 : ℕ) ≠ 3 := by decide
        simp only [table1Wave, hge, ↓reduceIte]
        rw [hidx]
        simp only [table1Step, OfNat.ofNat_ne_zero, h23, ↓reduceIte]
        ring
    | negSucc n => omega

/-- `table2Wave` satisfies the interior discrete wave equation, vertex continuity, unit boundary
impulse at `t = 0`, zero initial data at `t = 0, -1`, and the `m = 0` nodal condition
`-u^0_{3,t+1} - u^0_{3,t-1} - u^0_{3,t} + u^0_{2,t} + u^1_{2,t} + u^2_{2,t} = 0` for all `t ≥ 0`. -/
theorem table2Wave_satisfies_system :
    (∀ (e : Fin 3) (j : ℕ), 1 ≤ j → j ≤ 2 → ∀ t : ℤ, 0 ≤ t →
      table2Wave.uEdge e j (t + 1) + table2Wave.uEdge e j (t - 1) -
        table2Wave.uEdge e (j + 1) t - table2Wave.uEdge e (j - 1) t = 0) ∧
    IsDiscreteVertexContinuous table2Wave ∧
    (table2Wave.uEdge 0 0 0 = 1 ∧ table2Wave.uEdge 1 0 0 = 0 ∧ table2Wave.uEdge 2 0 0 = 0 ∧
      ∀ (e : Fin 3) (t : ℤ), 1 ≤ t → table2Wave.uEdge e 0 t = 0) ∧
    (∀ (e : Fin 3) (j : ℕ), 1 ≤ j → j ≤ 3 →
      table2Wave.uEdge e j 0 = 0 ∧ table2Wave.uEdge e j (-1) = 0) ∧
    (∀ t : ℤ, 0 ≤ t →
      -table2Wave.uEdge 0 3 (t + 1) - table2Wave.uEdge 0 3 (t - 1) - table2Wave.uEdge 0 3 t +
        table2Wave.uEdge 0 2 t + table2Wave.uEdge 1 2 t + table2Wave.uEdge 2 2 t = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e j hj1 hj2 t ht
    have hj0 : j ≠ 0 := by omega
    have hj3 : j ≠ 3 := by omega
    simp only [table2Wave, show (-1 : ℤ) ≤ t + 1 by omega, show (-1 : ℤ) ≤ t by omega,
      show (-1 : ℤ) ≤ t - 1 by omega, ↓reduceIte,
      show (t + 1 + 1).toNat = (t - 1 + 1).toNat + 2 by omega,
      show (t + 1).toNat = (t - 1 + 1).toNat + 1 by omega, table2Step, hj0, hj3]
    ring
  · rw [isDiscreteVertexContinuous_iff_endpoints]
    intro e t
    simp only [table2Wave]
    split_ifs with ht
    · exact table2Step_endpoints (t + 1).toNat e
    · exact ⟨rfl, rfl⟩
  · refine ⟨by simp [table2Wave, table2Step], by simp [table2Wave, table2Step],
      by simp [table2Wave, table2Step], fun e t ht ↦ ?_⟩
    have hge : (-1 : ℤ) ≤ t := by omega
    cases t with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast] at hge ht ⊢
      have hidx : ((n : ℤ) + 1).toNat = (n - 1) + 2 := by omega
      simp [table2Wave, hge, hidx, table2Step]
    | negSucc n => omega
  · intro e j hj1 hj2
    have hj0 : j ≠ 0 := by omega
    simp [table2Wave, table2Step, hj0]
  · intro t ht
    simp only [table2Wave, show (-1 : ℤ) ≤ t + 1 by omega, show (-1 : ℤ) ≤ t by omega,
      show (-1 : ℤ) ≤ t - 1 by omega, ↓reduceIte,
      show (t + 1 + 1).toNat = (t - 1 + 1).toNat + 2 by omega,
      show (t + 1).toNat = (t - 1 + 1).toNat + 1 by omega, table2Step, OfNat.ofNat_ne_zero]
    rw [← (table2Step_endpoints ((t - 1 + 1).toNat + 1) 0).2,
      ← (table2Step_endpoints (t - 1 + 1).toNat 0).2]
    ring

/-- `table3Wave` solves the direct discrete wave problem `IsDiscreteGraphWaveSolution` on
`star3Graph` (`N = 3`) under the matching Kirchhoff condition (`m = 1/2`), with central impulse
response `2/3` at `t = 3`. -/
theorem table3Wave_isSolution :
    IsDiscreteGraphWaveSolution star3Graph (fun _ ↦ 3) {v : Fin 4 | v ≠ 3}
      (fun _ _ ↦ 0) table3Wave ∧
    table3Wave.uVert 3 3 = 2 / 3 := star3ImpulseWave_isSolution

attribute [local irreducible] table1Step table2Step

private noncomputable def table1Ref : ℕ → ℕ → ℕ → ℝ
  | 1, 0, 0 => 1
  | 2, 0, 1 => 1
  | 3, 0, 2 => 1
  | 3, _, 3 => 1 / 3
  | 4, _, 2 => 1 / 3
  | 4, _, 3 => 1 / 3
  | 5, 0, 1 => 1 / 3
  | 5, 0, 2 => -2 / 3
  | 5, _, 1 => 1 / 3
  | 5, _, 2 => 1 / 3
  | 6, 0, 1 => -2 / 3
  | 6, _, 1 => 1 / 3
  | 7, _, 1 => -1 / 3
  | _, _, _ => 0

private lemma table1Step_succ_succ (m : ℕ) (e : Fin 3) (j : ℕ) :
    (table1Step (m + 2)).1 e j =
      if j = 0 then 0
      else if j = 3 then
        (((table1Step (m + 1)).1 ⟨0, by decide⟩ 3 + (table1Step (m + 1)).1 ⟨0, by decide⟩ 1 -
          (table1Step m).1 ⟨0, by decide⟩ 2) +
         ((table1Step (m + 1)).1 ⟨1, by decide⟩ 3 + (table1Step (m + 1)).1 ⟨1, by decide⟩ 1 -
          (table1Step m).1 ⟨1, by decide⟩ 2) +
         ((table1Step (m + 1)).1 ⟨2, by decide⟩ 3 + (table1Step (m + 1)).1 ⟨2, by decide⟩ 1 -
          (table1Step m).1 ⟨2, by decide⟩ 2)) / 3
      else (table1Step (m + 1)).1 e (j + 1) + (table1Step (m + 1)).1 e (j - 1) -
        (table1Step m).1 e j := by
  rw [table1Step]; rfl

private lemma table1Step_eval_le_5 (n : ℕ) (hn : n ≤ 5) (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table1Step n).1 e j = table1Ref n e.1 j := by
  interval_cases n
  · fin_cases e <;> interval_cases j <;> simp [table1Step, table1Ref]
  · fin_cases e <;> interval_cases j <;> simp [table1Step, table1Ref]
  · fin_cases e <;> interval_cases j <;> simp [table1Step, table1Ref]
  · fin_cases e <;> interval_cases j <;> simp [table1Step, table1Ref]
  · fin_cases e <;> interval_cases j <;> simp [table1Step, table1Ref] <;> norm_num
  · fin_cases e <;> interval_cases j <;> simp [table1Step, table1Ref] <;> norm_num

private lemma table1Step_eval_6 (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table1Step 6).1 e j = table1Ref 6 e.1 j := by
  have he5 : ∀ j' ≤ 3, (table1Step 5).1 e j' = table1Ref 5 e.1 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 5 le_rfl e j' hj'
  have he4 : ∀ j' ≤ 3, (table1Step 4).1 e j' = table1Ref 4 e.1 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 4 (by omega) e j' hj'
  have h5_0 : ∀ j' ≤ 3, (table1Step 5).1 ⟨0, by decide⟩ j' = table1Ref 5 0 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 5 le_rfl ⟨0, by decide⟩ j' hj'
  have h5_1 : ∀ j' ≤ 3, (table1Step 5).1 ⟨1, by decide⟩ j' = table1Ref 5 1 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 5 le_rfl ⟨1, by decide⟩ j' hj'
  have h5_2 : ∀ j' ≤ 3, (table1Step 5).1 ⟨2, by decide⟩ j' = table1Ref 5 2 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 5 le_rfl ⟨2, by decide⟩ j' hj'
  have h4_0 : ∀ j' ≤ 3, (table1Step 4).1 ⟨0, by decide⟩ j' = table1Ref 4 0 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 4 (by omega) ⟨0, by decide⟩ j' hj'
  have h4_1 : ∀ j' ≤ 3, (table1Step 4).1 ⟨1, by decide⟩ j' = table1Ref 4 1 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 4 (by omega) ⟨1, by decide⟩ j' hj'
  have h4_2 : ∀ j' ≤ 3, (table1Step 4).1 ⟨2, by decide⟩ j' = table1Ref 4 2 j' :=
    fun j' hj' ↦ table1Step_eval_le_5 4 (by omega) ⟨2, by decide⟩ j' hj'
  have h13 : (1 = 3) ↔ False := by decide
  have h23 : (2 = 3) ↔ False := by decide
  fin_cases e <;> interval_cases j <;>
    (rw [show (6 : ℕ) = 4 + 2 from rfl, table1Step_succ_succ];
     simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h13, h23, ↓reduceIte];
     try simp only [he5 0 (by omega), he5 1 (by omega), he5 2 (by omega), he5 3 (by omega),
       he4 1 (by omega), he4 2 (by omega)]
     try simp only [h5_0 1 (by omega), h5_0 3 (by omega),
       h5_1 1 (by omega), h5_1 3 (by omega), h5_2 1 (by omega), h5_2 3 (by omega),
       h4_0 2 (by omega), h4_1 2 (by omega), h4_2 2 (by omega)]
     dsimp only [table1Ref]; norm_num)

private lemma table1Step_eval_7 (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table1Step 7).1 e j = table1Ref 7 e.1 j := by
  by_cases hj3 : j = 3
  · subst hj3
    have h601 : (table1Step 6).1 ⟨0, by decide⟩ 1 = -2 / 3 := by
      have h := table1Step_eval_6 ⟨0, by decide⟩ 1 (by omega); dsimp only [table1Ref] at h; exact h
    have h603 : (table1Step 6).1 ⟨0, by decide⟩ 3 = 0 := by
      have h := table1Step_eval_6 ⟨0, by decide⟩ 3 (by omega); dsimp only [table1Ref] at h; exact h
    have h611 : (table1Step 6).1 ⟨1, by decide⟩ 1 = 1 / 3 := by
      have h := table1Step_eval_6 ⟨1, by decide⟩ 1 (by omega); dsimp only [table1Ref] at h; exact h
    have h613 : (table1Step 6).1 ⟨1, by decide⟩ 3 = 0 := by
      have h := table1Step_eval_6 ⟨1, by decide⟩ 3 (by omega); dsimp only [table1Ref] at h; exact h
    have h621 : (table1Step 6).1 ⟨2, by decide⟩ 1 = 1 / 3 := by
      have h := table1Step_eval_6 ⟨2, by decide⟩ 1 (by omega); dsimp only [table1Ref] at h; exact h
    have h623 : (table1Step 6).1 ⟨2, by decide⟩ 3 = 0 := by
      have h := table1Step_eval_6 ⟨2, by decide⟩ 3 (by omega); dsimp only [table1Ref] at h; exact h
    have h502 : (table1Step 5).1 ⟨0, by decide⟩ 2 = -2 / 3 := by
      have h := table1Step_eval_le_5 5 le_rfl ⟨0, by decide⟩ 2 (by omega)
      dsimp only [table1Ref] at h; exact h
    have h512 : (table1Step 5).1 ⟨1, by decide⟩ 2 = 1 / 3 := by
      have h := table1Step_eval_le_5 5 le_rfl ⟨1, by decide⟩ 2 (by omega)
      dsimp only [table1Ref] at h; exact h
    have h522 : (table1Step 5).1 ⟨2, by decide⟩ 2 = 1 / 3 := by
      have h := table1Step_eval_le_5 5 le_rfl ⟨2, by decide⟩ 2 (by omega)
      dsimp only [table1Ref] at h; exact h
    rw [show (7 : ℕ) = 5 + 2 from rfl, table1Step_succ_succ]
    simp only [Nat.reduceAdd, Nat.succ_ne_zero, ↓reduceIte,
      h601, h603, h611, h613, h621, h623, h502, h512, h522]
    fin_cases e <;> (dsimp only [table1Ref]; norm_num)
  · have hj2 : j ≤ 2 := by omega
    have he6 : ∀ j' ≤ 3, (table1Step 6).1 e j' = table1Ref 6 e.1 j' :=
      fun j' hj' ↦ table1Step_eval_6 e j' hj'
    have he5 : ∀ j' ≤ 3, (table1Step 5).1 e j' = table1Ref 5 e.1 j' :=
      fun j' hj' ↦ table1Step_eval_le_5 5 le_rfl e j' hj'
    have h13 : (1 = 3) ↔ False := by decide
    have h23 : (2 = 3) ↔ False := by decide
    interval_cases j
    · rw [show (7 : ℕ) = 5 + 2 from rfl, table1Step_succ_succ]
      simp only [Nat.reduceAdd, ↓reduceIte]
      fin_cases e <;> (dsimp only [table1Ref]; norm_num)
    · rw [show (7 : ℕ) = 5 + 2 from rfl, table1Step_succ_succ]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h13, ↓reduceIte,
        he6 2 (by omega), he6 0 (by omega), he5 1 (by omega)]
      fin_cases e <;> (dsimp only [table1Ref]; norm_num)
    · fin_cases e
      · have h63 : (table1Step 6).1 ⟨0, by decide⟩ 3 = 0 := by
          have h := table1Step_eval_6 ⟨0, by decide⟩ 3 (by omega)
          dsimp only [table1Ref] at h; exact h
        have h61 : (table1Step 6).1 ⟨0, by decide⟩ 1 = -2 / 3 := by
          have h := table1Step_eval_6 ⟨0, by decide⟩ 1 (by omega)
          dsimp only [table1Ref] at h; exact h
        have h52 : (table1Step 5).1 ⟨0, by decide⟩ 2 = -2 / 3 := by
          have h := table1Step_eval_le_5 5 le_rfl ⟨0, by decide⟩ 2 (by omega)
          dsimp only [table1Ref] at h; exact h
        rw [show (7 : ℕ) = 5 + 2 from rfl, table1Step_succ_succ]
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h23, ↓reduceIte, h63, h61, h52]
        dsimp only [table1Ref]; norm_num
      · have h63 : (table1Step 6).1 ⟨1, by decide⟩ 3 = 0 := by
          have h := table1Step_eval_6 ⟨1, by decide⟩ 3 (by omega)
          dsimp only [table1Ref] at h; exact h
        have h61 : (table1Step 6).1 ⟨1, by decide⟩ 1 = 1 / 3 := by
          have h := table1Step_eval_6 ⟨1, by decide⟩ 1 (by omega)
          dsimp only [table1Ref] at h; exact h
        have h52 : (table1Step 5).1 ⟨1, by decide⟩ 2 = 1 / 3 := by
          have h := table1Step_eval_le_5 5 le_rfl ⟨1, by decide⟩ 2 (by omega)
          dsimp only [table1Ref] at h; exact h
        rw [show (7 : ℕ) = 5 + 2 from rfl, table1Step_succ_succ]
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h23, ↓reduceIte, h63, h61, h52]
        dsimp only [table1Ref]; norm_num
      · have h63 : (table1Step 6).1 ⟨2, by decide⟩ 3 = 0 := by
          have h := table1Step_eval_6 ⟨2, by decide⟩ 3 (by omega)
          dsimp only [table1Ref] at h; exact h
        have h61 : (table1Step 6).1 ⟨2, by decide⟩ 1 = 1 / 3 := by
          have h := table1Step_eval_6 ⟨2, by decide⟩ 1 (by omega)
          dsimp only [table1Ref] at h; exact h
        have h52 : (table1Step 5).1 ⟨2, by decide⟩ 2 = 1 / 3 := by
          have h := table1Step_eval_le_5 5 le_rfl ⟨2, by decide⟩ 2 (by omega)
          dsimp only [table1Ref] at h; exact h
        rw [show (7 : ℕ) = 5 + 2 from rfl, table1Step_succ_succ]
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h23, ↓reduceIte, h63, h61, h52]
        dsimp only [table1Ref]; norm_num

private lemma table1Step_eval (n : ℕ) (hn : n ≤ 7) (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table1Step n).1 e j = table1Ref n e.1 j := by
  by_cases hn5 : n ≤ 5
  · exact table1Step_eval_le_5 n hn5 e j hj
  · have hn67 : n = 6 ∨ n = 7 := by omega
    rcases hn67 with rfl | rfl
    · exact table1Step_eval_6 e j hj
    · exact table1Step_eval_7 e j hj

private lemma table1Wave_of_le_six (i : Fin 3) (j : ℕ) (hj : j ≤ 3) (t : ℤ) (ht1 : -1 ≤ t)
    (ht2 : t ≤ 6) : table1Wave.uEdge i j t = table1Ref (t + 1).toNat i.1 j := by
  simp only [table1Wave, ht1, ↓reduceIte]
  exact table1Step_eval (t + 1).toNat (by omega) i j hj

private noncomputable def table2Ref : ℕ → ℕ → ℕ → ℝ
  | 1, 0, 0 => 1
  | 2, 0, 1 => 1
  | 3, 0, 2 => 1
  | 4, _, 3 => 1
  | 5, 0, 2 => 0
  | 5, 0, 3 => -1
  | 5, _, 2 => 1
  | 5, _, 3 => -1
  | 6, 0, 1 => 0
  | 6, 0, 2 => -1
  | 6, 0, 3 => 2
  | 6, _, 1 => 1
  | 6, _, 2 => -1
  | 6, _, 3 => 2
  | 7, _, 1 => -1
  | 7, _, 2 => 2
  | 7, _, 3 => -4
  | _, _, _ => 0

private lemma table2Step_succ_succ (m : ℕ) (e : Fin 3) (j : ℕ) :
    (table2Step (m + 2)).1 e j =
      if j = 0 then 0
      else if j = 3 then
        (table2Step (m + 1)).1 ⟨0, by decide⟩ 2 + (table2Step (m + 1)).1 ⟨1, by decide⟩ 2 +
          (table2Step (m + 1)).1 ⟨2, by decide⟩ 2 -
          (table2Step (m + 1)).2 3 - (table2Step m).2 3
      else (table2Step (m + 1)).1 e (j + 1) + (table2Step (m + 1)).1 e (j - 1) -
        (table2Step m).1 e j := by
  rw [table2Step]; rfl

private lemma table2Step_eval_le_5 (n : ℕ) (hn : n ≤ 5) (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table2Step n).1 e j = table2Ref n e.1 j := by
  interval_cases n
  · fin_cases e <;> interval_cases j <;> simp [table2Step, table2Ref]
  · fin_cases e <;> interval_cases j <;> simp [table2Step, table2Ref]
  · fin_cases e <;> interval_cases j <;> simp [table2Step, table2Ref]
  · fin_cases e <;> interval_cases j <;> simp [table2Step, table2Ref]
  · fin_cases e <;> interval_cases j <;> simp [table2Step, table2Ref]
  · fin_cases e <;> interval_cases j <;> simp [table2Step, table2Ref]

private lemma table2Step_eval_6 (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table2Step 6).1 e j = table2Ref 6 e.1 j := by
  have he5 : ∀ j' ≤ 3, (table2Step 5).1 e j' = table2Ref 5 e.1 j' :=
    fun j' hj' ↦ table2Step_eval_le_5 5 le_rfl e j' hj'
  have he4 : ∀ j' ≤ 3, (table2Step 4).1 e j' = table2Ref 4 e.1 j' :=
    fun j' hj' ↦ table2Step_eval_le_5 4 (by omega) e j' hj'
  have h5_0 : ∀ j' ≤ 3, (table2Step 5).1 ⟨0, by decide⟩ j' = table2Ref 5 0 j' :=
    fun j' hj' ↦ table2Step_eval_le_5 5 le_rfl ⟨0, by decide⟩ j' hj'
  have h5_1 : ∀ j' ≤ 3, (table2Step 5).1 ⟨1, by decide⟩ j' = table2Ref 5 1 j' :=
    fun j' hj' ↦ table2Step_eval_le_5 5 le_rfl ⟨1, by decide⟩ j' hj'
  have h5_2 : ∀ j' ≤ 3, (table2Step 5).1 ⟨2, by decide⟩ j' = table2Ref 5 2 j' :=
    fun j' hj' ↦ table2Step_eval_le_5 5 le_rfl ⟨2, by decide⟩ j' hj'
  have hv1 : (table2Step 5).2 3 = table2Ref 5 0 3 := by
    rw [← (table2Step_endpoints 5 0).2]; exact h5_0 3 (by omega)
  have hv0 : (table2Step 4).2 3 = table2Ref 4 0 3 := by
    rw [← (table2Step_endpoints 4 0).2]; exact table2Step_eval_le_5 4 (by omega) 0 3 (by omega)
  have h13 : (1 = 3) ↔ False := by decide
  have h23 : (2 = 3) ↔ False := by decide
  fin_cases e <;> interval_cases j <;>
    (rw [show (6 : ℕ) = 4 + 2 from rfl, table2Step_succ_succ];
     simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h13, h23, ↓reduceIte, hv1, hv0];
     try simp only [he5 0 (by omega), he5 1 (by omega), he5 2 (by omega), he5 3 (by omega),
       he4 1 (by omega), he4 2 (by omega)]
     try simp only [h5_0 2 (by omega), h5_1 2 (by omega), h5_2 2 (by omega)]
     dsimp only [table2Ref]; norm_num)

private lemma table2Step_eval_7 (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table2Step 7).1 e j = table2Ref 7 e.1 j := by
  by_cases hj3 : j = 3
  · subst hj3
    have h602 : (table2Step 6).1 ⟨0, by decide⟩ 2 = -1 := by
      have h := table2Step_eval_6 ⟨0, by decide⟩ 2 (by omega); dsimp only [table2Ref] at h; exact h
    have h612 : (table2Step 6).1 ⟨1, by decide⟩ 2 = -1 := by
      have h := table2Step_eval_6 ⟨1, by decide⟩ 2 (by omega); dsimp only [table2Ref] at h; exact h
    have h622 : (table2Step 6).1 ⟨2, by decide⟩ 2 = -1 := by
      have h := table2Step_eval_6 ⟨2, by decide⟩ 2 (by omega); dsimp only [table2Ref] at h; exact h
    have hv1 : (table2Step 6).2 3 = 2 := by
      rw [← (table2Step_endpoints 6 0).2]
      have h := table2Step_eval_6 0 3 (by omega); dsimp only [table2Ref] at h; exact h
    have hv0 : (table2Step 5).2 3 = -1 := by
      rw [← (table2Step_endpoints 5 0).2]
      have h := table2Step_eval_le_5 5 le_rfl 0 3 (by omega); dsimp only [table2Ref] at h; exact h
    rw [show (7 : ℕ) = 5 + 2 from rfl, table2Step_succ_succ]
    simp only [Nat.reduceAdd, Nat.succ_ne_zero, ↓reduceIte, h602, h612, h622, hv1, hv0]
    fin_cases e <;> (dsimp only [table2Ref]; norm_num)
  · have hj2 : j ≤ 2 := by omega
    have he6 : ∀ j' ≤ 3, (table2Step 6).1 e j' = table2Ref 6 e.1 j' :=
      fun j' hj' ↦ table2Step_eval_6 e j' hj'
    have he5 : ∀ j' ≤ 3, (table2Step 5).1 e j' = table2Ref 5 e.1 j' :=
      fun j' hj' ↦ table2Step_eval_le_5 5 le_rfl e j' hj'
    have h13 : (1 = 3) ↔ False := by decide
    have h23 : (2 = 3) ↔ False := by decide
    interval_cases j
    · rw [show (7 : ℕ) = 5 + 2 from rfl, table2Step_succ_succ]
      simp only [Nat.reduceAdd, ↓reduceIte]
      fin_cases e <;> (dsimp only [table2Ref]; norm_num)
    · rw [show (7 : ℕ) = 5 + 2 from rfl, table2Step_succ_succ]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h13, ↓reduceIte,
        he6 2 (by omega), he6 0 (by omega), he5 1 (by omega)]
      fin_cases e <;> (dsimp only [table2Ref]; norm_num)
    · fin_cases e
      · have h63 : (table2Step 6).1 ⟨0, by decide⟩ 3 = 2 := by
          have h := table2Step_eval_6 ⟨0, by decide⟩ 3 (by omega)
          dsimp only [table2Ref] at h; exact h
        have h61 : (table2Step 6).1 ⟨0, by decide⟩ 1 = 0 := by
          have h := table2Step_eval_6 ⟨0, by decide⟩ 1 (by omega)
          dsimp only [table2Ref] at h; exact h
        have h52 : (table2Step 5).1 ⟨0, by decide⟩ 2 = 0 := by
          have h := table2Step_eval_le_5 5 le_rfl ⟨0, by decide⟩ 2 (by omega)
          dsimp only [table2Ref] at h; exact h
        rw [show (7 : ℕ) = 5 + 2 from rfl, table2Step_succ_succ]
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h23, ↓reduceIte, h63, h61, h52]
        dsimp only [table2Ref]; norm_num
      · have h63 : (table2Step 6).1 ⟨1, by decide⟩ 3 = 2 := by
          have h := table2Step_eval_6 ⟨1, by decide⟩ 3 (by omega)
          dsimp only [table2Ref] at h; exact h
        have h61 : (table2Step 6).1 ⟨1, by decide⟩ 1 = 1 := by
          have h := table2Step_eval_6 ⟨1, by decide⟩ 1 (by omega)
          dsimp only [table2Ref] at h; exact h
        have h52 : (table2Step 5).1 ⟨1, by decide⟩ 2 = 1 := by
          have h := table2Step_eval_le_5 5 le_rfl ⟨1, by decide⟩ 2 (by omega)
          dsimp only [table2Ref] at h; exact h
        rw [show (7 : ℕ) = 5 + 2 from rfl, table2Step_succ_succ]
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h23, ↓reduceIte, h63, h61, h52]
        dsimp only [table2Ref]; norm_num
      · have h63 : (table2Step 6).1 ⟨2, by decide⟩ 3 = 2 := by
          have h := table2Step_eval_6 ⟨2, by decide⟩ 3 (by omega)
          dsimp only [table2Ref] at h; exact h
        have h61 : (table2Step 6).1 ⟨2, by decide⟩ 1 = 1 := by
          have h := table2Step_eval_6 ⟨2, by decide⟩ 1 (by omega)
          dsimp only [table2Ref] at h; exact h
        have h52 : (table2Step 5).1 ⟨2, by decide⟩ 2 = 1 := by
          have h := table2Step_eval_le_5 5 le_rfl ⟨2, by decide⟩ 2 (by omega)
          dsimp only [table2Ref] at h; exact h
        rw [show (7 : ℕ) = 5 + 2 from rfl, table2Step_succ_succ]
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.succ_ne_zero, h23, ↓reduceIte, h63, h61, h52]
        dsimp only [table2Ref]; norm_num

private lemma table2Step_eval (n : ℕ) (hn : n ≤ 7) (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table2Step n).1 e j = table2Ref n e.1 j := by
  by_cases hn5 : n ≤ 5
  · exact table2Step_eval_le_5 n hn5 e j hj
  · have hn67 : n = 6 ∨ n = 7 := by omega
    rcases hn67 with rfl | rfl
    · exact table2Step_eval_6 e j hj
    · exact table2Step_eval_7 e j hj

private lemma table2Wave_of_le_six (i : Fin 3) (j : ℕ) (hj : j ≤ 3) (t : ℤ) (ht1 : -1 ≤ t)
    (ht2 : t ≤ 6) : table2Wave.uEdge i j t = table2Ref (t + 1).toNat i.1 j := by
  simp only [table2Wave, ht1, ↓reduceIte]
  exact table2Step_eval (t + 1).toNat (by omega) i j hj

private noncomputable def star3Ref : ℕ → ℕ → ℕ → ℝ
  | 1, 0, 0 => 1
  | 2, 0, 1 => 1
  | 3, 0, 2 => 1
  | 4, _, 3 => 2 / 3
  | 5, 0, 2 => -1 / 3
  | 5, _, 2 => 2 / 3
  | 6, 0, 1 => -1 / 3
  | 6, _, 1 => 2 / 3
  | _, _, _ => 0

private lemma table3Step_eval (n : ℕ) (hn : n ≤ 7) (e : Fin 3) (j : ℕ) (hj : j ≤ 3) :
    (table3Step n).1 e j = star3Ref n e.1 j := by
  induction n using Nat.strong_induction_on generalizing e j with
  | ind n ih =>
    rcases n with _ | _ | m
    · fin_cases e <;> interval_cases j <;> simp [table3Step, star3Ref]
    · fin_cases e <;> interval_cases j <;> simp [table3Step, star3Ref]
    · have hm : m ≤ 5 := by omega
      interval_cases m
      · fin_cases e <;> interval_cases j <;> simp [table3Step, star3Ref]
      · fin_cases e <;> interval_cases j <;> simp [table3Step, star3Ref]
      · fin_cases e <;> interval_cases j <;> simp [table3Step, star3Ref]
      · fin_cases e <;> interval_cases j <;> simp [table3Step, star3Ref]; norm_num
      · have h1_0 : ∀ e', (table3Step 5).1 e' 0 = star3Ref 5 e'.1 0 :=
          fun e' ↦ ih 5 (by omega) (by omega) e' 0 (by omega)
        have h1_1 : ∀ e', (table3Step 5).1 e' 1 = star3Ref 5 e'.1 1 :=
          fun e' ↦ ih 5 (by omega) (by omega) e' 1 (by omega)
        have h1_2 : ∀ e', (table3Step 5).1 e' 2 = star3Ref 5 e'.1 2 :=
          fun e' ↦ ih 5 (by omega) (by omega) e' 2 (by omega)
        have h1_3 : ∀ e', (table3Step 5).1 e' 3 = star3Ref 5 e'.1 3 :=
          fun e' ↦ ih 5 (by omega) (by omega) e' 3 (by omega)
        have h0_1 : ∀ e', (table3Step 4).1 e' 1 = star3Ref 4 e'.1 1 :=
          fun e' ↦ ih 4 (by omega) (by omega) e' 1 (by omega)
        have h0_2 : ∀ e', (table3Step 4).1 e' 2 = star3Ref 4 e'.1 2 :=
          fun e' ↦ ih 4 (by omega) (by omega) e' 2 (by omega)
        have hv0 : (table3Step 4).2 3 = star3Ref 4 0 3 := by
          rw [← (table3Step_endpoints 4 0).2]; exact ih 4 (by omega) (by omega) 0 3 (by omega)
        fin_cases e <;> interval_cases j <;>
          (rw [table3Step]; simp only [Nat.reduceAdd, Nat.reduceSub, hv0, h1_0, h1_1, h1_2,
            h1_3, h0_1, h0_2, star3Ref]; norm_num)
      · have h1_0 : ∀ e', (table3Step 6).1 e' 0 = star3Ref 6 e'.1 0 :=
          fun e' ↦ ih 6 (by omega) (by omega) e' 0 (by omega)
        have h1_1 : ∀ e', (table3Step 6).1 e' 1 = star3Ref 6 e'.1 1 :=
          fun e' ↦ ih 6 (by omega) (by omega) e' 1 (by omega)
        have h1_2 : ∀ e', (table3Step 6).1 e' 2 = star3Ref 6 e'.1 2 :=
          fun e' ↦ ih 6 (by omega) (by omega) e' 2 (by omega)
        have h1_3 : ∀ e', (table3Step 6).1 e' 3 = star3Ref 6 e'.1 3 :=
          fun e' ↦ ih 6 (by omega) (by omega) e' 3 (by omega)
        have h0_1 : ∀ e', (table3Step 5).1 e' 1 = star3Ref 5 e'.1 1 :=
          fun e' ↦ ih 5 (by omega) (by omega) e' 1 (by omega)
        have h0_2 : ∀ e', (table3Step 5).1 e' 2 = star3Ref 5 e'.1 2 :=
          fun e' ↦ ih 5 (by omega) (by omega) e' 2 (by omega)
        have hv0 : (table3Step 5).2 3 = star3Ref 5 0 3 := by
          rw [← (table3Step_endpoints 5 0).2]; exact ih 5 (by omega) (by omega) 0 3 (by omega)
        fin_cases e <;> interval_cases j <;>
          (rw [table3Step]; simp only [Nat.reduceAdd, Nat.reduceSub, hv0, h1_0, h1_1, h1_2,
            h1_3, h0_1, h0_2, star3Ref]; norm_num)

private lemma table3Wave_of_le_six (i : Fin 3) (j : ℕ) (hj : j ≤ 3) (t : ℤ) (ht1 : -1 ≤ t)
    (ht2 : t ≤ 6) : table3Wave.uEdge i j t = star3Ref (t + 1).toNat i.1 j := by
  change (if -1 ≤ t then (star3Step (t + 1).toNat).1 i j else 0) = _
  rw [← table3Step_eq_star3Step]
  simp only [ht1, ↓reduceIte]
  exact table3Step_eval (t + 1).toNat (by omega) i j hj

/-- Complete verification of all entries in Table 1 (`t = -1, ..., 6`, `j = 0, 1, 2, 3`,
`i = 0, 1, 2`), exhibiting wave spreading across consecutive time steps under `m = -1`. -/
theorem table1Wave_entries :
    (∀ (i : Fin 3) (j : ℕ), j ≤ 3 → table1Wave.uEdge i j (-1) = 0) ∧
    (table1Wave.uEdge 0 0 0 = 1 ∧ table1Wave.uEdge 0 1 0 = 0 ∧ table1Wave.uEdge 0 2 0 = 0 ∧
      table1Wave.uEdge 0 3 0 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table1Wave.uEdge i j 0 = 0) ∧
    (table1Wave.uEdge 0 0 1 = 0 ∧ table1Wave.uEdge 0 1 1 = 1 ∧ table1Wave.uEdge 0 2 1 = 0 ∧
      table1Wave.uEdge 0 3 1 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table1Wave.uEdge i j 1 = 0) ∧
    (table1Wave.uEdge 0 0 2 = 0 ∧ table1Wave.uEdge 0 1 2 = 0 ∧ table1Wave.uEdge 0 2 2 = 1 ∧
      table1Wave.uEdge 0 3 2 = 1 / 3 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table1Wave.uEdge i 3 2 = 1 / 3 ∧ table1Wave.uEdge i 2 2 = 0 ∧
        table1Wave.uEdge i 1 2 = 0 ∧ table1Wave.uEdge i 0 2 = 0) ∧
    (table1Wave.uEdge 0 0 3 = 0 ∧ table1Wave.uEdge 0 1 3 = 0 ∧ table1Wave.uEdge 0 2 3 = 1 / 3 ∧
      table1Wave.uEdge 0 3 3 = 1 / 3 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table1Wave.uEdge i 3 3 = 1 / 3 ∧ table1Wave.uEdge i 2 3 = 1 / 3 ∧
        table1Wave.uEdge i 1 3 = 0 ∧ table1Wave.uEdge i 0 3 = 0) ∧
    (table1Wave.uEdge 0 0 4 = 0 ∧ table1Wave.uEdge 0 1 4 = 1 / 3 ∧
      table1Wave.uEdge 0 2 4 = -2 / 3 ∧ table1Wave.uEdge 0 3 4 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table1Wave.uEdge i 3 4 = 0 ∧ table1Wave.uEdge i 2 4 = 1 / 3 ∧
        table1Wave.uEdge i 1 4 = 1 / 3 ∧ table1Wave.uEdge i 0 4 = 0) ∧
    (table1Wave.uEdge 0 0 5 = 0 ∧ table1Wave.uEdge 0 1 5 = -2 / 3 ∧
      table1Wave.uEdge 0 2 5 = 0 ∧ table1Wave.uEdge 0 3 5 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table1Wave.uEdge i 3 5 = 0 ∧ table1Wave.uEdge i 2 5 = 0 ∧
        table1Wave.uEdge i 1 5 = 1 / 3 ∧ table1Wave.uEdge i 0 5 = 0) ∧
    (table1Wave.uEdge 0 0 6 = 0 ∧ table1Wave.uEdge 0 1 6 = -1 / 3 ∧
      table1Wave.uEdge 0 2 6 = 0 ∧ table1Wave.uEdge 0 3 6 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table1Wave.uEdge i 3 6 = 0 ∧ table1Wave.uEdge i 2 6 = 0 ∧
        table1Wave.uEdge i 1 6 = -1 / 3 ∧ table1Wave.uEdge i 0 6 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hj; rw [table1Wave_of_le_six i j hj (-1) (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> rfl
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table1Wave_of_le_six i j hj 0 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [table1Ref]
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table1Wave_of_le_six i j hj 1 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [table1Ref]
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table1Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table1Ref]
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table1Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table1Ref]
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table1Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table1Ref]
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table1Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table1Ref]
  · refine ⟨by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table1Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table1Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table1Ref]

/-- Complete verification of all entries in Table 2 (`t = -1, ..., 6`, `j = 0, 1, 2, 3`,
`i = 0, 1, 2`), exhibiting exponential nodal resonance `1, -1, 2, -4` at `j = 3` under `m = 0`. -/
theorem table2Wave_entries :
    (∀ (i : Fin 3) (j : ℕ), j ≤ 3 → table2Wave.uEdge i j (-1) = 0) ∧
    (table2Wave.uEdge 0 0 0 = 1 ∧ table2Wave.uEdge 0 1 0 = 0 ∧ table2Wave.uEdge 0 2 0 = 0 ∧
      table2Wave.uEdge 0 3 0 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table2Wave.uEdge i j 0 = 0) ∧
    (table2Wave.uEdge 0 0 1 = 0 ∧ table2Wave.uEdge 0 1 1 = 1 ∧ table2Wave.uEdge 0 2 1 = 0 ∧
      table2Wave.uEdge 0 3 1 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table2Wave.uEdge i j 1 = 0) ∧
    (table2Wave.uEdge 0 0 2 = 0 ∧ table2Wave.uEdge 0 1 2 = 0 ∧ table2Wave.uEdge 0 2 2 = 1 ∧
      table2Wave.uEdge 0 3 2 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table2Wave.uEdge i j 2 = 0) ∧
    (table2Wave.uEdge 0 0 3 = 0 ∧ table2Wave.uEdge 0 1 3 = 0 ∧ table2Wave.uEdge 0 2 3 = 0 ∧
      table2Wave.uEdge 0 3 3 = 1 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table2Wave.uEdge i 3 3 = 1 ∧ table2Wave.uEdge i 2 3 = 0 ∧
        table2Wave.uEdge i 1 3 = 0 ∧ table2Wave.uEdge i 0 3 = 0) ∧
    (table2Wave.uEdge 0 0 4 = 0 ∧ table2Wave.uEdge 0 1 4 = 0 ∧ table2Wave.uEdge 0 2 4 = 0 ∧
      table2Wave.uEdge 0 3 4 = -1 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table2Wave.uEdge i 3 4 = -1 ∧ table2Wave.uEdge i 2 4 = 1 ∧
        table2Wave.uEdge i 1 4 = 0 ∧ table2Wave.uEdge i 0 4 = 0) ∧
    (table2Wave.uEdge 0 0 5 = 0 ∧ table2Wave.uEdge 0 1 5 = 0 ∧ table2Wave.uEdge 0 2 5 = -1 ∧
      table2Wave.uEdge 0 3 5 = 2 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table2Wave.uEdge i 3 5 = 2 ∧ table2Wave.uEdge i 2 5 = -1 ∧
        table2Wave.uEdge i 1 5 = 1 ∧ table2Wave.uEdge i 0 5 = 0) ∧
    (table2Wave.uEdge 0 0 6 = 0 ∧ table2Wave.uEdge 0 1 6 = -1 ∧ table2Wave.uEdge 0 2 6 = 2 ∧
      table2Wave.uEdge 0 3 6 = -4 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table2Wave.uEdge i 3 6 = -4 ∧ table2Wave.uEdge i 2 6 = 2 ∧
        table2Wave.uEdge i 1 6 = -1 ∧ table2Wave.uEdge i 0 6 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hj; rw [table2Wave_of_le_six i j hj (-1) (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> rfl
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table2Wave_of_le_six i j hj 0 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [table2Ref]
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table2Wave_of_le_six i j hj 1 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [table2Ref]
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table2Wave_of_le_six i j hj 2 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [table2Ref]
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table2Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table2Ref]
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table2Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table2Ref]
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table2Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table2Ref]
  · refine ⟨by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table2Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table2Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [table2Ref]

/-- Complete verification of all entries in Table 3 (`t = -1, ..., 6`, `j = 0, 1, 2, 3`,
`i = 0, 1, 2`), exhibiting dispersion-free single-cycle reflection `-1/3` and transmission `2/3`
with complete vanishing at `t = 6` under the matching mass `m = 1/2`. -/
theorem table3Wave_entries :
    (∀ (i : Fin 3) (j : ℕ), j ≤ 3 → table3Wave.uEdge i j (-1) = 0) ∧
    (table3Wave.uEdge 0 0 0 = 1 ∧ table3Wave.uEdge 0 1 0 = 0 ∧ table3Wave.uEdge 0 2 0 = 0 ∧
      table3Wave.uEdge 0 3 0 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table3Wave.uEdge i j 0 = 0) ∧
    (table3Wave.uEdge 0 0 1 = 0 ∧ table3Wave.uEdge 0 1 1 = 1 ∧ table3Wave.uEdge 0 2 1 = 0 ∧
      table3Wave.uEdge 0 3 1 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table3Wave.uEdge i j 1 = 0) ∧
    (table3Wave.uEdge 0 0 2 = 0 ∧ table3Wave.uEdge 0 1 2 = 0 ∧ table3Wave.uEdge 0 2 2 = 1 ∧
      table3Wave.uEdge 0 3 2 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ j : ℕ, j ≤ 3 → table3Wave.uEdge i j 2 = 0) ∧
    (table3Wave.uEdge 0 0 3 = 0 ∧ table3Wave.uEdge 0 1 3 = 0 ∧ table3Wave.uEdge 0 2 3 = 0 ∧
      table3Wave.uEdge 0 3 3 = 2 / 3 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table3Wave.uEdge i 3 3 = 2 / 3 ∧ table3Wave.uEdge i 2 3 = 0 ∧
        table3Wave.uEdge i 1 3 = 0 ∧ table3Wave.uEdge i 0 3 = 0) ∧
    (table3Wave.uEdge 0 0 4 = 0 ∧ table3Wave.uEdge 0 1 4 = 0 ∧
      table3Wave.uEdge 0 2 4 = -1 / 3 ∧ table3Wave.uEdge 0 3 4 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table3Wave.uEdge i 3 4 = 0 ∧ table3Wave.uEdge i 2 4 = 2 / 3 ∧
        table3Wave.uEdge i 1 4 = 0 ∧ table3Wave.uEdge i 0 4 = 0) ∧
    (table3Wave.uEdge 0 0 5 = 0 ∧ table3Wave.uEdge 0 1 5 = -1 / 3 ∧
      table3Wave.uEdge 0 2 5 = 0 ∧ table3Wave.uEdge 0 3 5 = 0 ∧
      ∀ i : Fin 3, i ≠ 0 →
        table3Wave.uEdge i 3 5 = 0 ∧ table3Wave.uEdge i 2 5 = 0 ∧
        table3Wave.uEdge i 1 5 = 2 / 3 ∧ table3Wave.uEdge i 0 5 = 0) ∧
    (∀ (i : Fin 3) (j : ℕ), j ≤ 3 → table3Wave.uEdge i j 6 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hj; rw [table3Wave_of_le_six i j hj (-1) (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> rfl
  · refine ⟨by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table3Wave_of_le_six i j hj 0 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [star3Ref]
  · refine ⟨by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table3Wave_of_le_six i j hj 1 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [star3Ref]
  · refine ⟨by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi j hj; rw [table3Wave_of_le_six i j hj 2 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> simp_all [star3Ref]
  · refine ⟨by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table3Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [star3Ref]
  · refine ⟨by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table3Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [star3Ref]
  · refine ⟨by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl,
      by rw [table3Wave_of_le_six _ _ (by omega) _ (by omega) (by omega)]; rfl, ?_⟩
    intro i hi; repeat' rw [table3Wave_of_le_six i _ (by omega) _ (by omega) (by omega)]
    fin_cases i <;> simp_all [star3Ref]
  · intro i j hj; rw [table3Wave_of_le_six i j hj 6 (by omega) (by omega)]
    fin_cases i <;> interval_cases j <;> rfl

end DiscreteThreeStarTables

section GeneralDiscreteStarScattering

/-- Discrete single-cycle incoming/reflected/transmitted pulse profile on a $k$-star graph with
`N` subdivisions per edge:
- on edge `0`: incoming unit pulse at `t = j` (`0 ≤ t ≤ N`) superposed with reflected pulse
  $-(k - 2) / k$ at `t = 2 * N - j` (`N ≤ t ≤ 2 * N`),
- on edge `i` (`i.1 ≠ 0`): transmitted pulse $2 / k$ at `t = 2 * N - j` (`N ≤ t ≤ 2 * N`),
- `0` elsewhere. -/
noncomputable def discreteStarPulseWave (k N : ℕ) (i : Fin k) (j : ℕ) (t : ℤ) : ℝ :=
  if i.1 = 0 then
    (if j ≤ N ∧ t = (j : ℤ) then (1 : ℝ) else 0) +
      (if j ≤ N ∧ t = 2 * (N : ℤ) - (j : ℤ) then -((k : ℝ) - 2) / (k : ℝ) else 0)
  else
    if j ≤ N ∧ t = 2 * (N : ℤ) - (j : ℤ) then 2 / (k : ℝ) else 0

/-- Bundled `DiscreteGraphWaveField` on `starMetricGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one)`
with uniform edge subdivisions `N` and edge displacement `discreteStarPulseWave k N`. -/
noncomputable def discreteStarPulseField (k N : ℕ) :
    DiscreteGraphWaveField (starMetricGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one)) (fun _ ↦ N) where
  uEdge := discreteStarPulseWave k N
  uVert v t :=
    if v = Fin.last k then
      if t = (N : ℤ) then 2 / (k : ℝ) else 0
    else if v = 0 then
      (if t = 0 then 1 else 0) + (if t = 2 * (N : ℤ) then -((k : ℝ) - 2) / (k : ℝ) else 0)
    else
      if t = 2 * (N : ℤ) then 2 / (k : ℝ) else 0

/-- Definitional unfolding of `discreteStarPulseField`. -/
lemma discreteStarPulseField_def (k N : ℕ) :
    discreteStarPulseField k N =
      ⟨discreteStarPulseWave k N, fun v t ↦
        if v = Fin.last k then
          if t = (N : ℤ) then 2 / (k : ℝ) else 0
        else if v = 0 then
          (if t = 0 then 1 else 0) + (if t = 2 * (N : ℤ) then -((k : ℝ) - 2) / (k : ℝ) else 0)
        else
          if t = 2 * (N : ℤ) then 2 / (k : ℝ) else 0⟩ := rfl

private lemma right_pulse_wave_eq (j : ℕ) (hj : 1 ≤ j) (t : ℤ) :
    (if t + 1 = (j : ℤ) then (1 : ℝ) else 0) + (if t - 1 = (j : ℤ) then 1 else 0) -
      (if t = ((j + 1 : ℕ) : ℤ) then 1 else 0) -
      (if t = ((j - 1 : ℕ) : ℤ) then 1 else 0) = 0 := by
  have hj1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := Nat.cast_succ j
  have hj2 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := Int.ofNat_sub hj
  rw [hj1, hj2]
  have h1 : (t + 1 = (j : ℤ)) ↔ (t = (j : ℤ) - 1) := by omega
  have h2 : (t - 1 = (j : ℤ)) ↔ (t = (j : ℤ) + 1) := by omega
  simp only [h1, h2]
  ring

private lemma left_pulse_wave_eq (N j : ℕ) (hj : 1 ≤ j) (t : ℤ) :
    (if t + 1 = 2 * (N : ℤ) - (j : ℤ) then (1 : ℝ) else 0) +
      (if t - 1 = 2 * (N : ℤ) - (j : ℤ) then 1 else 0) -
      (if t = 2 * (N : ℤ) - ((j + 1 : ℕ) : ℤ) then 1 else 0) -
      (if t = 2 * (N : ℤ) - ((j - 1 : ℕ) : ℤ) then 1 else 0) = 0 := by
  have hj1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := Nat.cast_succ j
  have hj2 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := Int.ofNat_sub hj
  rw [hj1, hj2]
  have h1 : (t + 1 = 2 * (N : ℤ) - (j : ℤ)) ↔ (t = 2 * (N : ℤ) - ((j : ℤ) + 1)) := by omega
  have h2 : (t - 1 = 2 * (N : ℤ) - (j : ℤ)) ↔ (t = 2 * (N : ℤ) - ((j : ℤ) - 1)) := by omega
  simp only [h1, h2]
  ring

/-- For every `2 ≤ k` and `2 ≤ N`, `discreteStarPulseField k N` solves `IsDiscreteGraphWaveSolution`
on `starMetricGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one)` under the matching Kirchhoff condition
(`m v = (k - 2) / 2`) for all `0 ≤ t < 2 * N` with boundary impulse `u^0_{0,0} = 1` and
`u^i_{0,t} = 0` otherwise (`1 ≤ t < 2 * N` or `i.1 ≠ 0` at `t = 0`), establishing dispersion-free
transmission `2 / k` and reflection `-(k - 2) / k`. -/
theorem discreteStarPulseWave_isSolution {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) :
    let G := starMetricGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    let Γ : Set (Fin (k + 1)) := {v | v ≠ Fin.last k}
    let f : Fin (k + 1) → ℤ → ℝ := fun v t ↦
      if t < 2 * (N : ℤ) then 0
      else if v = 0 then if t = 2 * (N : ℤ) then -((k : ℝ) - 2) / (k : ℝ) else 0
      else if t = 2 * (N : ℤ) then 2 / (k : ℝ) else 0
    IsDiscreteGraphWaveSolution G (fun _ ↦ N) Γ f (discreteStarPulseField k N) ∧
    (discreteStarPulseWave k N ⟨0, by omega⟩ 0 0 = 1 ∧
      ∀ i : Fin k, i.1 ≠ 0 → discreteStarPulseWave k N i 0 0 = 0) ∧
    (∀ (i : Fin k) (t : ℤ), 1 ≤ t → t < 2 * (N : ℤ) → discreteStarPulseWave k N i 0 t = 0) ∧
    (∀ (j : ℕ) (t : ℤ), j ≤ N → t < (N : ℤ) →
      discreteStarPulseWave k N ⟨0, by omega⟩ j t = if t = (j : ℤ) then 1 else 0) ∧
    (∀ (j : ℕ) (t : ℤ), j < N → (N : ℤ) < t →
      discreteStarPulseWave k N ⟨0, by omega⟩ j t =
        if t = 2 * (N : ℤ) - (j : ℤ) then -((k : ℝ) - 2) / (k : ℝ) else 0) ∧
    (∀ (i : Fin k) (j : ℕ) (t : ℤ), i.1 ≠ 0 → j ≤ N →
      discreteStarPulseWave k N i j t =
        if t = 2 * (N : ℤ) - (j : ℤ) then 2 / (k : ℝ) else 0) := by
  dsimp only
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hj1 hj2 t _
    dsimp only at hj2
    have hle0 : j ≤ N := by omega
    have hle1 : j + 1 ≤ N := by omega
    have hle2 : j - 1 ≤ N := by omega
    by_cases hi : i.1 = 0
    · simp only [discreteStarPulseField, discreteStarPulseWave, hi, ↓reduceIte,
        hle0, hle1, hle2, true_and]
      have hr := right_pulse_wave_eq j hj1 t
      have hl := left_pulse_wave_eq N j hj1 t
      set c : ℝ := -((k : ℝ) - 2) / (k : ℝ)
      have hmul :
          (if t + 1 = 2 * (N : ℤ) - (j : ℤ) then c else 0) +
            (if t - 1 = 2 * (N : ℤ) - (j : ℤ) then c else 0) -
            (if t = 2 * (N : ℤ) - ((j + 1 : ℕ) : ℤ) then c else 0) -
            (if t = 2 * (N : ℤ) - ((j - 1 : ℕ) : ℤ) then c else 0) = 0 := by
        have h' : ∀ P : Prop, [Decidable P] → (if P then c else 0) =
            c * (if P then (1 : ℝ) else 0) := fun P _ ↦ by split_ifs <;> ring
        simp only [h']
        linear_combination c * hl
      linear_combination hr + hmul
    · simp only [discreteStarPulseField, discreteStarPulseWave, hi, ↓reduceIte,
        hle0, hle1, hle2, true_and]
      have hl := left_pulse_wave_eq N j hj1 t
      set c : ℝ := 2 / (k : ℝ)
      have h' : ∀ P : Prop, [Decidable P] → (if P then c else 0) =
          c * (if P then (1 : ℝ) else 0) := fun P _ ↦ by split_ifs <;> ring
      simp only [h']
      linear_combination c * hl
  · rw [isDiscreteVertexContinuous_iff_endpoints]
    intro i t
    have hzero_iff : (i.castSucc = (0 : Fin (k + 1))) ↔ i.1 = 0 := by
      simp [Fin.ext_iff]
    have h0_ne_last : (0 : Fin (k + 1)) ≠ Fin.last k := by
      simp [Fin.ext_iff]; omega
    have hcast_ne_last : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
    refine ⟨?_, ?_⟩
    · by_cases hi : i.1 = 0
      · have hv0 : i.castSucc = (0 : Fin (k + 1)) := hzero_iff.mpr hi
        simp only [discreteStarPulseField, discreteStarPulseWave, starMetricGraph_src,
          hi, hv0, h0_ne_last, ↓reduceIte, zero_le, Nat.cast_zero, sub_zero, true_and]
      · have hv0 : i.castSucc ≠ (0 : Fin (k + 1)) := mt hzero_iff.mp hi
        simp only [discreteStarPulseField, discreteStarPulseWave, starMetricGraph_src,
          hi, hv0, hcast_ne_last, ↓reduceIte, zero_le, Nat.cast_zero, sub_zero, true_and]
    · by_cases hi : i.1 = 0
      · simp only [discreteStarPulseField, discreteStarPulseWave, starMetricGraph_tgt,
          hi, ↓reduceIte, le_rfl, true_and]
        have h2N : (2 * (N : ℤ) - (N : ℤ)) = (N : ℤ) := by ring
        rw [h2N]
        by_cases ht : t = (N : ℤ)
        · subst ht; simp only [↓reduceIte]; field_simp; ring
        · simp [ht]
      · simp only [discreteStarPulseField, discreteStarPulseWave, starMetricGraph_tgt,
          hi, ↓reduceIte, le_rfl, true_and]
        have h2N : (2 * (N : ℤ) - (N : ℤ)) = (N : ℤ) := by ring
        rw [h2N]
  · intro v hv t ht
    have hvne : v ≠ Fin.last k := hv
    have ht0 : t ≠ 0 := by omega
    by_cases hlt : t < 2 * (N : ℤ)
    · have ht2N : t ≠ 2 * (N : ℤ) := by omega
      simp [discreteStarPulseField, hvne, hlt, ht0, ht2N]
    · simp [discreteStarPulseField, hvne, hlt, ht0]
  · intro i j hj1 hj2
    dsimp only at hj2
    have hle : j ≤ N := by omega
    have hne0 : (0 : ℤ) ≠ (j : ℤ) := by omega
    have hne1 : (-1 : ℤ) ≠ (j : ℤ) := by omega
    have hne2 : (0 : ℤ) ≠ 2 * (N : ℤ) - (j : ℤ) := by omega
    have hne3 : (-1 : ℤ) ≠ 2 * (N : ℤ) - (j : ℤ) := by omega
    by_cases hi : i.1 = 0
    · simp [discreteStarPulseField, discreteStarPulseWave, hi, hle, hne0, hne1, hne2, hne3]
    · simp [discreteStarPulseField, discreteStarPulseWave, hi, hle, hne2, hne3]
  · intro v hv
    have hvlast : v = Fin.last k := by by_contra hne; exact hv hne
    subst hvlast
    have hN0' : (0 : ℤ) ≠ (N : ℤ) := by omega
    have hN1' : (-1 : ℤ) ≠ (N : ℤ) := by omega
    simp [discreteStarPulseField, hN0', hN1']
  · intro v hv t _
    have hvlast : v = Fin.last k := by by_contra hne; exact hv hne
    subst hvlast
    set G := starMetricGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    have hdeg : (G.vertexDegree (Fin.last k) : ℝ) = (k : ℝ) := by
      exact_mod_cast starMetricGraph_vertexDegree_center k (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    have hsum : ∑ η : G.IncidHalfEdge (Fin.last k),
        (discreteStarPulseField k N).uEdge (halfEdge η) (neighborIdx (fun _ ↦ N) η) t =
        ∑ i : Fin k, discreteStarPulseWave k N i (N - 1) t := by
      rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum (Fin.last k)).symm]
      simp only [Fintype.sum_sum_type]
      have hout : IsEmpty { i : Fin k // G.src i = Fin.last k } :=
        ⟨fun i ↦ Fin.castSucc_ne_last i.1 i.2⟩
      have hray : IsEmpty { r : Empty // G.rayOrigin r = Fin.last k } :=
        ⟨fun r ↦ nomatch r.1⟩
      rw [Finset.sum_eq_zero (fun e _ ↦ hout.elim e),
        Finset.sum_eq_zero (fun r _ ↦ hray.elim r), zero_add, add_zero]
      simp only [MetricGraph.incidHalfEdgeEquivSum_symm_inr_inl, halfEdge_inEdge,
        neighborIdx_inEdge]
      exact Finset.sum_nbij' (fun i ↦ i.1) (fun i ↦ ⟨i, rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hdeg, hsum]
    let e₀ : Fin k := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
    have hle : N - 1 ≤ N := Nat.sub_le N 1
    have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub (by omega : 1 ≤ N)
    have he0 : discreteStarPulseWave k N e₀ (N - 1) t =
        (if t = (N : ℤ) - 1 then (1 : ℝ) else 0) +
          (if t = (N : ℤ) + 1 then -((k : ℝ) - 2) / (k : ℝ) else 0) := by
      simp only [discreteStarPulseWave, e₀, ↓reduceIte, hle, true_and, hcast]
      have h2N : 2 * (N : ℤ) - ((N : ℤ) - 1) = (N : ℤ) + 1 := by ring
      rw [h2N]
    have hrest : ∀ i ∈ Finset.univ.erase e₀,
        discreteStarPulseWave k N i (N - 1) t =
          if t = (N : ℤ) + 1 then 2 / (k : ℝ) else 0 := by
      intro i hi
      have hine : i.1 ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
      simp only [discreteStarPulseWave, hine, ↓reduceIte, hle, true_and, hcast]
      have h2N : 2 * (N : ℤ) - ((N : ℤ) - 1) = (N : ℤ) + 1 := by ring
      rw [h2N]
    rw [he0, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    simp only [discreteStarPulseField, ↓reduceIte]
    by_cases ht1 : t = (N : ℤ) - 1
    · subst ht1
      have hne1 : (N : ℤ) - 1 + 1 = (N : ℤ) := by ring
      have hne2 : (N : ℤ) - 1 - 1 ≠ (N : ℤ) := by omega
      have hne3 : (N : ℤ) - 1 ≠ (N : ℤ) + 1 := by omega
      simp only [hne1, hne2, hne3, ↓reduceIte]
      field_simp; ring
    · by_cases ht2 : t = (N : ℤ) + 1
      · subst ht2
        have hne1 : (N : ℤ) + 1 + 1 ≠ (N : ℤ) := by omega
        have hne2 : (N : ℤ) + 1 - 1 = (N : ℤ) := by ring
        have hne3 : (N : ℤ) + 1 ≠ (N : ℤ) - 1 := by omega
        simp only [hne1, hne2, hne3, ↓reduceIte]
        field_simp; ring
      · have hne1 : t + 1 ≠ (N : ℤ) := by omega
        have hne2 : t - 1 ≠ (N : ℤ) := by omega
        simp [ht1, ht2, hne1, hne2]
  · simp [discreteStarPulseWave, hN0]
  · intro i hi
    have hne : (0 : ℤ) ≠ 2 * (N : ℤ) := by omega
    simp [discreteStarPulseWave, hi, hne]
  · intro i t ht1 ht2
    have ht0 : t ≠ 0 := by omega
    have ht2N : t ≠ 2 * (N : ℤ) := by omega
    by_cases hi : i.1 = 0
    · simp [discreteStarPulseWave, hi, ht0, ht2N]
    · simp [discreteStarPulseWave, hi, ht2N]
  · intro j t hj ht
    have hne : t ≠ 2 * (N : ℤ) - (j : ℤ) := by omega
    simp [discreteStarPulseWave, hj, hne]
  · intro j t hj ht
    have hne : t ≠ (j : ℤ) := by omega
    have hjle : j ≤ N := by omega
    simp [discreteStarPulseWave, hjle, hne]
  · intro i j t hi hj
    simp [discreteStarPulseWave, hi, hj]

end GeneralDiscreteStarScattering

end Papers.arxiv_2210_09274
