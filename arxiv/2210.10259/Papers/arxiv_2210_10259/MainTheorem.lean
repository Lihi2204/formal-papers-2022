module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2210_10259.CyclicDecomposition
public import Papers.arxiv_2210_10259.LowerBoundExample
public import Papers.arxiv_2210_10259.NumericBounds

import PaperLib.Combinatorics.Digraph.Eulerian
import Papers.arxiv_2210_10259.LexDecomposition
import Papers.arxiv_2210_10259.SubgraphExpansion

/-!
# Main Dipath-Decomposition and Hamilton-Power Theorems for Eulerian Digraphs

This module completes the proof of the main results of Colón and Urschel (`arXiv:2210.10259`):

1. **Connected Eulerian equivalence (`exists_closed_isEulerianTrail_iff_isBalanced_of_connected`)**
   and **asymptotic exponent representation (`colonUrschelExponentError`,
   `tendsto_colonUrschelExponentError`, `colonUrschelFactor_eq_logb_rpow`)** expressing
   `colonUrschelFactor n = (log_2 n)^(log_{3/2} 2 + o(1)) ≤ (1 / 2) (log_2 n)^2`.
2. **Main cyclic dipath decomposition theorem (`exists_cyclicDipathDecomposition_colonUrschel`,
   `exists_cyclicDipathDecomposition_half_sqrt_logb_sq`)**: every minimally Eulerian digraph `D`
   on `n = Fintype.card V > 1` vertices admits an ordering `v_0, ..., v_{n-1}` of `V` and an
   arc-disjoint cyclic decomposition into simple `v_i → v_{i+1}` dipaths of length at most
   `⌈colonUrschelFactor n * √n⌉ ≤ ⌈(1 / 2) * √n * (log_2 n)^2⌉` (and at most
   `0.46 * (log_2 n)^1.9995 * √n` for `n ≥ 6388`), achieved by every lexicographically minimal
   cyclic dipath decomposition.
3. **Main Hamilton-power theorem (`hasDirectedHamiltonCycle_powerGraph_colonUrschel`,
   `hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`,
   `hasDirectedHamiltonCycle_powerGraph_of_exists_isEulerianTrail`)**: for every connected
   Eulerian digraph `D` on `n = Fintype.card V > 1` vertices, the `⌈(1 / 2) * √n * (log_2 n)^2⌉`-th
   power (and already the `⌈colonUrschelFactor n * √n⌉`-th power) contains a directed Hamilton
   cycle.
4. **Degenerate `n = 1` boundary counterexample (`not_hasDirectedHamiltonCycle_powerGraph_fin1`)**
   and **non-trivial intended-domain witnesses (`exampleDigraph_fin4_main_witness`,
   `top_loopless_fin4_main_witness`)**.

## Main declarations

- `exists_closed_isEulerianTrail_iff_isBalanced_of_connected`
- `colonUrschelExponentError`, `colonUrschelExponentError_def`,
  `tendsto_colonUrschelExponentError`, `colonUrschelFactor_eq_logb_rpow`
- `CyclicDipathDecomposition.length_le_colonUrschel_of_isLexMinimal_of_ge`,
  `CyclicDipathDecomposition.length_le_pt46_of_isLexMinimal_of_ge`,
  `CyclicDipathDecomposition.length_le_ceil_colonUrschel_of_isLexMinimal`
- `exists_cyclicDipathDecomposition_colonUrschel`,
  `exists_cyclicDipathDecomposition_half_sqrt_logb_sq`
- `hasDirectedHamiltonCycle_powerGraph_colonUrschel`,
  `hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`,
  `hasDirectedHamiltonCycle_powerGraph_of_exists_isEulerianTrail`
- `not_hasDirectedHamiltonCycle_powerGraph_fin1`,
  `exampleDigraph_fin4_main_witness`, `top_loopless_fin4_main_witness`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  - Section 1.1 (connected Eulerian degree characterization, line 107):
    `exists_closed_isEulerianTrail_iff_isBalanced_of_connected`.
  -  (lines 147–191): `colonUrschelExponentError`,
    `tendsto_colonUrschelExponentError`, `colonUrschelFactor_eq_logb_rpow`,
    `CyclicDipathDecomposition.length_le_colonUrschel_of_isLexMinimal_of_ge`,
    `CyclicDipathDecomposition.length_le_pt46_of_isLexMinimal_of_ge`,
    `CyclicDipathDecomposition.length_le_ceil_colonUrschel_of_isLexMinimal`,
    `exists_cyclicDipathDecomposition_colonUrschel`,
    `exists_cyclicDipathDecomposition_half_sqrt_logb_sq`.
  -  (lines 99–100): `hasDirectedHamiltonCycle_powerGraph_colonUrschel`,
    `hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`,
    `hasDirectedHamiltonCycle_powerGraph_of_exists_isEulerianTrail`.

## Formalization Notes

-  (`main.tex`, lines 99–100; see also line 153) states Hamiltonicity of the
  `⌈(1 / 2) √n log_2^2 n⌉`-th power for any `n`-vertex connected Eulerian digraph without writing
  the boundary condition `n > 1` that is stated explicitly in  (line 148).
  On `n = 1`, `(⊥ : Digraph (Fin 1))` is loopless, connected, balanced, and minimally Eulerian with
  a closed Eulerian trail, yet every loopless power has zero arcs and no spanning directed cycle
  (`not_hasDirectedHamiltonCycle_powerGraph_fin1`); see `README.md#formalization-notes`. All
  results in this module are proved under standard Lean axioms.
-/

public section

open Filter Finset Function Topology

namespace Papers.arxiv_2210_10259

section EulerianAndAsymptotics

/-- On any finite weakly connected digraph `D`, existence of a closed Eulerian trail is equivalent
to degree balance (`∀ v, d⁻(v) = d⁺(v)`). -/
theorem exists_closed_isEulerianTrail_iff_isBalanced_of_connected {V : Type*} [Fintype V]
    {D : Digraph V} (hconn : D.toSimpleGraphInclusive.Connected) :
    (∃ (v : V) (p : TauCeti.ArrowWalk D.AdjHom v v), D.IsEulerianTrail p) ↔ D.IsBalanced := by
  refine ⟨fun ⟨v, p, hp⟩ ↦ ((Digraph.exists_closed_isEulerianTrail_iff D v).mp ⟨p, hp⟩).1,
    fun hbal ↦ ?_⟩
  obtain ⟨v⟩ := hconn.nonempty
  exact ⟨v, (Digraph.exists_closed_isEulerianTrail_iff D v).mpr
    ⟨hbal, fun u _ ↦ hconn.preconnected v u⟩⟩

/-- The `o(1)` exponent remainder `ε(n) = log(f(n)) / log(log_2 n) - log_{3/2} 2` in
`f(n) = (log_2 n)^(log_{3/2} 2 + ε(n))`. -/
noncomputable def colonUrschelExponentError (n : ℕ) : ℝ :=
  Real.log (colonUrschelFactor n) / Real.log (Real.logb 2 n) - Real.logb (3 / 2) 2

/-- Definitional unfolding of `colonUrschelExponentError`. -/
lemma colonUrschelExponentError_def (n : ℕ) :
    colonUrschelExponentError n =
      Real.log (colonUrschelFactor n) / Real.log (Real.logb 2 n) - Real.logb (3 / 2) 2 := by
  rfl

/-- `colonUrschelExponentError n → 0` as `n → ∞`. -/
theorem tendsto_colonUrschelExponentError :
    Tendsto colonUrschelExponentError atTop (nhds 0) := by
  rw [funext colonUrschelExponentError_def, ← sub_self (Real.logb (3 / 2) 2)]
  exact tendsto_log_colonUrschelFactor_div_log_logb.sub_const (Real.logb (3 / 2) 2)

/-- Exact asymptotic representation `colonUrschelFactor n = (log_2 n)^(log_{3/2} 2 + ε(n))` for all
`n ≥ 3`, where `ε = colonUrschelExponentError` tends to `0` at infinity. -/
theorem colonUrschelFactor_eq_logb_rpow {n : ℕ} (hn : 3 ≤ n) :
    colonUrschelFactor n =
      (Real.logb 2 n) ^ (Real.logb (3 / 2) 2 + colonUrschelExponentError n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_gt_one : 1 < Real.logb 2 n := by
    rw [Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  have hlogb_pos : 0 < Real.logb 2 n := zero_lt_one.trans hlogb_gt_one
  have hlog_logb_ne : Real.log (Real.logb 2 n) ≠ 0 := (Real.log_pos hlogb_gt_one).ne'
  have hc_pos : 0 < colonUrschelFactor n := colonUrschelFactor_pos (by omega)
  have hexp : Real.logb (3 / 2) 2 + colonUrschelExponentError n =
      Real.log (colonUrschelFactor n) / Real.log (Real.logb 2 n) := by
    rw [colonUrschelExponentError_def]
    ring
  rw [hexp, Real.rpow_def_of_pos hlogb_pos, mul_div_cancel₀ _ hlog_logb_ne, Real.exp_log hc_pos]

end EulerianAndAsymptotics

section MainDecomposition

namespace CyclicDipathDecomposition

/-- In the asymptotic regime `6388 ≤ Fintype.card V`, every path of a lexicographically minimal
cyclic dipath decomposition of a minimally Eulerian digraph `D` has length bounded above by
`colonUrschelFactor (Fintype.card V) * √(Fintype.card V)`. -/
theorem length_le_colonUrschel_of_isLexMinimal_of_ge {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn6388 : 6388 ≤ Fintype.card V)
    {d : CyclicDipathDecomposition D} (hlex : d.IsLexMinimal) (j : Fin (Fintype.card V)) :
    ((d.path j).length : ℝ) ≤
      colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V) := by
  classical
  let n := Fintype.card V
  have hn1 : 1 < n := by omega
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let m0 : ℝ := ((d.path j).length : ℝ)
  let α : ℝ := m0 / Real.sqrt n
  have hm0 : m0 = α * Real.sqrt n := (div_mul_cancel₀ m0 hsq_pos.ne').symm
  have hα_gt : colonUrschelFactor n < α := (lt_div_iff₀ hsq_pos).mpr hgt
  have hα_lo : (1 / 4 : ℝ) * (Real.logb 2 n) ^ (Real.logb (3 / 2) 2) ≤ α :=
    (quarter_rpow_le_colonUrschelFactor hn6388).trans hα_gt.le
  have hm0_1500 : 1500 ≤ m0 := hm0 ▸ mul_sqrt_ge_1500_of_ge hn6388 hα_lo
  have hm0_pos : 0 < m0 := by linarith
  have hm0_nn : 0 ≤ m0 := hm0_pos.le
  let I : ℕ → Finset (Fin n) := levelIndices d j m0
  let seq : ℕ → ℝ := fun l ↦ (#(verticesOfIndices d (I l)) : ℝ)
  have hseq0 : seq 0 = m0 + 1 := by
    dsimp only [seq, I, m0]
    rw [levelIndices_zero, card_verticesOfIndices_singleton]
    push_cast
    rfl
  have h0 : m0 < seq 0 := by linarith
  have hseq_mono : ∀ l : ℕ, seq l ≤ seq (l + 1) := fun l ↦
    Nat.cast_le.mpr (Finset.card_le_card
      (verticesOfIndices_mono d (levelIndices_subset_succ d hm0_nn le_rfl l)))
  have hseq_1500 : ∀ l : ℕ, 1500 ≤ seq l := by
    intro l
    induction l with
    | zero => linarith
    | succ l ih => exact ih.trans (hseq_mono l)
  have hseq_le_n : ∀ l : ℕ, seq l ≤ n := fun l ↦
    Nat.cast_le.mpr (card_verticesOfIndices_le_card d (I l))
  let l0 : ℕ := Nat.ceil (Real.logb (3 / 2) ((3 / 11 : ℝ) * Real.logb 2 n))
  obtain ⟨hl0_le, hn_lt_unroll⟩ := contradiction_of_colonUrschelFactor_lt hn6388 hα_gt
  have hstep : ∀ l : ℕ, l < l0 →
      (seq l * m0 / (5 * (2 : ℝ) ^ (l + 1))) ^ (2 / 3 : ℝ) ≤ seq (l + 1) := by
    intro l hl
    have hl1_le : ((l + 1 : ℕ) : ℝ) ≤ Real.logb 2 (25 * α) := by
      have hl_nat : l + 1 ≤ l0 := by omega
      exact (Nat.cast_le.mpr hl_nat).trans hl0_le
    have hk_ge : seq l / 2 ≤ (#(I (l + 1)) : ℝ) := by
      refine half_card_vertices_le_card_levelIndices_succ d j m0 l fun u hu ↦ ?_
      obtain ⟨i, hi, hu_vert⟩ := (mem_verticesOfIndices d (I l)).mp hu
      have hlen_i : m0 / (2 : ℝ) ^ l ≤ ((d.path i).length : ℝ) :=
        mem_levelIndices_length_ge d le_rfl hi
      obtain ⟨r, hrend, hrlen⟩ :=
        d.exists_incident_ge_half_of_isLexMinimal hD hn1 hlex hu_vert hlen_i
      refine ⟨r, hrend, ?_⟩
      rwa [div_div, ← pow_succ] at hrlen
    have hk_ineq : (#(I (l + 1)) : ℝ) * m0 / (2 : ℝ) ^ (l + 1) ≤
        Real.sqrt (2 * (#(I (l + 1)) : ℝ)) * seq (l + 1) +
          Real.sqrt (2 * (seq (l + 1) - 1)) * seq (l + 1) + (seq (l + 1) - 1) :=
      levelIndices_mul_div_two_pow_le hD d hm0_nn le_rfl (l + 1)
    exact recursion_step_lower_bound hn6388 hm0 hα_lo (by linarith [hseq_1500 l])
      (hseq_mono l) (hseq_le_n (l + 1)) (hseq_1500 l) hl1_le hk_ge hk_ineq
  have hunroll := recursion_unroll_lower_bound hm0_pos seq h0 hstep
  have hlt_seq : (n : ℝ) < seq l0 := by
    have hn_lt' : (n : ℝ) <
        (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ l0) * m0 ^ (2 - (2 / 3 : ℝ) ^ l0) /
          (2 : ℝ) ^ (2 * l0) := by
      have h' : (n : ℝ) <
          (16 / 25 : ℝ) ^ (1 - (2 / 3 : ℝ) ^ l0) *
            (α * Real.sqrt n) ^ (2 - (2 / 3 : ℝ) ^ l0) / (2 : ℝ) ^ (2 * l0) := hn_lt_unroll
      rwa [← hm0] at h'
    exact hn_lt'.trans hunroll
  linarith [hseq_le_n l0]

/-- Explicit numeric form in the regime `6388 ≤ Fintype.card V`: every path of a lexicographically
minimal cyclic dipath decomposition has length at most `0.46 * (log_2 n)^1.9995 * √n`. -/
theorem length_le_pt46_of_isLexMinimal_of_ge {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn6388 : 6388 ≤ Fintype.card V)
    {d : CyclicDipathDecomposition D} (hlex : d.IsLexMinimal) (j : Fin (Fintype.card V)) :
    ((d.path j).length : ℝ) ≤
      (0.46 : ℝ) * (Real.logb 2 (Fintype.card V)) ^ (1.9995 : ℝ) *
        Real.sqrt (Fintype.card V) :=
  (d.length_le_colonUrschel_of_isLexMinimal_of_ge hD hn6388 hlex j).trans
    (mul_le_mul_of_nonneg_right (colonUrschelFactor_le_pt46 hn6388) (Real.sqrt_nonneg _))

/-- For any minimally Eulerian digraph `D` on `n = Fintype.card V > 1` vertices, every path in a
lexicographically minimal cyclic dipath decomposition has length at most
`⌈colonUrschelFactor n * √n⌉`. -/
theorem length_le_ceil_colonUrschel_of_isLexMinimal {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V)
    {d : CyclicDipathDecomposition D} (hlex : d.IsLexMinimal) (i : Fin (Fintype.card V)) :
    (d.path i).length ≤
      Nat.ceil (colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V)) := by
  let n := Fintype.card V
  by_cases hsmall : n < 6388
  · have hlen : (d.path i).length ≤ n - 1 := d.length_le_card_sub_one i
    have hceil : n - 1 ≤ Nat.ceil ((1 / 2 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2) :=
      nat_sub_one_le_ceil_half_sqrt_logb_sq (by omega) (by omega)
    have hfac : colonUrschelFactor n * Real.sqrt n =
        (1 / 2 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2 := by
      rw [colonUrschelFactor_of_lt hsmall]
      ring
    exact hlen.trans (hfac ▸ hceil)
  · have hge : 6388 ≤ n := by omega
    exact Nat.cast_le.mp
      ((d.length_le_colonUrschel_of_isLexMinimal_of_ge hD hge hlex i).trans (Nat.le_ceil _))

end CyclicDipathDecomposition

/-- **Main cyclic dipath decomposition theorem**: every minimally Eulerian digraph `D` on
`n = Fintype.card V > 1` vertices admits a vertex ordering `v_0, ..., v_{n-1}` and an arc-disjoint
decomposition into simple `v_i → v_{i+1}` dipaths of length at most
`⌈colonUrschelFactor n * √n⌉`, where `colonUrschelFactor n = (log_2 n)^(log_{3/2} 2 + o(1)) ≤
(1 / 2) * (log_2 n)^2`. -/
theorem exists_cyclicDipathDecomposition_colonUrschel {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V) :
    ∃ d : CyclicDipathDecomposition D,
      ∀ i : Fin (Fintype.card V),
        (d.path i).length ≤
          Nat.ceil (colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V)) := by
  obtain ⟨d, hlex⟩ := exists_isLexMinimal_cyclicDipathDecomposition hD hn
  exact ⟨d, d.length_le_ceil_colonUrschel_of_isLexMinimal hD hn hlex⟩

/-- Explicit `(1 / 2) * √n * (log_2 n)^2` form of the cyclic dipath decomposition theorem for
minimally Eulerian digraphs on `n > 1` vertices. -/
theorem exists_cyclicDipathDecomposition_half_sqrt_logb_sq {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsMinimallyEulerian) (hn : 1 < Fintype.card V) :
    ∃ d : CyclicDipathDecomposition D,
      ∀ i : Fin (Fintype.card V),
        (d.path i).length ≤
          Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card V) *
            (Real.logb 2 (Fintype.card V)) ^ 2) := by
  obtain ⟨d, hd⟩ := exists_cyclicDipathDecomposition_colonUrschel hD hn
  have hceil_mono :
      Nat.ceil (colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V)) ≤
        Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card V) *
          (Real.logb 2 (Fintype.card V)) ^ 2) := by
    refine Nat.ceil_mono ?_
    calc
      colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V)
          ≤ ((1 / 2 : ℝ) * (Real.logb 2 (Fintype.card V)) ^ 2) * Real.sqrt (Fintype.card V) :=
            mul_le_mul_of_nonneg_right (colonUrschelFactor_le_half_sq (by omega))
              (Real.sqrt_nonneg _)
      _ = (1 / 2 : ℝ) * Real.sqrt (Fintype.card V) * (Real.logb 2 (Fintype.card V)) ^ 2 := by
            ring
  exact ⟨d, fun i ↦ (hd i).trans hceil_mono⟩

end MainDecomposition

section MainHamiltonPower

/-- Sharp `colonUrschelFactor` Hamilton-power theorem: for every connected balanced digraph `D` on
`n = Fintype.card V > 1` vertices, `D.powerGraph ⌈colonUrschelFactor n * √n⌉` contains a directed
Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_powerGraph_colonUrschel {V : Type*} [Fintype V]
    {D : Digraph V} (hn : 1 < Fintype.card V)
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced) :
    (D.powerGraph (Nat.ceil (colonUrschelFactor (Fintype.card V) *
      Real.sqrt (Fintype.card V)))).HasDirectedHamiltonCycle := by
  obtain ⟨H, hHD, hHmin⟩ := Digraph.exists_isMinimallyEulerian_le hconn hbal
  obtain ⟨d, hd⟩ := exists_cyclicDipathDecomposition_colonUrschel hHmin hn
  exact (d.hasDirectedHamiltonCycle_powerGraph hn hd).mono (Digraph.powerGraph_mono_left hHD _)

/-- **Main Hamilton-power theorem (degree-balance form)**: for every connected balanced digraph `D`
on `n = Fintype.card V > 1` vertices, the `⌈(1 / 2) * √n * (log_2 n)^2⌉`-th power of `D` contains a
directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq {V : Type*} [Fintype V]
    {D : Digraph V} (hn : 1 < Fintype.card V)
    (hconn : D.toSimpleGraphInclusive.Connected) (hbal : D.IsBalanced) :
    (D.powerGraph (Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card V) *
      (Real.logb 2 (Fintype.card V)) ^ 2))).HasDirectedHamiltonCycle := by
  have hham := hasDirectedHamiltonCycle_powerGraph_colonUrschel hn hconn hbal
  have hceil_mono :
      Nat.ceil (colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V)) ≤
        Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card V) *
          (Real.logb 2 (Fintype.card V)) ^ 2) := by
    refine Nat.ceil_mono ?_
    calc
      colonUrschelFactor (Fintype.card V) * Real.sqrt (Fintype.card V)
          ≤ ((1 / 2 : ℝ) * (Real.logb 2 (Fintype.card V)) ^ 2) * Real.sqrt (Fintype.card V) :=
            mul_le_mul_of_nonneg_right (colonUrschelFactor_le_half_sq (by omega))
              (Real.sqrt_nonneg _)
      _ = (1 / 2 : ℝ) * Real.sqrt (Fintype.card V) * (Real.logb 2 (Fintype.card V)) ^ 2 := by
            ring
  exact hham.mono (D.powerGraph_mono_right hceil_mono)

/-- **Main Hamilton-power theorem (Euler-circuit form)**: for every connected finite digraph `D` on
`n = Fintype.card V > 1` vertices admitting a closed Eulerian trail, the
`⌈(1 / 2) * √n * (log_2 n)^2⌉`-th power of `D` contains a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_powerGraph_of_exists_isEulerianTrail {V : Type*} [Fintype V]
    {D : Digraph V} (hn : 1 < Fintype.card V)
    (hconn : D.toSimpleGraphInclusive.Connected)
    (heul : ∃ (v : V) (p : TauCeti.ArrowWalk D.AdjHom v v), D.IsEulerianTrail p) :
    (D.powerGraph (Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card V) *
      (Real.logb 2 (Fintype.card V)) ^ 2))).HasDirectedHamiltonCycle :=
  hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq hn hconn
    ((exists_closed_isEulerianTrail_iff_isBalanced_of_connected hconn).mp heul)

end MainHamiltonPower

section CounterexampleAndWitnesses

/-- **Counterexample at `n = 1`**: the unique loopless digraph `(⊥ : Digraph (Fin 1))` on one
vertex is loopless, connected, balanced, admits a closed Eulerian trail, and is minimally Eulerian,
with `⌈(1 / 2) * √1 * (log_2 1)^2⌉ = 0`, yet `(⊥ : Digraph (Fin 1)).powerGraph k` contains no
directed Hamilton cycle for any `k : ℕ`. -/
theorem not_hasDirectedHamiltonCycle_powerGraph_fin1 :
    let D : Digraph (Fin 1) := ⊥
    D.IsLoopless ∧ D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
      (∃ p : TauCeti.ArrowWalk D.AdjHom 0 0, D.IsEulerianTrail p) ∧
      D.IsMinimallyEulerian ∧
      Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card (Fin 1)) *
        (Real.logb 2 (Fintype.card (Fin 1))) ^ 2) = 0 ∧
      ∀ k : ℕ, ¬ (D.powerGraph k).HasDirectedHamiltonCycle := by
  let D : Digraph (Fin 1) := ⊥
  have hloop : D.IsLoopless := fun _ h ↦ h
  have hconn : D.toSimpleGraphInclusive.Connected :=
    { preconnected := fun u v ↦ Subsingleton.elim u v ▸ .refl u
      nonempty := inferInstance }
  have hbal : D.IsBalanced := Digraph.isBalanced_bot
  have heul : ∃ p : TauCeti.ArrowWalk D.AdjHom 0 0, D.IsEulerianTrail p :=
    ⟨TauCeti.ArrowWalk.nil 0, Digraph.isEulerianTrail_nil_bot 0⟩
  have hmin : D.IsMinimallyEulerian :=
    ⟨hconn, hbal, fun _ hlt _ ↦ hlt.not_ge bot_le⟩
  have hceil : Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card (Fin 1)) *
      (Real.logb 2 (Fintype.card (Fin 1))) ^ 2) = 0 := by
    simp
  refine ⟨hloop, hconn, hbal, heul, hmin, hceil, fun k hham ↦ ?_⟩
  rw [Digraph.powerGraph_bot] at hham
  obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp hham
  exact hψ 0

/-- **Non-trivial intended-domain witness (`k = 4`, `n = 19`, `46` arcs)**: `exampleDigraph 4`
simultaneously satisfies all hypotheses of both `exists_cyclicDipathDecomposition_colonUrschel`
and `hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`, its `2`-nd power is not Hamiltonian,
and its `⌈(1 / 2) * √19 * (log_2 19)^2⌉`-th power is Hamiltonian. -/
theorem exampleDigraph_fin4_main_witness :
    let D := exampleDigraph 4
    let n := Fintype.card (ExampleVertex 4)
    n = 19 ∧ D.arcCount = 46 ∧ D.IsMinimallyEulerian ∧
      ¬ (D.powerGraph 2).HasDirectedHamiltonCycle ∧
      (∃ d : CyclicDipathDecomposition D,
        ∀ i : Fin n, (d.path i).length ≤ Nat.ceil (colonUrschelFactor n * Real.sqrt n)) ∧
      (D.powerGraph
        (Nat.ceil ((1 / 2 : ℝ) * Real.sqrt n * (Real.logb 2 n) ^ 2))).HasDirectedHamiltonCycle := by
  obtain ⟨hcard, harc, hmin, -, -, hnot2⟩ := exampleDigraph_fin4_witness
  have hn1 : 1 < Fintype.card (ExampleVertex 4) := by omega
  exact ⟨hcard, harc, hmin, hnot2,
    exists_cyclicDipathDecomposition_colonUrschel hmin hn1,
    hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq hn1 hmin.connected hmin.isBalanced⟩

/-- **Non-minimally-Eulerian witness (`Fin 4`, `12` arcs)**: `(⊤ : Digraph (Fin 4)).loopless` is
connected and balanced (yet not minimally Eulerian), and its `⌈(1 / 2) * √4 * (log_2 4)^2⌉`-th
power contains a directed Hamilton cycle via
`hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq`. -/
theorem top_loopless_fin4_main_witness :
    let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
    1 < Fintype.card (Fin 4) ∧ D.toSimpleGraphInclusive.Connected ∧ D.IsBalanced ∧
      ¬ D.IsMinimallyEulerian ∧
      (D.powerGraph (Nat.ceil ((1 / 2 : ℝ) * Real.sqrt (Fintype.card (Fin 4)) *
        (Real.logb 2 (Fintype.card (Fin 4))) ^ 2))).HasDirectedHamiltonCycle := by
  let D : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
  have hn1 : 1 < Fintype.card (Fin 4) := by decide
  have hconn : D.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · exact huv ▸ .refl u
    · exact SimpleGraph.Adj.reachable ⟨huv, .inl ⟨trivial, huv⟩⟩
  have hbal : D.IsBalanced := by
    intro v
    rw [Digraph.inDegree_def, Digraph.outDegree_def]
    congr 1
    ext w
    simp [D, ne_comm]
  have hnot_min : ¬ D.IsMinimallyEulerian := by
    intro hmin
    let C : List (Fin 4) := [0, 1, 2, 3]
    have hC : D.IsDirectedCycle C := by
      refine ⟨by decide, by decide, ?_, ?_⟩
      · simp [C, D]
      · simp [C, D]
    have hdel := (Digraph.isMinimallyEulerian_iff_forall_isDirectedCycle_not_connected.mp
      hmin).2.2 C hC
    apply hdel
    refine ⟨fun u v ↦ ?_⟩
    have h10 : (D \ Digraph.cycleDigraph C).toSimpleGraphInclusive.Adj 1 0 :=
      ⟨by decide, .inl ⟨by simp [D], by simp [C]⟩⟩
    have h21 : (D \ Digraph.cycleDigraph C).toSimpleGraphInclusive.Adj 2 1 :=
      ⟨by decide, .inl ⟨by simp [D], by simp [C]⟩⟩
    have h32 : (D \ Digraph.cycleDigraph C).toSimpleGraphInclusive.Adj 3 2 :=
      ⟨by decide, .inl ⟨by simp [D], by simp [C]⟩⟩
    fin_cases u <;> fin_cases v
    · exact .refl 0
    · exact h10.symm.reachable
    · exact h10.symm.reachable.trans h21.symm.reachable
    · exact (h10.symm.reachable.trans h21.symm.reachable).trans h32.symm.reachable
    · exact h10.reachable
    · exact .refl 1
    · exact h21.symm.reachable
    · exact h21.symm.reachable.trans h32.symm.reachable
    · exact h21.reachable.trans h10.reachable
    · exact h21.reachable
    · exact .refl 2
    · exact h32.symm.reachable
    · exact (h32.reachable.trans h21.reachable).trans h10.reachable
    · exact h32.reachable.trans h21.reachable
    · exact h32.reachable
    · exact .refl 3
  exact ⟨hn1, hconn, hbal, hnot_min,
    hasDirectedHamiltonCycle_powerGraph_half_sqrt_logb_sq hn1 hconn hbal⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2210_10259
