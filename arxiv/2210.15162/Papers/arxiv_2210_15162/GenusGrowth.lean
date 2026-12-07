module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v2),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2210_15162.Defs
public import Papers.arxiv_2210_15162.FaceCycles

import PaperLib.Combinatorics.RibbonGraph.RotationMap.Surgeries
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2210_15162.ShortCycles
import Papers.arxiv_2210_15162.Switching
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Asymptotic Genus Growth of Random Regular Graphs

This module proves the main asymptotic genus theorems for uniform random `d`-regular simple graphs
on `n` vertices (`d ≥ 2`):

1. **High-probability connectedness for `d ≥ 3`**: explicit `O(1 / n)` disconnection tail bound
   under `Papers.arxiv_2210_15162.uniformRegularMeasure`
   (`Papers.arxiv_2210_15162.uniformRegularMeasure_real_not_connected_le`) and high-probability
   connectedness (`Papers.arxiv_2210_15162.connected_withHighProbability`).
2. **Minimum-genus rotation systems and `F / E = o(1)` with high probability**: chosen optimal
   rotation system `Papers.arxiv_2210_15162.minGenusRotation` and face count
   `Papers.arxiv_2210_15162.minGenusFaceCount`, uniform high-probability vanishing of
   `(Papers.arxiv_2210_15162.faceCount G ρ : ℝ) / (G.edgeSet.ncard : ℝ)` across all graph
   rotation systems `ρ`
   (`Papers.arxiv_2210_15162.forall_rotation_faceCount_div_edges_lt_withHighProbability`), and
   `o(1)` packaging
   (`Papers.arxiv_2210_15162.isLittleOWithHighProbability_minGenusFaceCount_div_edges`).
3. **Asymptotic orientable genus growth `(d - 2) n / 4`**: high-probability ratio lower bound
   `Papers.arxiv_2210_15162.sub_lt_graphGenus_div_withHighProbability`, multiplicative `(1 - ε)`
   lower bounds `Papers.arxiv_2210_15162.mul_one_sub_le_graphGenus_withHighProbability` (`2 ≤ d`)
   and `Papers.arxiv_2210_15162.mul_one_sub_lt_graphGenus_withHighProbability` (`3 ≤ d`),
   connected upper bound `Papers.arxiv_2210_15162.graphGenus_div_lt_add_withHighProbability`,
   and all three two-sided asymptotic forms of the main theorem
   `Papers.arxiv_2210_15162.abs_graphGenus_div_sub_lt_withHighProbability`,
   `Papers.arxiv_2210_15162.isLittleOWithHighProbability_abs_graphGenus_div_sub`,
   `Papers.arxiv_2210_15162.isLittleOWithHighProbability_abs_graphGenus_sub`.
4. **Small-`n` cubic benchmark and non-vacuity witness**: planarity of the cubic complete graph
   `K_4` (`Papers.arxiv_2210_15162.completeGraph_fin_four_cubic_planar`) and arbitrary-scale
   existence of connected `3`-regular graphs of positive genus with `g / n` within `1 / 8` of
   `1 / 4` (`Papers.arxiv_2210_15162.exists_intended_domain_cubic_nonplanar_witness`).

## Main declarations

- `Papers.arxiv_2210_15162.uniformRegularMeasure_real_not_connected_le`,
  `Papers.arxiv_2210_15162.connected_withHighProbability`.
- `Papers.arxiv_2210_15162.minGenusRotation`, `Papers.arxiv_2210_15162.minGenusRotation_def`,
  `Papers.arxiv_2210_15162.minGenusRotation_isGraphRotation`,
  `Papers.arxiv_2210_15162.rotationGenus_minGenusRotation`,
  `Papers.arxiv_2210_15162.minGenusFaceCount`, `Papers.arxiv_2210_15162.minGenusFaceCount_def`,
  `Papers.arxiv_2210_15162.forall_rotation_faceCount_div_edges_lt_withHighProbability`,
  `Papers.arxiv_2210_15162.isLittleOWithHighProbability_minGenusFaceCount_div_edges`.
- `Papers.arxiv_2210_15162.sub_lt_graphGenus_div_withHighProbability`,
  `Papers.arxiv_2210_15162.mul_one_sub_le_graphGenus_withHighProbability`,
  `Papers.arxiv_2210_15162.mul_one_sub_lt_graphGenus_withHighProbability`,
  `Papers.arxiv_2210_15162.graphGenus_div_lt_add_withHighProbability`,
  `Papers.arxiv_2210_15162.abs_graphGenus_div_sub_lt_withHighProbability`,
  `Papers.arxiv_2210_15162.isLittleOWithHighProbability_abs_graphGenus_div_sub`,
  `Papers.arxiv_2210_15162.isLittleOWithHighProbability_abs_graphGenus_sub`.
- `Papers.arxiv_2210_15162.completeGraph_fin_four_cubic_planar`,
  `Papers.arxiv_2210_15162.exists_intended_domain_cubic_nonplanar_witness`.

## Source correspondence

`arXiv:2210.15162v2`:
- Abstract (`(d - 2) / 4 * n * (1 - ε)` w.h.p. for `d ≥ 2` and `ε > 0`):
  `mul_one_sub_le_graphGenus_withHighProbability`,
  `mul_one_sub_lt_graphGenus_withHighProbability`.
- Section 2, `\label{thm:two}` and `\label{eq:one}` (`F / E = o(1)` w.h.p., lower bound
  `α ≥ (d - 2) / 4 - o(1)`, and asymptotic genus growth `(d - 2) n / 4` w.h.p. for `d ≥ 2`):
  `uniformRegularMeasure_real_not_connected_le`, `connected_withHighProbability`,
  `minGenusRotation`, `minGenusFaceCount`,
  `forall_rotation_faceCount_div_edges_lt_withHighProbability`,
  `isLittleOWithHighProbability_minGenusFaceCount_div_edges`,
  `sub_lt_graphGenus_div_withHighProbability`,
  `graphGenus_div_lt_add_withHighProbability`,
  `abs_graphGenus_div_sub_lt_withHighProbability`,
  `isLittleOWithHighProbability_abs_graphGenus_div_sub`,
  `isLittleOWithHighProbability_abs_graphGenus_sub`.
- Section 3 (small-`n` `3`-regular genus comparison against asymptotic `1 / 4`):
  `completeGraph_fin_four_cubic_planar`,
  `exists_intended_domain_cubic_nonplanar_witness`.

## Formalization Notes

- In the Abstract (`\frac{d - 2}{4} n (1 - \varepsilon)` for `d ≥ 2`, `ε > 0`), at `d = 2` both
  sides vanish (`0 ≤ 0`) so the non-strict inequality holds
  (`mul_one_sub_le_graphGenus_withHighProbability`), whereas the strict inequality holds for
  `d ≥ 3` (`mul_one_sub_lt_graphGenus_withHighProbability`).
- Section 2 derives the lower bound `\alpha \ge \frac{d - 2}{4} - o(1)`
  explicitly (`sub_lt_graphGenus_div_withHighProbability`); the matching upper bound
  `\alpha < \frac{d - 2}{4} + \varepsilon` w.h.p. (`graphGenus_div_lt_add_withHighProbability`)
  uses planarity of every `2`-regular simple graph for `d = 2` (where random `2`-regular graphs
  need not be connected w.h.p.) and high-probability connectedness
  (`connected_withHighProbability`) together with `F ≥ 1` in the connected Euler formula for
  `d ≥ 3`.
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. High-probability connectedness of uniform random `d`-regular graphs (`d ≥ 3`) -/

section Connectedness

/-- For `3 ≤ d`, `Even (d * n)`, and `1000 * d ^ 2 ≤ n`, the probability under
`Papers.arxiv_2210_15162.uniformRegularMeasure n d` that a random `d`-regular simple graph on
`Fin n` is disconnected is at most `1000 * Real.exp (20 * d ^ 2) / (d * n)`. -/
theorem uniformRegularMeasure_real_not_connected_le {n d : ℕ} (hd : 3 ≤ d)
    (heven : Even (d * n)) (hn : 1000 * d ^ 2 ≤ n) :
    (uniformRegularMeasure n d).real {G : SimpleGraph (Fin n) | ¬ G.Connected} ≤
      1000 * Real.exp (20 * (d : ℝ) ^ 2) / ((d : ℝ) * (n : ℝ)) := by
  have hd2 : 9 ≤ d ^ 2 := by nlinarith
  have hn9000 : 9000 ≤ n := by omega
  have hV : 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup (regularDegreeSeq n d) = d := by
    rw [regularDegreeSeq_def]
    exact Finset.sup_const hne d
  have hsum : ∑ v : Fin n, regularDegreeSeq n d v = d * n := by
    simp [Nat.mul_comm]
  have hL : 1000 * (Finset.univ.sup (regularDegreeSeq n d)) ^ 3 ≤
      ∑ v : Fin n, regularDegreeSeq n d v := by
    rw [hsup, hsum]
    calc 1000 * d ^ 3 = d * (1000 * d ^ 2) := by ring
      _ ≤ d * n := Nat.mul_le_mul_left d hn
  rw [uniformRegularMeasure_def]
  have hbound := uniformPrescribedDegreeMeasure_real_not_connected_le
    (d := regularDegreeSeq n d) hV (fun _ ↦ by simp [hd]) (hsum ▸ heven) hL
  rwa [hsup, hsum, Nat.cast_mul] at hbound

/-- For every fixed degree `d ≥ 3`, a uniform random `d`-regular simple graph on `Fin n` is
connected with high probability. -/
theorem connected_withHighProbability {d : ℕ} (hd : 3 ≤ d) :
    WithHighProbability d (fun _ G ↦ G.Connected) := by
  let C : ℝ := 1000 * Real.exp (20 * (d : ℝ) ^ 2) / (d : ℝ)
  let b : ℕ → ℝ := fun n ↦ C * (n : ℝ)⁻¹
  have hb : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [b, mul_zero] using hinv.const_mul C
  refine withHighProbability_of_eventually_compl_le (N := 1000 * d ^ 2) hb fun n hn heven ↦ ?_
  exact (uniformRegularMeasure_real_not_connected_le hd heven hn).trans_eq
    (by dsimp only [b, C]; ring)

end Connectedness

/-! ### 2. Minimum-genus rotation systems and asymptotic vanishing of `F / E` -/

section MinGenusAndFaceRatio

/-- A chosen optimal graph rotation system on a finite simple graph `G` realizing its orientable
genus `SimpleGraph.graphGenus G`. -/
noncomputable def minGenusRotation {V : Type*} [Finite V] (G : SimpleGraph V) :
    Equiv.Perm G.Dart :=
  (exists_isGraphRotation_rotationGenus_eq_graphGenus G).choose

/-- Definitional equality for `Papers.arxiv_2210_15162.minGenusRotation`. -/
theorem minGenusRotation_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    minGenusRotation G = (exists_isGraphRotation_rotationGenus_eq_graphGenus G).choose := by rfl

/-- `minGenusRotation G` is a graph rotation system on `G`. -/
theorem minGenusRotation_isGraphRotation {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsGraphRotation G (minGenusRotation G) :=
  (exists_isGraphRotation_rotationGenus_eq_graphGenus G).choose_spec.1

/-- `minGenusRotation G` realizes the minimum orientable genus `SimpleGraph.graphGenus G`. -/
theorem rotationGenus_minGenusRotation {V : Type*} [Finite V] (G : SimpleGraph V) :
    rotationGenus G (minGenusRotation G) = G.graphGenus :=
  (exists_isGraphRotation_rotationGenus_eq_graphGenus G).choose_spec.2

/-- The number of faces in the chosen minimum-genus rotation system `minGenusRotation G`. -/
noncomputable def minGenusFaceCount {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  faceCount G (minGenusRotation G)

/-- Definitional equality for `Papers.arxiv_2210_15162.minGenusFaceCount`. -/
theorem minGenusFaceCount_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    minGenusFaceCount G = faceCount G (minGenusRotation G) := by rfl

private lemma regular_edges_eq {n d : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G ∈ prescribedDegreeSet (regularDegreeSeq n d)) :
    G.IsRegularOfDegree d ∧ 2 * #G.edgeFinset = d * n ∧ G.edgeSet.ncard = #G.edgeFinset := by
  have hreg : G.IsRegularOfDegree d := mem_prescribedDegreeSet_regularDegreeSeq_iff.mp hG
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : Fin n, G.degree v = d * n := by
    simp [hreg.degree_eq, Nat.mul_comm]
  have hncard : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact ⟨hreg, by omega, hncard⟩

/-- **Uniform high-probability vanishing of `F / E`**: for every `d ≥ 2` and `c > 0`, with high
probability a random `d`-regular simple graph `G` satisfies
`(Papers.arxiv_2210_15162.faceCount G ρ : ℝ) / (G.edgeSet.ncard : ℝ) < c` simultaneously for
*all* graph rotation systems `ρ` on `G`. -/
theorem forall_rotation_faceCount_div_edges_lt_withHighProbability {d : ℕ} (hd : 2 ≤ d)
    {c : ℝ} (hc : 0 < c) :
    WithHighProbability d (fun _ G ↦
      ∀ ρ : Equiv.Perm G.Dart, IsGraphRotation G ρ →
        (faceCount G ρ : ℝ) / (G.edgeSet.ncard : ℝ) < c) := by
  let m : ℕ := Nat.ceil (4 / c) + 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_lt : 2 / (m : ℝ) < c / 2 := by
    have hceil : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil (4 / c)
    have hlt_m : 4 / c < (m : ℝ) := by
      have hm_eq : (m : ℝ) = (Nat.ceil (4 / c) : ℝ) + 1 := by push_cast [m]; ring
      linarith
    have h4 : 4 < (m : ℝ) * c := (div_lt_iff₀ hc).mp hlt_m
    rw [div_lt_div_iff₀ hm_pos two_pos]
    linarith
  have hcd8 : 0 < c * (d : ℝ) / 8 := by positivity
  have hcyc_whp := shortCycleCount_lt_mul_withHighProbability d m (by omega)
    (c * (d : ℝ) / 8) hcd8
  refine hcyc_whp.mono_regular ?_
  refine (eventually_even_and_ge_regularAdmissibleFilter d 1).mono ?_
  rintro n ⟨_, hn1⟩ G hG hcyc ρ hρ
  classical
  obtain ⟨hreg, h2E, hncard⟩ := regular_edges_eq hG
  have hE_pos : 0 < #G.edgeFinset := by
    have hdn_pos : 0 < d * n := Nat.mul_pos (by omega) (by omega)
    omega
  have hE_posR : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hE_pos
  have h2ER : 2 * (#G.edgeFinset : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast h2E
  have hfe_le := faceCount_div_card_edges_le G ρ hm1 hE_pos
  have hmin : ∀ v : Fin n, 2 ≤ G.degree v := fun v ↦ by rw [hreg v]; exact hd
  have hshort_le : (shortFaceCount G ρ m : ℝ) ≤ 2 * (shortCycleCount G m : ℝ) := by
    exact_mod_cast shortFaceCount_le_two_mul_shortCycleCount hρ hmin m
  have h1m_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hdiv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1R hm_pos.le
    linarith
  have h1m_le : 1 - 1 / (m : ℝ) ≤ 1 := by
    have hdiv_pos : 0 < 1 / (m : ℝ) := by positivity
    linarith
  have hterm2_le :
      (1 - 1 / (m : ℝ)) * ((shortFaceCount G ρ m : ℝ) / (#G.edgeFinset : ℝ)) ≤ c / 2 := by
    have hratio_le :
        (shortFaceCount G ρ m : ℝ) / (#G.edgeFinset : ℝ) ≤ c / 2 := by
      rw [div_le_div_iff₀ hE_posR two_pos]
      have h1 : (shortFaceCount G ρ m : ℝ) * 2 ≤ 4 * (shortCycleCount G m : ℝ) := by linarith
      have h2 : 4 * (shortCycleCount G m : ℝ) ≤ c * (#G.edgeFinset : ℝ) := by nlinarith
      linarith
    calc (1 - 1 / (m : ℝ)) * ((shortFaceCount G ρ m : ℝ) / (#G.edgeFinset : ℝ))
        ≤ 1 * ((shortFaceCount G ρ m : ℝ) / (#G.edgeFinset : ℝ)) :=
          mul_le_mul_of_nonneg_right h1m_le (by positivity)
      _ = (shortFaceCount G ρ m : ℝ) / (#G.edgeFinset : ℝ) := one_mul _
      _ ≤ c / 2 := hratio_le
  rw [hncard]
  linarith

/-- For every `d ≥ 2`, the face-to-edge ratio
`(Papers.arxiv_2210_15162.minGenusFaceCount G : ℝ) / (G.edgeSet.ncard : ℝ)` in a minimum-genus
embedding of a random `d`-regular simple graph is `o(1)` with high probability. -/
theorem isLittleOWithHighProbability_minGenusFaceCount_div_edges {d : ℕ} (hd : 2 ≤ d) :
    IsLittleOWithHighProbability d
      (fun _ G ↦ (minGenusFaceCount G : ℝ) / (G.edgeSet.ncard : ℝ))
      (fun _ ↦ (1 : ℝ)) := by
  rw [isLittleOWithHighProbability_iff]
  intro c hc
  have hc1 : 0 < c * 1 := by linarith
  refine (forall_rotation_faceCount_div_edges_lt_withHighProbability hd hc1).mono ?_
  intro _ G hG
  rw [minGenusFaceCount_def]
  exact hG (minGenusRotation G) (minGenusRotation_isGraphRotation G)

end MinGenusAndFaceRatio

/-! ### 3. Asymptotic orientable genus growth `(d - 2) n / 4` -/

section GenusAsymptotics

/-- **Asymptotic genus-ratio lower bound**: for `d ≥ 2` and any `ε > 0`, a random `d`-regular
simple graph on `Fin n` satisfies `((d : ℝ) - 2) / 4 - ε < (SimpleGraph.graphGenus G : ℝ) / (n : ℝ)`
with high probability. -/
theorem sub_lt_graphGenus_div_withHighProbability {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability d (fun n G ↦
      ((d : ℝ) - 2) / 4 - ε < (G.graphGenus : ℝ) / (n : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hc_pos : 0 < 4 * ε / (d : ℝ) := by positivity
  refine (forall_rotation_faceCount_div_edges_lt_withHighProbability hd hc_pos).mono_regular ?_
  refine (eventually_even_and_ge_regularAdmissibleFilter d 1).mono ?_
  rintro n ⟨_, hn1⟩ G hG hFE
  classical
  obtain ⟨hreg, _, hncard⟩ := regular_edges_eq hG
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have heuler := euler_genus_ratio_ge_of_isRegularOfDegree hne hd hreg
    (minGenusRotation_isGraphRotation G)
  rw [rotationGenus_minGenusRotation, Fintype.card_fin, ← hncard] at heuler
  have hfe_min := hFE (minGenusRotation G) (minGenusRotation_isGraphRotation G)
  have hmul_lt :
      ((d : ℝ) / 4) * ((faceCount G (minGenusRotation G) : ℝ) / (G.edgeSet.ncard : ℝ)) < ε := by
    have h := mul_lt_mul_of_pos_left hfe_min (by positivity : (0 : ℝ) < (d : ℝ) / 4)
    have hcancel : ((d : ℝ) / 4) * (4 * ε / (d : ℝ)) = ε := by
      field_simp [hd_pos.ne']
    rwa [hcancel] at h
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  linarith

/-- **Strict multiplicative `(1 - ε)` genus lower bound (`d ≥ 3`)**: for `d ≥ 3` and any `ε > 0`,
`((d : ℝ) - 2) / 4 * (n : ℝ) * (1 - ε) < (SimpleGraph.graphGenus G : ℝ)` holds with high
probability. -/
theorem mul_one_sub_lt_graphGenus_withHighProbability {d : ℕ} (hd : 3 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability d (fun n G ↦
      ((d : ℝ) - 2) / 4 * (n : ℝ) * (1 - ε) < (G.graphGenus : ℝ)) := by
  have hd2_pos : 0 < ((d : ℝ) - 2) / 4 := by
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hδ_pos : 0 < ((d : ℝ) - 2) / 4 * ε := mul_pos hd2_pos hε
  refine (sub_lt_graphGenus_div_withHighProbability (by omega : 2 ≤ d) hδ_pos).mono_regular ?_
  refine (eventually_even_and_ge_regularAdmissibleFilter d 1).mono ?_
  rintro n ⟨_, hn1⟩ G _ hlow
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := (lt_div_iff₀ hn_pos).mp hlow
  linarith [show (((d : ℝ) - 2) / 4 - ((d : ℝ) - 2) / 4 * ε) * (n : ℝ) =
      ((d : ℝ) - 2) / 4 * (n : ℝ) * (1 - ε) by ring]

/-- **Multiplicative `(1 - ε)` genus lower bound (`d ≥ 2`)**: for `d ≥ 2` and any `ε > 0`,
`((d : ℝ) - 2) / 4 * (n : ℝ) * (1 - ε) ≤ (SimpleGraph.graphGenus G : ℝ)` holds with high
probability. -/
theorem mul_one_sub_le_graphGenus_withHighProbability {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability d (fun n G ↦
      ((d : ℝ) - 2) / 4 * (n : ℝ) * (1 - ε) ≤ (G.graphGenus : ℝ)) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · refine withHighProbability_of_eventually_regular ⟨0, fun n _ _ G _ ↦ ?_⟩
    have h0 : (((2 : ℕ) : ℝ) - 2) / 4 * (n : ℝ) * (1 - ε) = 0 := by norm_num
    rw [h0]
    exact Nat.cast_nonneg _
  · exact (mul_one_sub_lt_graphGenus_withHighProbability hd3 hε).mono fun _ _ h ↦ h.le

/-- **Asymptotic genus-ratio upper bound**: for `d ≥ 2` and any `ε > 0`, a random `d`-regular
simple graph on `Fin n` satisfies `(SimpleGraph.graphGenus G : ℝ) / (n : ℝ) < ((d : ℝ) - 2) / 4 + ε`
with high probability. -/
theorem graphGenus_div_lt_add_withHighProbability {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability d (fun n G ↦
      (G.graphGenus : ℝ) / (n : ℝ) < ((d : ℝ) - 2) / 4 + ε) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · refine withHighProbability_of_eventually_regular ⟨0, fun n _ _ G hG ↦ ?_⟩
    classical
    have hreg : G.IsRegularOfDegree 2 := mem_prescribedDegreeSet_regularDegreeSeq_iff.mp hG
    rw [graphGenus_eq_zero_of_isRegularOfDegree_two hreg]
    norm_num
    exact hε
  · let N : ℕ := Nat.ceil (1 / (2 * ε)) + 1
    refine (connected_withHighProbability hd3).mono_regular ?_
    refine (eventually_even_and_ge_regularAdmissibleFilter d N).mono ?_
    rintro n ⟨_, hnN⟩ G hG hconn
    classical
    have hreg : G.IsRegularOfDegree d := mem_prescribedDegreeSet_regularDegreeSeq_iff.mp hG
    have hup := graphGenus_div_le_of_connected hconn (by omega : 2 ≤ d) hreg
    rw [Fintype.card_fin] at hup
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by dsimp only [N] at hnN; omega
      exact Nat.cast_pos.mpr this
    have hhalf_lt : 1 / (2 * (n : ℝ)) < ε := by
      have hceil : 1 / (2 * ε) ≤ (Nat.ceil (1 / (2 * ε)) : ℝ) := Nat.le_ceil (1 / (2 * ε))
      have hlt_n : 1 / (2 * ε) < (n : ℝ) := by
        have hnR : ((Nat.ceil (1 / (2 * ε)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
        push_cast at hnR
        linarith
      have h2ε : (0 : ℝ) < 2 * ε := by positivity
      have h1 : 1 < (n : ℝ) * (2 * ε) := (div_lt_iff₀ h2ε).mp hlt_n
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith

/-- **Asymptotic genus-ratio convergence (`ε`-form)**: for `d ≥ 2` and any `ε > 0`, the normalized
orientable genus `(SimpleGraph.graphGenus G : ℝ) / (n : ℝ)` of a random `d`-regular simple graph
on `Fin n` lies within `ε` of `(d - 2) / 4` with high probability. -/
theorem abs_graphGenus_div_sub_lt_withHighProbability {d : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    WithHighProbability d (fun n G ↦
      |(G.graphGenus : ℝ) / (n : ℝ) - ((d : ℝ) - 2) / 4| < ε) := by
  refine ((sub_lt_graphGenus_div_withHighProbability hd hε).and
    (graphGenus_div_lt_add_withHighProbability hd hε)).mono ?_
  intro _ _ ⟨hlow, hhigh⟩
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Asymptotic genus-ratio convergence (`o(1)` form)**: for `d ≥ 2`,
`|(SimpleGraph.graphGenus G : ℝ) / (n : ℝ) - (d - 2) / 4| = o(1)` with high probability. -/
theorem isLittleOWithHighProbability_abs_graphGenus_div_sub {d : ℕ} (hd : 2 ≤ d) :
    IsLittleOWithHighProbability d
      (fun n G ↦ |(G.graphGenus : ℝ) / (n : ℝ) - ((d : ℝ) - 2) / 4|)
      (fun _ ↦ (1 : ℝ)) := by
  rw [isLittleOWithHighProbability_iff]
  intro c hc
  simpa only [mul_one] using abs_graphGenus_div_sub_lt_withHighProbability hd hc

/-- **Asymptotic orientable genus growth (`o(n)` form)**: for `d ≥ 2`, the orientable genus of a
random `d`-regular simple graph on `Fin n` satisfies
`|(SimpleGraph.graphGenus G : ℝ) - (d - 2) / 4 * n| = o(n)` with high probability. -/
theorem isLittleOWithHighProbability_abs_graphGenus_sub {d : ℕ} (hd : 2 ≤ d) :
    IsLittleOWithHighProbability d
      (fun n G ↦ |(G.graphGenus : ℝ) - ((d : ℝ) - 2) / 4 * (n : ℝ)|)
      (fun n ↦ (n : ℝ)) := by
  rw [isLittleOWithHighProbability_iff]
  intro c hc
  refine (abs_graphGenus_div_sub_lt_withHighProbability hd hc).mono_regular ?_
  refine (eventually_even_and_ge_regularAdmissibleFilter d 1).mono ?_
  rintro n ⟨_, hn1⟩ G _ habs
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : (G.graphGenus : ℝ) - ((d : ℝ) - 2) / 4 * (n : ℝ) =
      ((G.graphGenus : ℝ) / (n : ℝ) - ((d : ℝ) - 2) / 4) * (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hrew, abs_mul, abs_of_pos hn_pos]
  exact mul_lt_mul_of_pos_right habs hn_pos

end GenusAsymptotics

/-! ### 4. Small-`n` cubic benchmark and intended-domain non-vacuity witness -/

section BenchmarksAndWitnesses

/-- Small-`n` cubic benchmark: the complete graph `SimpleGraph.completeGraph (Fin 4)` (`K_4`) is a
connected `3`-regular simple graph on `4` vertices with orientable genus `0`, illustrating the
small-`n` regime below the asymptotic ratio `(3 - 2) / 4 = 1 / 4`. -/
theorem completeGraph_fin_four_cubic_planar :
    (completeGraph (Fin 4)).Connected ∧
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
    (completeGraph (Fin 4)).graphGenus = 0 := by
  have hconn : (completeGraph (Fin 4)).Connected :=
    ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact Reachable.refl _
      · exact Adj.reachable huv⟩
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using (IsRegularOfDegree.top (V := Fin 4))
  exact ⟨hconn, hreg, graphGenus_top_fin_four⟩

/-- Intended-domain non-vacuity witness: for every threshold `N : ℕ`, there exist `n ≥ N` with
`Even (3 * n)` and a connected `3`-regular simple graph `G` on `Fin n` in the support of the
probability measure `Papers.arxiv_2210_15162.uniformRegularMeasure n 3` such that
`0 < SimpleGraph.graphGenus G` and `|(SimpleGraph.graphGenus G : ℝ) / n - 1 / 4| < 1 / 8`. -/
theorem exists_intended_domain_cubic_nonplanar_witness (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧ Even (3 * n) ∧
      MeasureTheory.IsProbabilityMeasure (uniformRegularMeasure n 3) ∧
      G ∈ prescribedDegreeSet (regularDegreeSeq n 3) ∧
      G.Connected ∧ 0 < G.graphGenus ∧
      |(G.graphGenus : ℝ) / (n : ℝ) - 1 / 4| < 1 / 8 := by
  let P : ∀ n : ℕ, SimpleGraph (Fin n) → Prop := fun n G ↦
    G.Connected ∧ |(G.graphGenus : ℝ) / (n : ℝ) - (((3 : ℕ) : ℝ) - 2) / 4| < 1 / 8
  have hwhp : WithHighProbability 3 P :=
    (connected_withHighProbability (by omega : 3 ≤ 3)).and
      (abs_graphGenus_div_sub_lt_withHighProbability (by omega : 2 ≤ 3) (by norm_num))
  have hev_pos : ∀ᶠ n in regularAdmissibleFilter 3,
      0 < (uniformRegularMeasure n 3).real {G | P n G} :=
    (withHighProbability_iff.mp hwhp).eventually (Ioi_mem_nhds one_pos)
  have hev :=
    (eventually_even_and_ge_regularAdmissibleFilter 3
      (max N (max (1000 * 3 ^ 2) 1))).and hev_pos
  obtain ⟨n, ⟨heven, hmax⟩, hpos⟩ := hev.exists
  have hNn : N ≤ n := le_of_max_le_left hmax
  have hn9000 : 1000 * 3 ^ 2 ≤ n := le_of_max_le_left (le_of_max_le_right hmax)
  have hn1 : 1 ≤ n := le_of_max_le_right (le_of_max_le_right hmax)
  have hprob : IsProbabilityMeasure (uniformRegularMeasure n 3) :=
    isProbabilityMeasure_uniformRegularMeasure heven hn9000
  have hne_inter :
      (prescribedDegreeSet (regularDegreeSeq n 3) ∩ {G | P n G}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : (uniformRegularMeasure n 3).real {G | P n G} = 0 := by
      rw [uniformRegularMeasure_eq_uniformOn]
      have hmeas : MeasurableSet (prescribedDegreeSet (regularDegreeSeq n 3)) :=
        (Set.toFinite _).measurableSet
      simp [Measure.real, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply hmeas, hempty]
    linarith
  obtain ⟨G, hGreg, hconn, habs⟩ := hne_inter
  have habs' : |(G.graphGenus : ℝ) / (n : ℝ) - 1 / 4| < 1 / 8 := by
    norm_num at habs
    exact habs
  have hgenus_pos : 0 < G.graphGenus := by
    have hlow : 1 / 8 < (G.graphGenus : ℝ) / (n : ℝ) := by
      linarith [(abs_lt.mp habs').1]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hposR : (0 : ℝ) < (G.graphGenus : ℝ) := by
      have hmul := (lt_div_iff₀ hn_pos).mp hlow
      nlinarith
    exact Nat.cast_pos.mp hposR
  exact ⟨n, G, hNn, heven, hprob, hGreg, hconn, hgenus_pos, habs'⟩

end BenchmarksAndWitnesses

end Papers.arxiv_2210_15162
