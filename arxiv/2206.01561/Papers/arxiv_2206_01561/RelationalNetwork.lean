module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2206_01561.TwoStageProcess
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Two-Stage Relational Network DEA Models (Models 5–6)

This module formalizes the two-stage relational network DEA models (`Model 5` `\label{itm:Model5}`
and `Model 6` `\label{itm:Model6}`) from Section 2 (`\label{itm:Twostagemodel}`) of
`arXiv:2206.01561`, including $E_k \le E_k^{\mathrm{CCR}}$, Charnes--Cooper linearization
equivalence at $\varepsilon = 0$, and compactness attainment.

## Main declarations

- `Papers.«arxiv-2206.01561».TwoStageNetwork.IsRelationalFractionalFeasible`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.relationalEfficiency`: fractional relational two-stage
  network DEA feasibility and optimal efficiency $E_k$ (`Model 5`).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.IsRelationalLinearFeasible`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.relationalLinearEfficiency`: linearized relational
  two-stage network DEA feasibility and optimal value (`Model 6`).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.relationalEfficiency_le_overallCcrEfficiency`:
  fundamental inequality $E_k \le E_k^{\mathrm{CCR}}$.
- `TwoStageNetwork.relationalLinearEfficiency_eq_relationalEfficiency_of_zero`:
  exact equivalence between linearized and fractional relational efficiencies at $\varepsilon = 0$.
- `Papers.«arxiv-2206.01561».TwoStageNetwork.exists_isOptimal_relationalLinear`: compactness
  attainment of `Model 6`.
- `Papers.«arxiv-2206.01561».TwoStageNetwork.relationalLinearEfficiency_antitone`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.relationalEfficiency_antitone`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.tendsto_relationalLinearEfficiency_nhdsGT_zero`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.tendsto_relationalEfficiency_nhdsGT_zero`:
  monotonicity in $\varepsilon$ and right-hand infinitesimal limits as $\varepsilon \to 0^+$.

## Source correspondence

- Section 2 (`Network_DEA_Crisp.tex:191-222`):
  - Model 5 (`\label{itm:Model5}`, lines 194--202):
    `TwoStageNetwork.IsRelationalFractionalFeasible`, `TwoStageNetwork.relationalEfficiency`.
  - Model 6 (`\label{itm:Model6}`, lines 211--220):
    `TwoStageNetwork.IsRelationalLinearFeasible`, `TwoStageNetwork.relationalLinearEfficiency`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

open Finset

namespace TwoStageNetwork

private lemma dotProduct_smul_right' {d : ℕ} (a w : Fin d → ℝ) (t : ℝ) :
    a ⬝ᵥ (t • w) = t * (a ⬝ᵥ w) := by
  simp [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

section Model5AndModel6

/-- Feasibility predicate for the fractional two-stage relational network DEA model (`Model 5`)
with multiplier floor `ε`. -/
def IsRelationalFractionalFeasible {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) : Prop :=
  (∀ j, 0 < P.inputs j ⬝ᵥ u ∧ 0 < P.intermediates j ⬝ᵥ w ∧
    (P.outputs j ⬝ᵥ v) / (P.inputs j ⬝ᵥ u) ≤ 1 ∧
    (P.intermediates j ⬝ᵥ w) / (P.inputs j ⬝ᵥ u) ≤ 1 ∧
    (P.outputs j ⬝ᵥ v) / (P.intermediates j ⬝ᵥ w) ≤ 1) ∧
  (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d)

lemma isRelationalFractionalFeasible_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) :
    P.IsRelationalFractionalFeasible ε u v w =
      ((∀ j, 0 < P.inputs j ⬝ᵥ u ∧ 0 < P.intermediates j ⬝ᵥ w ∧
        (P.outputs j ⬝ᵥ v) / (P.inputs j ⬝ᵥ u) ≤ 1 ∧
        (P.intermediates j ⬝ᵥ w) / (P.inputs j ⬝ᵥ u) ≤ 1 ∧
        (P.outputs j ⬝ᵥ v) / (P.intermediates j ⬝ᵥ w) ≤ 1) ∧
      (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d)) := rfl

@[simp, grind =]
lemma isRelationalFractionalFeasible_iff {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ} :
    P.IsRelationalFractionalFeasible ε u v w ↔
      (∀ j, 0 < P.inputs j ⬝ᵥ u ∧ 0 < P.intermediates j ⬝ᵥ w ∧
        (P.outputs j ⬝ᵥ v) / (P.inputs j ⬝ᵥ u) ≤ 1 ∧
        (P.intermediates j ⬝ᵥ w) / (P.inputs j ⬝ᵥ u) ≤ 1 ∧
        (P.outputs j ⬝ᵥ v) / (P.intermediates j ⬝ᵥ w) ≤ 1) ∧
      (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d) := .rfl

/-- Any Model 5 feasible multiplier triple restricts to a feasible Model 1 CCR pair `(u, v)`. -/
theorem IsRelationalFractionalFeasible.toOverallCcr {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsRelationalFractionalFeasible ε u v w) :
    IsCcrFractionalFeasible P.inputs P.outputs ε u v :=
  ⟨fun j ↦ ⟨(h.1 j).1, (h.1 j).2.2.1⟩, h.2.1, h.2.2.1⟩

/-- Any Model 5 feasible multiplier triple restricts to a feasible Model 2 Stage 1 pair `(u, w)`. -/
theorem IsRelationalFractionalFeasible.toStage1 {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsRelationalFractionalFeasible ε u v w) :
    IsCcrFractionalFeasible P.inputs P.intermediates ε u w :=
  ⟨fun j ↦ ⟨(h.1 j).1, (h.1 j).2.2.2.1⟩, h.2.1, h.2.2.2⟩

/-- Any Model 5 feasible multiplier triple restricts to a feasible Model 4 Stage 2 pair `(w, v)`. -/
theorem IsRelationalFractionalFeasible.toStage2 {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsRelationalFractionalFeasible ε u v w) :
    IsCcrFractionalFeasible P.intermediates P.outputs ε w v :=
  ⟨fun j ↦ ⟨(h.1 j).2.1, (h.1 j).2.2.2.2⟩, h.2.2.2, h.2.2.1⟩

/-- Optimal fractional relational two-stage network DEA efficiency $E_k$ (`Model 5`). -/
noncomputable def relationalEfficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (ε : ℝ) : ℝ :=
  sSup { val | ∃ u v w, P.IsRelationalFractionalFeasible ε u v w ∧ val = P.overallRatio k u v }

lemma relationalEfficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s) (k : Fin n) (ε : ℝ) :
    P.relationalEfficiency k ε =
      sSup { val | ∃ u v w, P.IsRelationalFractionalFeasible ε u v w ∧
        val = P.overallRatio k u v } := rfl

/-- Because `Model 5` imposes additional Stage 1 and Stage 2 ratio constraints beyond `Model 1`,
every feasible relational DMU satisfies $E_k \le E_k^{\mathrm{CCR}}$. -/
theorem relationalEfficiency_le_overallCcrEfficiency {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {ε : ℝ}
    (hfeas : ∃ u v w, P.IsRelationalFractionalFeasible ε u v w) :
    P.relationalEfficiency k ε ≤ P.overallCcrEfficiency k ε := by
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  rw [relationalEfficiency_def, overallCcrEfficiency_def, ccrEfficiency_def]
  refine csSup_le ⟨_, u₀, v₀, w₀, h₀, rfl⟩ ?_
  rintro val ⟨u, v, w, hf, rfl⟩
  exact le_csSup (bddAbove_ccrFractionalRange P.inputs P.outputs k ε) ⟨u, v, hf.toOverallCcr, rfl⟩

/-- Feasibility predicate for the linearized two-stage relational network DEA LP (`Model 6`). -/
def IsRelationalLinearFeasible {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) : Prop :=
  P.inputs k ⬝ᵥ u = 1 ∧
  (∀ j, P.outputs j ⬝ᵥ v - P.inputs j ⬝ᵥ u ≤ 0) ∧
  (∀ j, P.intermediates j ⬝ᵥ w - P.inputs j ⬝ᵥ u ≤ 0) ∧
  (∀ j, P.outputs j ⬝ᵥ v - P.intermediates j ⬝ᵥ w ≤ 0) ∧
  (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d)

lemma isRelationalLinearFeasible_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) :
    P.IsRelationalLinearFeasible k ε u v w =
      (P.inputs k ⬝ᵥ u = 1 ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.intermediates j ⬝ᵥ w - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.intermediates j ⬝ᵥ w ≤ 0) ∧
      (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d)) := rfl

@[simp, grind =]
lemma isRelationalLinearFeasible_iff {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ} :
    P.IsRelationalLinearFeasible k ε u v w ↔
      P.inputs k ⬝ᵥ u = 1 ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.intermediates j ⬝ᵥ w - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.intermediates j ⬝ᵥ w ≤ 0) ∧
      (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d) := .rfl

/-- Optimal value of the linearized relational network DEA LP (`Model 6`). -/
noncomputable def relationalLinearEfficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (ε : ℝ) : ℝ :=
  sSup { val | ∃ u v w, P.IsRelationalLinearFeasible k ε u v w ∧
    val = ccrLinearObj P.outputs k v }

lemma relationalLinearEfficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (ε : ℝ) :
    P.relationalLinearEfficiency k ε =
      sSup { val | ∃ u v w, P.IsRelationalLinearFeasible k ε u v w ∧
        val = ccrLinearObj P.outputs k v } := rfl

/-- Every Model 6 feasible multiplier triple restricts to a linearized overall CCR feasible pair
`(u, v)`. -/
theorem IsRelationalLinearFeasible.toOverallCcrLinear {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsRelationalLinearFeasible k ε u v w) :
    IsCcrLinearFeasible P.inputs P.outputs k ε u v :=
  ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Every Model 6 feasible multiplier triple restricts to a linearized Stage 1 CCR feasible pair
`(u, w)`. -/
theorem IsRelationalLinearFeasible.toStage1Linear {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsRelationalLinearFeasible k ε u v w) :
    IsCcrLinearFeasible P.inputs P.intermediates k ε u w :=
  ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Any Model 6 feasible solution satisfies `ccrLinearObj P.outputs k v ≤ 1`. -/
theorem IsRelationalLinearFeasible.obj_le_one {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsRelationalLinearFeasible k ε u v w) : ccrLinearObj P.outputs k v ≤ 1 :=
  ccrLinearObj_le_one h.toOverallCcrLinear

/-- Any Model 6 feasible solution satisfies
`P.relationalLinearEfficiency k ε ≤ P.overallCcrLinearEfficiency k ε`. -/
theorem relationalLinearEfficiency_le_overallCcrLinearEfficiency {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {ε : ℝ}
    (hfeas : ∃ u v w, P.IsRelationalLinearFeasible k ε u v w) :
    P.relationalLinearEfficiency k ε ≤ P.overallCcrLinearEfficiency k ε := by
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  rw [relationalLinearEfficiency_def, overallCcrLinearEfficiency_def, ccrLinearEfficiency_def]
  refine csSup_le ⟨_, u₀, v₀, w₀, h₀, rfl⟩ ?_
  rintro val ⟨u, v, w, hf, rfl⟩
  exact le_csSup ⟨1, by rintro _ ⟨u', v', hf', rfl⟩; exact ccrLinearObj_le_one hf'⟩
    ⟨u, v, hf.toOverallCcrLinear, rfl⟩

/-- Any Model 6 feasible solution with strictly positive `P.inputs j ⬝ᵥ u` and
`P.intermediates j ⬝ᵥ w` is fractionally feasible in Model 5 with the same objective value. -/
theorem IsRelationalLinearFeasible.toFractional {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (hx_pos : ∀ j, 0 < P.inputs j ⬝ᵥ u) (hz_pos : ∀ j, 0 < P.intermediates j ⬝ᵥ w)
    (h : P.IsRelationalLinearFeasible k ε u v w) :
    P.IsRelationalFractionalFeasible ε u v w ∧
      P.overallRatio k u v = ccrLinearObj P.outputs k v := by
  refine ⟨⟨fun j ↦ ⟨hx_pos j, hz_pos j,
    (div_le_one (hx_pos j)).mpr (sub_nonpos.mp (h.2.1 j)),
    (div_le_one (hx_pos j)).mpr (sub_nonpos.mp (h.2.2.1 j)),
    (div_le_one (hz_pos j)).mpr (sub_nonpos.mp (h.2.2.2.1 j))⟩,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, ?_⟩
  simp [overallRatio_def, ccrLinearObj_def, h.1]

/-- Charnes--Cooper rescaling for Model 5 into Model 6. -/
theorem IsRelationalFractionalFeasible.rescale_linear {n m p s : ℕ}
    {P : TwoStageNetwork n m p s} {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    {w : Fin p → ℝ} (h : P.IsRelationalFractionalFeasible ε u v w) :
    let t := (P.inputs k ⬝ᵥ u)⁻¹
    P.IsRelationalLinearFeasible k (t * ε) (t • u) (t • v) (t • w) ∧
      ccrLinearObj P.outputs k (t • v) = P.overallRatio k u v := by
  intro t
  have hxk : 0 < P.inputs k ⬝ᵥ u := (h.1 k).1
  have ht : 0 < t := inv_pos.mpr hxk
  refine ⟨⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun d ↦ ?_⟩, ?_⟩
  · rw [dotProduct_smul_right']
    exact inv_mul_cancel₀ (ne_of_gt hxk)
  · rw [dotProduct_smul_right', dotProduct_smul_right', ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
      (sub_nonpos.mpr ((div_le_one (h.1 j).1).mp (h.1 j).2.2.1))
  · rw [dotProduct_smul_right', dotProduct_smul_right', ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
      (sub_nonpos.mpr ((div_le_one (h.1 j).1).mp (h.1 j).2.2.2.1))
  · rw [dotProduct_smul_right', dotProduct_smul_right', ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
      (sub_nonpos.mpr ((div_le_one (h.1 j).2.1).mp (h.1 j).2.2.2.2))
  · exact mul_le_mul_of_nonneg_left (h.2.1 i) (le_of_lt ht)
  · exact mul_le_mul_of_nonneg_left (h.2.2.1 r) (le_of_lt ht)
  · exact mul_le_mul_of_nonneg_left (h.2.2.2 d) (le_of_lt ht)
  · rw [ccrLinearObj_def, dotProduct_smul_right', overallRatio_def, div_eq_inv_mul]

/-- At `ε = 0`, if all inputs `P.inputs j i` and intermediates `P.intermediates j d` are strictly
positive and `p ≥ 1`, then the linearized and fractional relational efficiencies coincide:
`P.relationalLinearEfficiency k 0 = P.relationalEfficiency k 0`. -/
theorem relationalLinearEfficiency_eq_relationalEfficiency_of_zero {n m p s : ℕ}
    [Nonempty (Fin p)] (P : TwoStageNetwork n m p s) {k : Fin n}
    (hx_all_pos : ∀ j i, 0 < P.inputs j i) (hz_all_pos : ∀ j d, 0 < P.intermediates j d)
    (hfeas : ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w) :
    P.relationalLinearEfficiency k 0 = P.relationalEfficiency k 0 := by
  classical
  have hx_pos_of : ∀ u, P.inputs k ⬝ᵥ u = 1 → (∀ i, (0 : ℝ) ≤ u i) →
      ∀ j, 0 < P.inputs j ⬝ᵥ u := by
    intro u hxk hu j
    have hex : ∃ i₀, 0 < u i₀ := by
      by_contra hnone
      push Not at hnone
      have hzero : P.inputs k ⬝ᵥ u = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have : u i = 0 := le_antisymm (hnone i) (hu i)
        simp [this]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hx_all_pos j i)) (hu i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hx_all_pos j i₀) hi₀⟩
  obtain ⟨d₀⟩ := ‹Nonempty (Fin p)›
  -- Build a strictly fractional feasible point `(u₀, 0, w₀)` using `u₀` from `hfeas`.
  obtain ⟨u₀, v₀, w₀, hlin₀⟩ := hfeas
  have hx_u₀_pos : ∀ j, 0 < P.inputs j ⬝ᵥ u₀ := hx_pos_of u₀ hlin₀.1 hlin₀.2.2.2.2.1
  let M_fin : Finset ℝ := Finset.univ.image fun j ↦ (P.inputs j ⬝ᵥ u₀) / P.intermediates j d₀
  have hM_ne : M_fin.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  let c₀ : ℝ := M_fin.min' hM_ne
  have hc₀_pos : 0 < c₀ := by
    refine (Finset.lt_min'_iff _ hM_ne).mpr ?_
    rintro _ hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, rfl⟩ := hmem
    exact div_pos (hx_u₀_pos j) (hz_all_pos j d₀)
  let w_pos₀ : Fin p → ℝ := fun d ↦ if d = d₀ then c₀ else 0
  have hzw_pos₀ : ∀ j, 0 < P.intermediates j ⬝ᵥ w_pos₀ := fun j ↦ by
    simp only [dotProduct, w_pos₀, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact mul_pos (hz_all_pos j d₀) hc₀_pos
  have hc₀_pos' : 0 < c₀ := hc₀_pos
  have hfrac₀ : P.IsRelationalFractionalFeasible 0 u₀ (fun _ ↦ 0) w_pos₀ := by
    refine ⟨fun j ↦ ⟨hx_u₀_pos j, hzw_pos₀ j, ?_, ?_, ?_⟩,
      hlin₀.2.2.2.2.1, fun _ ↦ le_rfl, fun d ↦ ?_⟩
    · simp
    · have hdot : P.intermediates j ⬝ᵥ w_pos₀ = P.intermediates j d₀ * c₀ := by
        simp only [dotProduct, w_pos₀, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hdot, div_le_one (hx_u₀_pos j)]
      have hmin : c₀ ≤ (P.inputs j ⬝ᵥ u₀) / P.intermediates j d₀ :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact ((le_div_iff₀ (hz_all_pos j d₀)).mp hmin).trans_eq' (mul_comm _ _)
    · simp
    · dsimp only [w_pos₀]
      split_ifs
      · exact hc₀_pos'.le
      · exact le_rfl
  have hne_lin :
      { val | ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w ∧
        val = ccrLinearObj P.outputs k v }.Nonempty := ⟨_, u₀, v₀, w₀, hlin₀, rfl⟩
  have hne_frac :
      { val | ∃ u v w, P.IsRelationalFractionalFeasible 0 u v w ∧
        val = P.overallRatio k u v }.Nonempty := ⟨_, u₀, _, w_pos₀, hfrac₀, rfl⟩
  have hbdd_lin : BddAbove
      { val | ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w ∧
        val = ccrLinearObj P.outputs k v } :=
    ⟨1, by rintro _ ⟨u', v', w', hf', rfl⟩; exact hf'.obj_le_one⟩
  have hbdd_frac : BddAbove
      { val | ∃ u v w, P.IsRelationalFractionalFeasible 0 u v w ∧
        val = P.overallRatio k u v } :=
    ⟨1, by rintro _ ⟨u', v', w', hf', rfl⟩; exact hf'.toOverallCcr.ratio_le_one k⟩
  rw [relationalLinearEfficiency_def, relationalEfficiency_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_lin ?_
    rintro val ⟨u, v, w, hlin, rfl⟩
    have hx_u : ∀ j, 0 < P.inputs j ⬝ᵥ u := hx_pos_of u hlin.1 hlin.2.2.2.2.1
    by_cases hw0 : ∀ d, w d = 0
    · -- If `w = 0`, then `P.outputs k ⬝ᵥ v ≤ P.intermediates k ⬝ᵥ w = 0`, so `ccrLinearObj ≤ 0`.
      have hv_nonpos : P.outputs k ⬝ᵥ v ≤ 0 := by
        have hk := hlin.2.2.2.1 k
        have hwz : P.intermediates k ⬝ᵥ w = 0 := by simp [dotProduct, hw0]
        linarith
      have h0_le : ccrLinearObj P.outputs k v ≤ P.overallRatio k u₀ (fun _ ↦ 0) := by
        simp only [ccrLinearObj_def, overallRatio_def, dotProduct, mul_zero, sum_const_zero,
          zero_div]
        exact hv_nonpos
      exact h0_le.trans (le_csSup hbdd_frac ⟨u₀, _, w_pos₀, hfrac₀, rfl⟩)
    · push Not at hw0
      obtain ⟨d₁, hd₁⟩ := hw0
      have hd₁_pos : 0 < w d₁ := lt_of_le_of_ne (hlin.2.2.2.2.2.2 d₁) (Ne.symm hd₁)
      have hz_w : ∀ j, 0 < P.intermediates j ⬝ᵥ w := fun j ↦
        Finset.sum_pos' (fun d _ ↦ mul_nonneg (hz_all_pos j d).le (hlin.2.2.2.2.2.2 d))
          ⟨d₁, Finset.mem_univ d₁, mul_pos (hz_all_pos j d₁) hd₁_pos⟩
      obtain ⟨hf, heq⟩ := hlin.toFractional hx_u hz_w
      rw [← heq]
      exact le_csSup hbdd_frac ⟨u, v, w, hf, rfl⟩
  · refine csSup_le hne_frac ?_
    rintro val ⟨u, v, w, hf, rfl⟩
    obtain ⟨hlin, heq⟩ := hf.rescale_linear
    simp only [mul_zero] at hlin
    rw [← heq]
    exact le_csSup hbdd_lin ⟨_, _, _, hlin, rfl⟩

/-- Compactness attainment for `Model 6`: when inputs, intermediate products, and outputs of
`DMU_k` are strictly positive, `0 ≤ ε`, and Model 6 is feasible, there exists an optimal multiplier
triple `(u*, v*, w*)` attaining `P.relationalLinearEfficiency k ε`. -/
theorem exists_isOptimal_relationalLinear {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {ε : ℝ} (hxk : ∀ i, 0 < P.inputs k i) (hzk : ∀ d, 0 < P.intermediates k d)
    (hyk : ∀ r, 0 < P.outputs k r) (hε : 0 ≤ ε)
    (hfeas : ∃ u v w, P.IsRelationalLinearFeasible k ε u v w) :
    ∃ u v w, P.IsRelationalLinearFeasible k ε u v w ∧
      ccrLinearObj P.outputs k v = P.relationalLinearEfficiency k ε := by
  let S : Set ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) :=
    { q | P.IsRelationalLinearFeasible k ε q.1 q.2.1 q.2.2 }
  let boxU : Set (Fin m → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc ε (1 / P.inputs k i)
  let boxV : Set (Fin s → ℝ) := Set.pi Set.univ fun r ↦ Set.Icc ε (1 / P.outputs k r)
  let boxW : Set (Fin p → ℝ) := Set.pi Set.univ fun d ↦ Set.Icc ε (1 / P.intermediates k d)
  have hS_sub : S ⊆ boxU ×ˢ (boxV ×ˢ boxW) := by
    rintro ⟨u, v, w⟩ h
    have hx1 : P.inputs k ⬝ᵥ u = 1 := h.1
    have hw_le : P.intermediates k ⬝ᵥ w ≤ 1 := by
      have hk := h.2.2.1 k; rw [hx1] at hk; linarith
    have hv_le : P.outputs k ⬝ᵥ v ≤ 1 := by
      have hk := h.2.1 k; rw [hx1] at hk; linarith
    refine ⟨fun i _ ↦ ⟨h.2.2.2.2.1 i, ?_⟩, fun r _ ↦ ⟨h.2.2.2.2.2.1 r, ?_⟩,
      fun d _ ↦ ⟨h.2.2.2.2.2.2 d, ?_⟩⟩
    · have ht : P.inputs k i * u i ≤ P.inputs k ⬝ᵥ u :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hxk j))
          (le_trans hε (h.2.2.2.2.1 j))) (Finset.mem_univ i)
      rw [hx1] at ht; exact (le_div_iff₀' (hxk i)).mpr ht
    · have ht : P.outputs k r * v r ≤ P.outputs k ⬝ᵥ v :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hyk j))
          (le_trans hε (h.2.2.2.2.2.1 j))) (Finset.mem_univ r)
      exact (le_div_iff₀' (hyk r)).mpr (le_trans ht hv_le)
    · have ht : P.intermediates k d * w d ≤ P.intermediates k ⬝ᵥ w :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hzk j))
          (le_trans hε (h.2.2.2.2.2.2 j))) (Finset.mem_univ d)
      exact (le_div_iff₀' (hzk d)).mpr (le_trans ht hw_le)
  have hS_closed : IsClosed S := by
    let fU : ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) → Fin m → ℝ := Prod.fst
    let fV : ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) → Fin s → ℝ := fun q ↦ q.2.1
    let fW : ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) → Fin p → ℝ := fun q ↦ q.2.2
    have hfU : Continuous fU := continuous_fst
    have hfV : Continuous fV := continuous_fst.comp continuous_snd
    have hfW : Continuous fW := continuous_snd.comp continuous_snd
    have hdotU : ∀ j, Continuous fun q ↦ P.inputs j ⬝ᵥ fU q := fun j ↦ by
      change Continuous fun q ↦ ∑ i, P.inputs j i * fU q i
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp hfU)
    have hdotV : ∀ j, Continuous fun q ↦ P.outputs j ⬝ᵥ fV q := fun j ↦ by
      change Continuous fun q ↦ ∑ r, P.outputs j r * fV q r
      exact continuous_finsetSum Finset.univ fun r _ ↦
        continuous_const.mul ((continuous_apply r).comp hfV)
    have hdotW : ∀ j, Continuous fun q ↦ P.intermediates j ⬝ᵥ fW q := fun j ↦ by
      change Continuous fun q ↦ ∑ d, P.intermediates j d * fW q d
      exact continuous_finsetSum Finset.univ fun d _ ↦
        continuous_const.mul ((continuous_apply d).comp hfW)
    have h1 : IsClosed { q | P.inputs k ⬝ᵥ fU q = 1 } :=
      isClosed_eq (hdotU k) continuous_const
    have h2 : IsClosed { q | ∀ j, P.outputs j ⬝ᵥ fV q - P.inputs j ⬝ᵥ fU q ≤ 0 } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le ((hdotV j).sub (hdotU j)) continuous_const
    have h3 : IsClosed { q | ∀ j, P.intermediates j ⬝ᵥ fW q - P.inputs j ⬝ᵥ fU q ≤ 0 } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le ((hdotW j).sub (hdotU j)) continuous_const
    have h4 : IsClosed { q | ∀ j, P.outputs j ⬝ᵥ fV q - P.intermediates j ⬝ᵥ fW q ≤ 0 } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦ isClosed_le ((hdotV j).sub (hdotW j)) continuous_const
    have h5 : IsClosed { q | ∀ i, ε ≤ fU q i } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp hfU)
    have h6 : IsClosed { q | ∀ r, ε ≤ fV q r } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r ↦ isClosed_le continuous_const ((continuous_apply r).comp hfV)
    have h7 : IsClosed { q | ∀ d, ε ≤ fW q d } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun d ↦ isClosed_le continuous_const ((continuous_apply d).comp hfW)
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
  have hbox_compact : IsCompact (boxU ×ˢ (boxV ×ˢ boxW)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨(u₀, v₀, w₀), h₀⟩
  have hcont :
      ContinuousOn (fun q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) ↦
        ccrLinearObj P.outputs k q.2.1) S := by
    refine Continuous.continuousOn ?_
    change Continuous fun q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) ↦
      ∑ r, P.outputs k r * q.2.1 r
    exact continuous_finsetSum Finset.univ fun r _ ↦
      continuous_const.mul ((continuous_apply r).comp (continuous_fst.comp continuous_snd))
  obtain ⟨⟨u_opt, v_opt, w_opt⟩, hmem, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont
  refine ⟨u_opt, v_opt, w_opt, hmem, ?_⟩
  have hrange_ne :
      { val | ∃ u v w, P.IsRelationalLinearFeasible k ε u v w ∧
        val = ccrLinearObj P.outputs k v }.Nonempty :=
    ⟨ccrLinearObj P.outputs k v_opt, u_opt, v_opt, w_opt, hmem, rfl⟩
  rw [relationalLinearEfficiency_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨u_opt, v_opt, w_opt, hmem, rfl⟩
    exact ⟨ccrLinearObj P.outputs k v_opt,
      by rintro _ ⟨u, v, w, hf, rfl⟩; exact hmax (show (u, v, w) ∈ S from hf)⟩
  · exact csSup_le hrange_ne
      (by rintro _ ⟨u, v, w, hf, rfl⟩; exact hmax (show (u, v, w) ∈ S from hf))

private lemma IsRelationalFractionalFeasible.mono {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {ε₁ ε₂ : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (hε : ε₁ ≤ ε₂) (h : P.IsRelationalFractionalFeasible ε₂ u v w) :
    P.IsRelationalFractionalFeasible ε₁ u v w :=
  ⟨h.1, fun i ↦ le_trans hε (h.2.1 i), fun r ↦ le_trans hε (h.2.2.1 r),
    fun d ↦ le_trans hε (h.2.2.2 d)⟩

private lemma IsRelationalLinearFeasible.mono {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {ε₁ ε₂ : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (hε : ε₁ ≤ ε₂) (h : P.IsRelationalLinearFeasible k ε₂ u v w) :
    P.IsRelationalLinearFeasible k ε₁ u v w :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i ↦ le_trans hε (h.2.2.2.2.1 i),
    fun r ↦ le_trans hε (h.2.2.2.2.2.1 r), fun d ↦ le_trans hε (h.2.2.2.2.2.2 d)⟩

private lemma IsRelationalLinearFeasible.convex_comb {n m p s : ℕ}
    {P : TwoStageNetwork n m p s} {k : Fin n} {ε₀ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u₁ u₀ : Fin m → ℝ} {v₁ v₀ : Fin s → ℝ} {w₁ w₀ : Fin p → ℝ}
    (h₁ : P.IsRelationalLinearFeasible k 0 u₁ v₁ w₁)
    (h₂ : P.IsRelationalLinearFeasible k ε₀ u₀ v₀ w₀) :
    P.IsRelationalLinearFeasible k (t * ε₀) ((1 - t) • u₁ + t • u₀)
      ((1 - t) • v₁ + t • v₀) ((1 - t) • w₁ + t • w₀) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun d ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul_right', dotProduct_smul_right', h₁.1, h₂.1]
    ring
  · rw [dotProduct_add, dotProduct_add, dotProduct_smul_right', dotProduct_smul_right',
      dotProduct_smul_right', dotProduct_smul_right']
    have hle1 : (1 - t) * (P.outputs j ⬝ᵥ v₁) ≤ (1 - t) * (P.inputs j ⬝ᵥ u₁) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₁.2.1 j)) h1t
    have hle2 : t * (P.outputs j ⬝ᵥ v₀) ≤ t * (P.inputs j ⬝ᵥ u₀) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₂.2.1 j)) ht0
    linarith
  · rw [dotProduct_add, dotProduct_add, dotProduct_smul_right', dotProduct_smul_right',
      dotProduct_smul_right', dotProduct_smul_right']
    have hle1 : (1 - t) * (P.intermediates j ⬝ᵥ w₁) ≤ (1 - t) * (P.inputs j ⬝ᵥ u₁) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₁.2.2.1 j)) h1t
    have hle2 : t * (P.intermediates j ⬝ᵥ w₀) ≤ t * (P.inputs j ⬝ᵥ u₀) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₂.2.2.1 j)) ht0
    linarith
  · rw [dotProduct_add, dotProduct_add, dotProduct_smul_right', dotProduct_smul_right',
      dotProduct_smul_right', dotProduct_smul_right']
    have hle1 : (1 - t) * (P.outputs j ⬝ᵥ v₁) ≤ (1 - t) * (P.intermediates j ⬝ᵥ w₁) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₁.2.2.2.1 j)) h1t
    have hle2 : t * (P.outputs j ⬝ᵥ v₀) ≤ t * (P.intermediates j ⬝ᵥ w₀) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₂.2.2.2.1 j)) ht0
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle1 : 0 ≤ (1 - t) * u₁ i := mul_nonneg h1t (h₁.2.2.2.2.1 i)
    have hle2 : t * ε₀ ≤ t * u₀ i := mul_le_mul_of_nonneg_left (h₂.2.2.2.2.1 i) ht0
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle1 : 0 ≤ (1 - t) * v₁ r := mul_nonneg h1t (h₁.2.2.2.2.2.1 r)
    have hle2 : t * ε₀ ≤ t * v₀ r := mul_le_mul_of_nonneg_left (h₂.2.2.2.2.2.1 r) ht0
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle1 : 0 ≤ (1 - t) * w₁ d := mul_nonneg h1t (h₁.2.2.2.2.2.2 d)
    have hle2 : t * ε₀ ≤ t * w₀ d := mul_le_mul_of_nonneg_left (h₂.2.2.2.2.2.2 d) ht0
    linarith

private lemma relationalInputs_dotProduct_pos {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {u : Fin m → ℝ} (hx_all_pos : ∀ j i, 0 < P.inputs j i)
    (hxk : P.inputs k ⬝ᵥ u = 1) (hu : ∀ i, 0 ≤ u i) (j : Fin n) :
    0 < P.inputs j ⬝ᵥ u := by
  have hex : ∃ i₀, 0 < u i₀ := by
    by_contra hnone
    push Not at hnone
    have hzero : P.inputs k ⬝ᵥ u = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have : u i = 0 := le_antisymm (hnone i) (hu i)
      simp [this]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hx_all_pos j i)) (hu i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hx_all_pos j i₀) hi₀⟩

private lemma relationalIntermediates_dotProduct_pos {n m p s : ℕ} [Nonempty (Fin p)]
    {P : TwoStageNetwork n m p s} {ε : ℝ} {w : Fin p → ℝ}
    (hz_all_pos : ∀ j d, 0 < P.intermediates j d) (hε : 0 < ε) (hw : ∀ d, ε ≤ w d) (j : Fin n) :
    0 < P.intermediates j ⬝ᵥ w := by
  obtain ⟨d₀⟩ := ‹Nonempty (Fin p)›
  exact Finset.sum_pos
    (fun d _ ↦ mul_pos (hz_all_pos j d) (lt_of_lt_of_le hε (hw d)))
    ⟨d₀, Finset.mem_univ d₀⟩

/-- Monotonicity of linearized relational network efficiency (`Model 6`) with respect to `ε`:
if `ε₁ ≤ ε₂` and `Model 6` is feasible at `ε₂`, then
`P.relationalLinearEfficiency k ε₂ ≤ P.relationalLinearEfficiency k ε₁`. -/
theorem relationalLinearEfficiency_antitone {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hfeas : ∃ u v w, P.IsRelationalLinearFeasible k ε₂ u v w) :
    P.relationalLinearEfficiency k ε₂ ≤ P.relationalLinearEfficiency k ε₁ := by
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  have hne₂ :
      { val | ∃ u v w, P.IsRelationalLinearFeasible k ε₂ u v w ∧
        val = ccrLinearObj P.outputs k v }.Nonempty := ⟨_, u₀, v₀, w₀, h₀, rfl⟩
  have hbdd₁ :
      BddAbove { val | ∃ u v w, P.IsRelationalLinearFeasible k ε₁ u v w ∧
        val = ccrLinearObj P.outputs k v } :=
    ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩
  rw [relationalLinearEfficiency_def, relationalLinearEfficiency_def]
  refine csSup_le hne₂ ?_
  rintro val ⟨u, v, w, hf, rfl⟩
  exact le_csSup hbdd₁ ⟨u, v, w, hf.mono hε, rfl⟩

/-- Monotonicity of fractional relational network efficiency (`Model 5`) with respect to `ε`:
if `ε₁ ≤ ε₂` and `Model 5` is feasible at `ε₂`, then
`P.relationalEfficiency k ε₂ ≤ P.relationalEfficiency k ε₁`. -/
theorem relationalEfficiency_antitone {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hfeas : ∃ u v w, P.IsRelationalFractionalFeasible ε₂ u v w) :
    P.relationalEfficiency k ε₂ ≤ P.relationalEfficiency k ε₁ := by
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  have hne₂ :
      { val | ∃ u v w, P.IsRelationalFractionalFeasible ε₂ u v w ∧
        val = P.overallRatio k u v }.Nonempty := ⟨_, u₀, v₀, w₀, h₀, rfl⟩
  have hbdd₁ :
      BddAbove { val | ∃ u v w, P.IsRelationalFractionalFeasible ε₁ u v w ∧
        val = P.overallRatio k u v } :=
    ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.toOverallCcr.ratio_le_one k⟩
  rw [relationalEfficiency_def, relationalEfficiency_def]
  refine csSup_le hne₂ ?_
  rintro val ⟨u, v, w, hf, rfl⟩
  exact le_csSup hbdd₁ ⟨u, v, w, hf.mono hε, rfl⟩

/-- Right-hand infinitesimal limit for linearized relational network efficiency (`Model 6`):
as `ε → 0⁺`, `P.relationalLinearEfficiency k ε` converges to `P.relationalLinearEfficiency k 0`. -/
theorem tendsto_relationalLinearEfficiency_nhdsGT_zero {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n}
    (hxk : ∀ i, 0 < P.inputs k i) (hzk : ∀ d, 0 < P.intermediates k d)
    (hyk : ∀ r, 0 < P.outputs k r)
    (hfeas_pos : ∃ ε₀ > 0, ∃ u v w, P.IsRelationalLinearFeasible k ε₀ u v w) :
    Filter.Tendsto (fun ε ↦ P.relationalLinearEfficiency k ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.relationalLinearEfficiency k 0)) := by
  obtain ⟨ε₀, hε₀_pos, u₀, v₀, w₀, h₀⟩ := hfeas_pos
  have hfeas₀ : ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w :=
    ⟨u₀, v₀, w₀, h₀.mono hε₀_pos.le⟩
  obtain ⟨u_opt, v_opt, w_opt, hopt, hopt_eq⟩ :=
    P.exists_isOptimal_relationalLinear hxk hzk hyk le_rfl hfeas₀
  let g : ℝ → ℝ := fun ε ↦
    (1 - ε / ε₀) * P.relationalLinearEfficiency k 0 + (ε / ε₀) * ccrLinearObj P.outputs k v₀
  have hg_cont : Continuous g := by
    refine Continuous.add (Continuous.mul ?_ continuous_const)
      (Continuous.mul (continuous_id.div_const ε₀) continuous_const)
    exact continuous_const.sub (continuous_id.div_const ε₀)
  have hg_tendsto :
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.relationalLinearEfficiency k 0)) := by
    have hg0 : g 0 = P.relationalLinearEfficiency k 0 := by simp [g]
    rw [← hg0]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : Set.Ioc (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT hε₀_pos
  have h_lower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      g ε ≤ P.relationalLinearEfficiency k ε := by
    filter_upwards [hmem] with ε hε
    have ht0 : 0 ≤ ε / ε₀ := div_nonneg hε.1.le hε₀_pos.le
    have ht1 : ε / ε₀ ≤ 1 := (div_le_one hε₀_pos).mpr hε.2
    have ht_feas := hopt.convex_comb ht0 ht1 h₀
    rw [div_mul_cancel₀ ε hε₀_pos.ne'] at ht_feas
    have hbdd :
        BddAbove { val | ∃ u v w, P.IsRelationalLinearFeasible k ε u v w ∧
          val = ccrLinearObj P.outputs k v } :=
      ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩
    have hobj : ccrLinearObj P.outputs k ((1 - ε / ε₀) • v_opt + (ε / ε₀) • v₀) = g ε := by
      rw [ccrLinearObj_def, dotProduct_add, dotProduct_smul_right', dotProduct_smul_right']
      change (1 - ε / ε₀) * ccrLinearObj P.outputs k v_opt +
        (ε / ε₀) * ccrLinearObj P.outputs k v₀ = g ε
      rw [hopt_eq]
    rw [relationalLinearEfficiency_def, ← hobj]
    exact le_csSup hbdd ⟨_, _, _, ht_feas, rfl⟩
  have h_upper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      P.relationalLinearEfficiency k ε ≤ P.relationalLinearEfficiency k 0 := by
    filter_upwards [hmem] with ε hε
    exact P.relationalLinearEfficiency_antitone hε.1.le ⟨u₀, v₀, w₀, h₀.mono hε.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tendsto tendsto_const_nhds h_lower h_upper

/-- Right-hand infinitesimal limit for fractional relational network efficiency (`Model 5`):
as `ε → 0⁺`, `P.relationalEfficiency k ε` converges to `P.relationalEfficiency k 0`. -/
theorem tendsto_relationalEfficiency_nhdsGT_zero {n m p s : ℕ} [Nonempty (Fin p)]
    (P : TwoStageNetwork n m p s) {k : Fin n}
    (hx_all_pos : ∀ j i, 0 < P.inputs j i)
    (hz_all_pos : ∀ j d, 0 < P.intermediates j d)
    (hyk : ∀ r, 0 < P.outputs k r)
    (hfeas_pos : ∃ ε₀ > 0, ∃ u v w, P.IsRelationalLinearFeasible k ε₀ u v w) :
    Filter.Tendsto (fun ε ↦ P.relationalEfficiency k ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.relationalEfficiency k 0)) := by
  obtain ⟨ε₀, hε₀_pos, u₀, v₀, w₀, h₀⟩ := hfeas_pos
  have hfeas₀ : ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w :=
    ⟨u₀, v₀, w₀, h₀.mono hε₀_pos.le⟩
  have heq0 : P.relationalLinearEfficiency k 0 = P.relationalEfficiency k 0 :=
    P.relationalLinearEfficiency_eq_relationalEfficiency_of_zero hx_all_pos hz_all_pos hfeas₀
  rw [← heq0]
  have hmem : Set.Ioc (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT hε₀_pos
  have h_lower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      P.relationalLinearEfficiency k ε ≤ P.relationalEfficiency k ε := by
    filter_upwards [hmem] with ε hε
    have h₀_eps : P.IsRelationalLinearFeasible k ε u₀ v₀ w₀ := h₀.mono hε.2
    have hne :
        { val | ∃ u v w, P.IsRelationalLinearFeasible k ε u v w ∧
          val = ccrLinearObj P.outputs k v }.Nonempty := ⟨_, u₀, v₀, w₀, h₀_eps, rfl⟩
    have hbdd :
        BddAbove { val | ∃ u v w, P.IsRelationalFractionalFeasible ε u v w ∧
          val = P.overallRatio k u v } :=
      ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.toOverallCcr.ratio_le_one k⟩
    rw [relationalLinearEfficiency_def, relationalEfficiency_def]
    refine csSup_le hne ?_
    rintro val ⟨u, v, w, hlin, rfl⟩
    have hx_u : ∀ j, 0 < P.inputs j ⬝ᵥ u :=
      relationalInputs_dotProduct_pos hx_all_pos hlin.1
        fun i ↦ le_trans hε.1.le (hlin.2.2.2.2.1 i)
    have hz_w : ∀ j, 0 < P.intermediates j ⬝ᵥ w :=
      relationalIntermediates_dotProduct_pos hz_all_pos hε.1 hlin.2.2.2.2.2.2
    obtain ⟨hf, heq⟩ := hlin.toFractional hx_u hz_w
    rw [← heq]
    exact le_csSup hbdd ⟨u, v, w, hf, rfl⟩
  have h_upper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      P.relationalEfficiency k ε ≤ P.relationalLinearEfficiency k 0 := by
    filter_upwards [hmem] with ε hε
    have h₀_eps : P.IsRelationalLinearFeasible k ε u₀ v₀ w₀ := h₀.mono hε.2
    have hx_u₀ : ∀ j, 0 < P.inputs j ⬝ᵥ u₀ :=
      relationalInputs_dotProduct_pos hx_all_pos h₀_eps.1
        fun i ↦ le_trans hε.1.le (h₀_eps.2.2.2.2.1 i)
    have hz_w₀ : ∀ j, 0 < P.intermediates j ⬝ᵥ w₀ :=
      relationalIntermediates_dotProduct_pos hz_all_pos hε.1 h₀_eps.2.2.2.2.2.2
    have hf_eps : P.IsRelationalFractionalFeasible ε u₀ v₀ w₀ :=
      (h₀_eps.toFractional hx_u₀ hz_w₀).1
    rw [heq0]
    exact P.relationalEfficiency_antitone hε.1.le ⟨u₀, v₀, w₀, hf_eps⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (P.tendsto_relationalLinearEfficiency_nhdsGT_zero (hx_all_pos k) (hz_all_pos k) hyk
      ⟨ε₀, hε₀_pos, u₀, v₀, w₀, h₀⟩)
    tendsto_const_nhds h_lower h_upper

end Model5AndModel6

end TwoStageNetwork

end Papers.arxiv_2206_01561
