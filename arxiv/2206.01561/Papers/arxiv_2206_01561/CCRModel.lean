module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Conventional CCR Data Envelopment Analysis (Model 1 and Definition 1)

This module formalizes the conventional Charnes--Cooper--Rhodes (CCR) fractional and linearized
DEA models (`Model 1`, `\label{itm:Model1}`, `\label{Model1}`) and efficiency classification
(`Definition 1`, `\label{itm: Def 1}`) from Section 2 (`\label{itm:Twostagemodel}`) of Awadh Pratap
Singh and Shiv Prasad Yadav, *A Two-stage Network Data Envelopment Analysis: An Education Sector
Application* (`arXiv:2206.01561`).

## Main declarations

- `Papers.«arxiv-2206.01561».IsCcrFractionalFeasible`,
  `Papers.«arxiv-2206.01561».ccrFractionalObj`,
  `Papers.«arxiv-2206.01561».ccrEfficiency`: fractional CCR DEA feasibility, objective ratio, and
  optimal value $E_k^*$.
- `Papers.«arxiv-2206.01561».IsCcrLinearFeasible`,
  `Papers.«arxiv-2206.01561».ccrLinearObj`,
  `Papers.«arxiv-2206.01561».ccrLinearEfficiency`: Charnes--Cooper linearized CCR program and its
  optimal value.
- `Papers.«arxiv-2206.01561».IsCcrEfficient`,
  `Papers.«arxiv-2206.01561».IsCcrInefficient`: CCR-efficient ($E_k^* = 1$) and CCR-inefficient
  ($E_k^* < 1$) DMU predicates (`Definition 1`).
- `Papers.«arxiv-2206.01561».ccrEfficiency_mem_Ioc`,
  `Papers.«arxiv-2206.01561».ccrLinearEfficiency_eq_ccrEfficiency_of_zero`,
  `Papers.«arxiv-2206.01561».exists_isOptimal_ccrLinear`,
  `Papers.«arxiv-2206.01561».ccrLinearEfficiency_le_of_dualCertificate`,
  `Papers.«arxiv-2206.01561».ccrLinearEfficiency_antitone`,
  `Papers.«arxiv-2206.01561».ccrEfficiency_antitone`,
  `Papers.«arxiv-2206.01561».tendsto_ccrLinearEfficiency_nhdsGT_zero`,
  `Papers.«arxiv-2206.01561».tendsto_ccrEfficiency_nhdsGT_zero`: boundedness in $(0, 1]$,
  Charnes--Cooper equivalence, compactness attainment, envelopment weak-duality upper bounds,
  monotonicity in $\varepsilon$, and right-hand infinitesimal limits as $\varepsilon \to 0^+$.

## Source correspondence

- Section 2 (`Network_DEA_Crisp.tex:100-119`):
  - Model 1 (`\label{itm:Model1}`, `\label{Model1}`, lines 105--113):
    `IsCcrFractionalFeasible`, `ccrFractionalObj`, `ccrEfficiency`,
    `IsCcrLinearFeasible`, `ccrLinearEfficiency`.
  - Definition 1 (`\label{itm: Def 1}`, lines 117--119):
    `IsCcrEfficient`, `IsCcrInefficient`, `ccrEfficiency_mem_Ioc`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

open Finset

section Positivity

private lemma dotProduct_pos_of_pos_of_le {d : ℕ} [Nonempty (Fin d)] {a w : Fin d → ℝ} {ε : ℝ}
    (ha : ∀ i, 0 < a i) (hε : 0 < ε) (hw : ∀ i, ε ≤ w i) : 0 < a ⬝ᵥ w := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty (Fin d)›
  refine Finset.sum_pos (fun i _ ↦ mul_pos (ha i) (lt_of_lt_of_le hε (hw i))) ?_
  exact ⟨i₀, Finset.mem_univ i₀⟩

private lemma dotProduct_nonneg_of_nonneg {d : ℕ} {a w : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ a ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hw i)

private lemma dotProduct_smul_right {d : ℕ} (a w : Fin d → ℝ) (t : ℝ) :
    a ⬝ᵥ (t • w) = t * (a ⬝ᵥ w) := by
  simp [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end Positivity

section Model1

/-- Fractional CCR DEA feasibility (Model 1) with multiplier floor `ε`.

Every DMU `j` has strictly positive weighted input `x j ⬝ᵥ u > 0` (guarding division),
output-to-input ratio `(y j ⬝ᵥ v) / (x j ⬝ᵥ u) ≤ 1`, and multipliers `u i ≥ ε` and `v r ≥ ε`. -/
def IsCcrFractionalFeasible {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) : Prop :=
  (∀ j, 0 < x j ⬝ᵥ u ∧ (y j ⬝ᵥ v) / (x j ⬝ᵥ u) ≤ 1) ∧ (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r)

lemma isCcrFractionalFeasible_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) :
    IsCcrFractionalFeasible x y ε u v =
      ((∀ j, 0 < x j ⬝ᵥ u ∧ (y j ⬝ᵥ v) / (x j ⬝ᵥ u) ≤ 1) ∧
        (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r)) := rfl

@[simp, grind =]
lemma isCcrFractionalFeasible_iff {n m s : ℕ} {x : Fin n → Fin m → ℝ} {y : Fin n → Fin s → ℝ}
    {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} :
    IsCcrFractionalFeasible x y ε u v ↔
      (∀ j, 0 < x j ⬝ᵥ u ∧ (y j ⬝ᵥ v) / (x j ⬝ᵥ u) ≤ 1) ∧
        (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) := .rfl

/-- Weighted input positivity from fractional CCR feasibility. -/
theorem IsCcrFractionalFeasible.input_pos {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) (j : Fin n) : 0 < x j ⬝ᵥ u := (h.1 j).1

/-- Ratio bound `≤ 1` from fractional CCR feasibility. -/
theorem IsCcrFractionalFeasible.ratio_le_one {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) (j : Fin n) :
    (y j ⬝ᵥ v) / (x j ⬝ᵥ u) ≤ 1 := (h.1 j).2

/-- Linearized inequality `y j ⬝ᵥ v ≤ x j ⬝ᵥ u` from fractional CCR feasibility. -/
theorem IsCcrFractionalFeasible.output_le_input {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) (j : Fin n) : y j ⬝ᵥ v ≤ x j ⬝ᵥ u :=
  (div_le_one (h.input_pos j)).mp (h.ratio_le_one j)

/-- Input-weight lower bound `ε ≤ u i` from fractional CCR feasibility. -/
theorem IsCcrFractionalFeasible.le_u {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) (i : Fin m) : ε ≤ u i := h.2.1 i

/-- Output-weight lower bound `ε ≤ v r` from fractional CCR feasibility. -/
theorem IsCcrFractionalFeasible.le_v {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) (r : Fin s) : ε ≤ v r := h.2.2 r

/-- Fractional CCR objective ratio $E_k(u, v) = (\sum_r y_{rk} v_r) / (\sum_i x_{ik} u_i)$. -/
noncomputable def ccrFractionalObj {n m s : ℕ} (x : Fin n → Fin m → ℝ)
    (y : Fin n → Fin s → ℝ) (k : Fin n) (u : Fin m → ℝ) (v : Fin s → ℝ) : ℝ :=
  (y k ⬝ᵥ v) / (x k ⬝ᵥ u)

lemma ccrFractionalObj_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (u : Fin m → ℝ) (v : Fin s → ℝ) :
    ccrFractionalObj x y k u v = (y k ⬝ᵥ v) / (x k ⬝ᵥ u) := rfl

@[simp, grind =]
lemma ccrFractionalObj_smul {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) {t : ℝ} (ht : t ≠ 0) (u : Fin m → ℝ) (v : Fin s → ℝ) :
    ccrFractionalObj x y k (t • u) (t • v) = ccrFractionalObj x y k u v := by
  simp [ccrFractionalObj, mul_div_mul_left _ _ ht]

/-- Fractional CCR objective is bounded above by `1` at any feasible multiplier pair. -/
theorem ccrFractionalObj_le_one {n m s : ℕ} {x : Fin n → Fin m → ℝ} {y : Fin n → Fin s → ℝ}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) : ccrFractionalObj x y k u v ≤ 1 :=
  h.ratio_le_one k

/-- Fractional CCR objective is nonneg when outputs and multipliers are nonneg. -/
theorem ccrFractionalObj_nonneg {n m s : ℕ} {x : Fin n → Fin m → ℝ} {y : Fin n → Fin s → ℝ}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (hy : ∀ r, 0 ≤ y k r) (hε : 0 ≤ ε) (h : IsCcrFractionalFeasible x y ε u v) :
    0 ≤ ccrFractionalObj x y k u v :=
  div_nonneg (dotProduct_nonneg_of_nonneg hy fun r ↦ le_trans hε (h.le_v r))
    (le_of_lt (h.input_pos k))

/-- Fractional CCR objective is strictly positive when `s` is nonempty, outputs are positive, and
multipliers are positive. -/
theorem ccrFractionalObj_pos {n m s : ℕ} [Nonempty (Fin s)] {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (hy : ∀ r, 0 < y k r) (hε : 0 < ε) (h : IsCcrFractionalFeasible x y ε u v) :
    0 < ccrFractionalObj x y k u v :=
  div_pos (dotProduct_pos_of_pos_of_le hy hε h.le_v) (h.input_pos k)

/-- Set of achievable fractional CCR objective values for `DMU_k`. -/
def ccrFractionalRange {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) : Set ℝ :=
  { val | ∃ u v, IsCcrFractionalFeasible x y ε u v ∧ val = ccrFractionalObj x y k u v }

/-- Optimal fractional CCR efficiency $E_k^*$ (`Model 1`, `Definition 1`). -/
noncomputable def ccrEfficiency {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) : ℝ :=
  sSup (ccrFractionalRange x y k ε)

lemma ccrEfficiency_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) :
    ccrEfficiency x y k ε = sSup (ccrFractionalRange x y k ε) := rfl

/-- Boundedness above by `1` of the fractional CCR efficiency range. -/
theorem bddAbove_ccrFractionalRange {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) : BddAbove (ccrFractionalRange x y k ε) :=
  ⟨1, by rintro val ⟨u, v, hfeas, rfl⟩; exact ccrFractionalObj_le_one hfeas⟩

/-- When the fractional CCR model is feasible with positive outputs and `0 < ε`, the optimal CCR
efficiency $E_k^*$ lies in `(0, 1]` (`Definition 1`). -/
theorem ccrEfficiency_mem_Ioc {n m s : ℕ} [Nonempty (Fin s)] {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε : ℝ}
    (hy : ∀ r, 0 < y k r) (hε : 0 < ε)
    (hfeas : ∃ u v, IsCcrFractionalFeasible x y ε u v) :
    ccrEfficiency x y k ε ∈ Set.Ioc 0 1 := by
  obtain ⟨u₀, v₀, h₀⟩ := hfeas
  have hne : (ccrFractionalRange x y k ε).Nonempty := ⟨_, u₀, v₀, h₀, rfl⟩
  have hbdd := bddAbove_ccrFractionalRange x y k ε
  rw [ccrEfficiency_def]
  refine ⟨lt_of_lt_of_le (ccrFractionalObj_pos hy hε h₀) ?_, ?_⟩
  · exact le_csSup hbdd ⟨u₀, v₀, h₀, rfl⟩
  · exact csSup_le hne (by rintro val ⟨u, v, hf, rfl⟩; exact ccrFractionalObj_le_one hf)

/-- `DMU_k` is CCR-efficient when it is feasible and $E_k^* = 1$ (`Definition 1`). -/
def IsCcrEfficient {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) : Prop :=
  (∃ u v, IsCcrFractionalFeasible x y ε u v) ∧ ccrEfficiency x y k ε = 1

/-- `DMU_k` is CCR-inefficient when it is feasible and $E_k^* < 1$ (`Definition 1`). -/
def IsCcrInefficient {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) : Prop :=
  (∃ u v, IsCcrFractionalFeasible x y ε u v) ∧ ccrEfficiency x y k ε < 1

lemma isCcrEfficient_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) :
    IsCcrEfficient x y k ε =
      ((∃ u v, IsCcrFractionalFeasible x y ε u v) ∧ ccrEfficiency x y k ε = 1) := rfl

lemma isCcrInefficient_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) :
    IsCcrInefficient x y k ε =
      ((∃ u v, IsCcrFractionalFeasible x y ε u v) ∧ ccrEfficiency x y k ε < 1) := rfl

/-- Any feasible DMU is either CCR-efficient or CCR-inefficient (`Definition 1`). -/
theorem isCcrEfficient_or_isCcrInefficient {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε : ℝ}
    (hfeas : ∃ u v, IsCcrFractionalFeasible x y ε u v) :
    IsCcrEfficient x y k ε ∨ IsCcrInefficient x y k ε := by
  obtain ⟨u₀, v₀, h₀⟩ := hfeas
  have hle : ccrEfficiency x y k ε ≤ 1 := by
    rw [ccrEfficiency_def]
    exact csSup_le ⟨_, u₀, v₀, h₀, rfl⟩
      (by rintro val ⟨u, v, hf, rfl⟩; exact ccrFractionalObj_le_one hf)
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Or.inl ⟨⟨u₀, v₀, h₀⟩, heq⟩
  · exact Or.inr ⟨⟨u₀, v₀, h₀⟩, hlt⟩

/-- Charnes--Cooper linearized CCR DEA feasibility for `DMU_k`. -/
def IsCcrLinearFeasible {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) : Prop :=
  x k ⬝ᵥ u = 1 ∧ (∀ j, y j ⬝ᵥ v - x j ⬝ᵥ u ≤ 0) ∧ (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r)

lemma isCcrLinearFeasible_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) :
    IsCcrLinearFeasible x y k ε u v =
      (x k ⬝ᵥ u = 1 ∧ (∀ j, y j ⬝ᵥ v - x j ⬝ᵥ u ≤ 0) ∧
        (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r)) := rfl

@[simp, grind =]
lemma isCcrLinearFeasible_iff {n m s : ℕ} {x : Fin n → Fin m → ℝ} {y : Fin n → Fin s → ℝ}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} :
    IsCcrLinearFeasible x y k ε u v ↔
      x k ⬝ᵥ u = 1 ∧ (∀ j, y j ⬝ᵥ v - x j ⬝ᵥ u ≤ 0) ∧
        (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) := .rfl

/-- Linearized CCR objective $\sum_{r=1}^s y_{rk} v_r$. -/
def ccrLinearObj {n s : ℕ} (y : Fin n → Fin s → ℝ) (k : Fin n) (v : Fin s → ℝ) : ℝ :=
  y k ⬝ᵥ v

lemma ccrLinearObj_def {n s : ℕ} (y : Fin n → Fin s → ℝ) (k : Fin n) (v : Fin s → ℝ) :
    ccrLinearObj y k v = y k ⬝ᵥ v := rfl

/-- Optimal value of the linearized CCR LP for `DMU_k`. -/
noncomputable def ccrLinearEfficiency {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) : ℝ :=
  sSup { val | ∃ u v, IsCcrLinearFeasible x y k ε u v ∧ val = ccrLinearObj y k v }

lemma ccrLinearEfficiency_def {n m s : ℕ} (x : Fin n → Fin m → ℝ) (y : Fin n → Fin s → ℝ)
    (k : Fin n) (ε : ℝ) :
    ccrLinearEfficiency x y k ε =
      sSup { val | ∃ u v, IsCcrLinearFeasible x y k ε u v ∧ val = ccrLinearObj y k v } := rfl

/-- Every feasible point of the linearized CCR program has objective at most `1`. -/
theorem ccrLinearObj_le_one {n m s : ℕ} {x : Fin n → Fin m → ℝ} {y : Fin n → Fin s → ℝ}
    {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrLinearFeasible x y k ε u v) : ccrLinearObj y k v ≤ 1 := by
  have h1 := h.2.1 k
  rw [h.1] at h1
  linarith [ccrLinearObj_def y k v]

/-- Any linearized CCR feasible solution with `0 < x j ⬝ᵥ u` for all `j` is also fractionally
feasible with identical objective value. -/
theorem IsCcrLinearFeasible.toFractional {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (hx_pos : ∀ j, 0 < x j ⬝ᵥ u) (h : IsCcrLinearFeasible x y k ε u v) :
    IsCcrFractionalFeasible x y ε u v ∧ ccrFractionalObj x y k u v = ccrLinearObj y k v := by
  refine ⟨⟨fun j ↦ ⟨hx_pos j, (div_le_one (hx_pos j)).mpr (sub_nonpos.mp (h.2.1 j))⟩,
    h.2.2⟩, ?_⟩
  simp [ccrFractionalObj, ccrLinearObj, h.1]

/-- Charnes--Cooper rescaling: any fractional CCR feasible point rescales by `t = (x k ⬝ᵥ u)⁻¹`
to a linearized CCR feasible point with floor `t * ε` and the same objective value. -/
theorem IsCcrFractionalFeasible.rescale_linear {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (h : IsCcrFractionalFeasible x y ε u v) :
    let t := (x k ⬝ᵥ u)⁻¹
    IsCcrLinearFeasible x y k (t * ε) (t • u) (t • v) ∧
      ccrLinearObj y k (t • v) = ccrFractionalObj x y k u v := by
  intro t
  have hxk : 0 < x k ⬝ᵥ u := h.input_pos k
  have ht : 0 < t := inv_pos.mpr hxk
  refine ⟨⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩, ?_⟩
  · rw [dotProduct_smul_right]
    exact inv_mul_cancel₀ (ne_of_gt hxk)
  · rw [dotProduct_smul_right, dotProduct_smul_right, ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (sub_nonpos.mpr (h.output_le_input j))
  · exact mul_le_mul_of_nonneg_left (h.le_u i) (le_of_lt ht)
  · exact mul_le_mul_of_nonneg_left (h.le_v r) (le_of_lt ht)
  · rw [ccrLinearObj, dotProduct_smul_right, ccrFractionalObj, div_eq_inv_mul]

/-- At `ε = 0`, if every `x j i > 0`, the linearized and fractional CCR efficiencies coincide. -/
theorem ccrLinearEfficiency_eq_ccrEfficiency_of_zero {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n}
    (hx_all_pos : ∀ j i, 0 < x j i)
    (hfeas : ∃ u v, IsCcrLinearFeasible x y k 0 u v) :
    ccrLinearEfficiency x y k 0 = ccrEfficiency x y k 0 := by
  have hpos_of_lin : ∀ u, x k ⬝ᵥ u = 1 → (∀ i, (0 : ℝ) ≤ u i) → ∀ j, 0 < x j ⬝ᵥ u := by
    intro u hxk hu j
    have hex : ∃ i₀, 0 < u i₀ := by
      by_contra hnone
      push Not at hnone
      have hzero : x k ⬝ᵥ u = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have : u i = 0 := le_antisymm (hnone i) (hu i)
        simp [this]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hx_all_pos j i)) (hu i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hx_all_pos j i₀) hi₀⟩
  obtain ⟨u₀, v₀, hlin₀⟩ := hfeas
  have hfrac₀ := (hlin₀.toFractional (hpos_of_lin u₀ hlin₀.1 hlin₀.2.2.1)).1
  have hne_lin :
      { val | ∃ u v, IsCcrLinearFeasible x y k 0 u v ∧ val = ccrLinearObj y k v }.Nonempty :=
    ⟨_, u₀, v₀, hlin₀, rfl⟩
  have hne_frac : (ccrFractionalRange x y k 0).Nonempty := ⟨_, u₀, v₀, hfrac₀, rfl⟩
  rw [ccrLinearEfficiency_def, ccrEfficiency_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_lin ?_
    rintro val ⟨u, v, hlin, rfl⟩
    obtain ⟨hf, heq⟩ := hlin.toFractional (hpos_of_lin u hlin.1 hlin.2.2.1)
    rw [← heq]
    exact le_csSup (bddAbove_ccrFractionalRange x y k 0) ⟨u, v, hf, rfl⟩
  · refine csSup_le hne_frac ?_
    rintro val ⟨u, v, hf, rfl⟩
    obtain ⟨hlin, heq⟩ := hf.rescale_linear
    simp only [mul_zero] at hlin
    rw [← heq]
    exact le_csSup ⟨1, by rintro _ ⟨u', v', hl', rfl⟩; exact ccrLinearObj_le_one hl'⟩
      ⟨_, _, hlin, rfl⟩

/-- Compactness attainment: when inputs `x k i` and outputs `y k r` of `DMU_k` are strictly
positive, `0 ≤ ε`, and the linearized CCR feasible set is nonempty, the optimal value
`ccrLinearEfficiency x y k ε` is attained by an optimal multiplier pair `(u*, v*)`. -/
theorem exists_isOptimal_ccrLinear {n m s : ℕ} {x : Fin n → Fin m → ℝ} {y : Fin n → Fin s → ℝ}
    {k : Fin n} {ε : ℝ} (hxk : ∀ i, 0 < x k i) (hyk : ∀ r, 0 < y k r) (hε : 0 ≤ ε)
    (hfeas : ∃ u v, IsCcrLinearFeasible x y k ε u v) :
    ∃ u v, IsCcrLinearFeasible x y k ε u v ∧
      ccrLinearObj y k v = ccrLinearEfficiency x y k ε := by
  let S : Set ((Fin m → ℝ) × (Fin s → ℝ)) := { p | IsCcrLinearFeasible x y k ε p.1 p.2 }
  let boxU : Set (Fin m → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc ε (1 / x k i)
  let boxV : Set (Fin s → ℝ) := Set.pi Set.univ fun r ↦ Set.Icc ε (1 / y k r)
  have hS_sub : S ⊆ boxU ×ˢ boxV := by
    rintro ⟨u, v⟩ h
    refine ⟨fun i _ ↦ ⟨h.2.2.1 i, ?_⟩, fun r _ ↦ ⟨h.2.2.2 r, ?_⟩⟩
    · have hterm : x k i * u i ≤ x k ⬝ᵥ u :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hxk j)) (le_trans hε (h.2.2.1 j)))
          (Finset.mem_univ i)
      rw [h.1] at hterm
      exact (le_div_iff₀' (hxk i)).mpr hterm
    · have hterm : y k r * v r ≤ y k ⬝ᵥ v :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hyk j)) (le_trans hε (h.2.2.2 j)))
          (Finset.mem_univ r)
      have hy_le : y k ⬝ᵥ v ≤ 1 := by
        have := h.2.1 k
        rw [h.1] at this
        linarith
      exact (le_div_iff₀' (hyk r)).mpr (le_trans hterm hy_le)
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { p : (Fin m → ℝ) × (Fin s → ℝ) | x k ⬝ᵥ p.1 = 1 } := by
      refine isClosed_eq ?_ continuous_const
      change Continuous (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ ∑ i, x k i * p.1 i)
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp continuous_fst)
    have h2 :
        IsClosed { p : (Fin m → ℝ) × (Fin s → ℝ) | ∀ j, y j ⬝ᵥ p.2 - x j ⬝ᵥ p.1 ≤ 0 } := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
      change Continuous (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦
        (∑ r, y j r * p.2 r) - ∑ i, x j i * p.1 i)
      exact (continuous_finsetSum Finset.univ fun r _ ↦
          continuous_const.mul ((continuous_apply r).comp continuous_snd)).sub
          (continuous_finsetSum Finset.univ fun i _ ↦
            continuous_const.mul ((continuous_apply i).comp continuous_fst))
    have h3 : IsClosed { p : (Fin m → ℝ) × (Fin s → ℝ) | ∀ i, ε ≤ p.1 i } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
    have h4 : IsClosed { p : (Fin m → ℝ) × (Fin s → ℝ) | ∀ r, ε ≤ p.2 r } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun r ↦
        isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)
    exact h1.inter (h2.inter (h3.inter h4))
  have hbox_compact : IsCompact (boxU ×ˢ boxV) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  obtain ⟨u₀, v₀, h₀⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨(u₀, v₀), h₀⟩
  have hcont : ContinuousOn (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ ccrLinearObj y k p.2) S := by
    refine Continuous.continuousOn ?_
    change Continuous (fun p : (Fin m → ℝ) × (Fin s → ℝ) ↦ ∑ r, y k r * p.2 r)
    exact continuous_finsetSum Finset.univ fun r _ ↦
      continuous_const.mul ((continuous_apply r).comp continuous_snd)
  obtain ⟨⟨u_opt, v_opt⟩, hmem, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont
  refine ⟨u_opt, v_opt, hmem, ?_⟩
  have hrange_ne :
      { val | ∃ u v, IsCcrLinearFeasible x y k ε u v ∧ val = ccrLinearObj y k v }.Nonempty :=
    ⟨ccrLinearObj y k v_opt, u_opt, v_opt, hmem, rfl⟩
  rw [ccrLinearEfficiency_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨u_opt, v_opt, hmem, rfl⟩
    exact ⟨ccrLinearObj y k v_opt,
      by rintro _ ⟨u, v, hf, rfl⟩; exact hmax (show (u, v) ∈ S from hf)⟩
  · exact csSup_le hrange_ne
      (by rintro _ ⟨u, v, hf, rfl⟩; exact hmax (show (u, v) ∈ S from hf))

/-- Weak-duality upper bound for linearized CCR DEA: any nonnegative envelopment vector `lam`
satisfying `∑ j, lam j * x j i ≤ theta * x k i` and `y k r ≤ ∑ j, lam j * y j r` certifies
`ccrLinearObj y k v ≤ theta` for every linearized CCR feasible `(u, v)` with `0 ≤ ε`. -/
theorem ccrLinearObj_le_of_dualCertificate {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε theta : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    {lam : Fin n → ℝ} (hε : 0 ≤ ε) (hlam : ∀ j, 0 ≤ lam j)
    (hx_cert : ∀ i, ∑ j, lam j * x j i ≤ theta * x k i)
    (hy_cert : ∀ r, y k r ≤ ∑ j, lam j * y j r)
    (hfeas : IsCcrLinearFeasible x y k ε u v) :
    ccrLinearObj y k v ≤ theta := by
  have hu : ∀ i, 0 ≤ u i := fun i ↦ le_trans hε (hfeas.2.2.1 i)
  have hv : ∀ r, 0 ≤ v r := fun r ↦ le_trans hε (hfeas.2.2.2 r)
  have step1 : y k ⬝ᵥ v ≤ ∑ r, (∑ j, lam j * y j r) * v r :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hy_cert r) (hv r)
  have step2 : ∑ r, (∑ j, lam j * y j r) * v r = ∑ j, lam j * (y j ⬝ᵥ v) := by
    simp only [Finset.sum_mul, dotProduct, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have step3 : ∑ j, lam j * (y j ⬝ᵥ v) ≤ ∑ j, lam j * (x j ⬝ᵥ u) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (sub_nonpos.mp (hfeas.2.1 j)) (hlam j)
  have step4 : ∑ j, lam j * (x j ⬝ᵥ u) = ∑ i, (∑ j, lam j * x j i) * u i := by
    simp only [Finset.sum_mul, dotProduct, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have step5 : ∑ i, (∑ j, lam j * x j i) * u i ≤ theta * (x k ⬝ᵥ u) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hx_cert i) (hu i)
  calc
    ccrLinearObj y k v = y k ⬝ᵥ v := rfl
    _ ≤ theta * (x k ⬝ᵥ u) := step1.trans (step2.symm ▸ step3.trans (step4.symm ▸ step5))
    _ = theta := by rw [hfeas.1, mul_one]

/-- Envelopment weak-duality upper bound for `ccrLinearEfficiency` when feasible. -/
theorem ccrLinearEfficiency_le_of_dualCertificate {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε theta : ℝ} {lam : Fin n → ℝ}
    (hε : 0 ≤ ε) (hlam : ∀ j, 0 ≤ lam j)
    (hx_cert : ∀ i, ∑ j, lam j * x j i ≤ theta * x k i)
    (hy_cert : ∀ r, y k r ≤ ∑ j, lam j * y j r)
    (hfeas : ∃ u v, IsCcrLinearFeasible x y k ε u v) :
    ccrLinearEfficiency x y k ε ≤ theta := by
  obtain ⟨u₀, v₀, h₀⟩ := hfeas
  rw [ccrLinearEfficiency_def]
  refine csSup_le ⟨_, u₀, v₀, h₀, rfl⟩ ?_
  rintro val ⟨u, v, hf, rfl⟩
  exact ccrLinearObj_le_of_dualCertificate hε hlam hx_cert hy_cert hf

private lemma IsCcrFractionalFeasible.mono {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {ε₁ ε₂ : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsCcrFractionalFeasible x y ε₂ u v) :
    IsCcrFractionalFeasible x y ε₁ u v :=
  ⟨h.1, fun i ↦ le_trans hε (h.le_u i), fun r ↦ le_trans hε (h.le_v r)⟩

private lemma IsCcrLinearFeasible.mono {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε₁ ε₂ : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsCcrLinearFeasible x y k ε₂ u v) :
    IsCcrLinearFeasible x y k ε₁ u v :=
  ⟨h.1, h.2.1, fun i ↦ le_trans hε (h.2.2.1 i), fun r ↦ le_trans hε (h.2.2.2 r)⟩

private lemma IsCcrLinearFeasible.convex_comb {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε₀ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {u₁ u₀ : Fin m → ℝ} {v₁ v₀ : Fin s → ℝ}
    (h₁ : IsCcrLinearFeasible x y k 0 u₁ v₁)
    (h₂ : IsCcrLinearFeasible x y k ε₀ u₀ v₀) :
    IsCcrLinearFeasible x y k (t * ε₀) ((1 - t) • u₁ + t • u₀) ((1 - t) • v₁ + t • v₀) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
  · rw [dotProduct_add, dotProduct_smul_right, dotProduct_smul_right, h₁.1, h₂.1]
    ring
  · rw [dotProduct_add, dotProduct_add, dotProduct_smul_right, dotProduct_smul_right,
      dotProduct_smul_right, dotProduct_smul_right]
    have hle1 : (1 - t) * (y j ⬝ᵥ v₁) ≤ (1 - t) * (x j ⬝ᵥ u₁) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₁.2.1 j)) h1t
    have hle2 : t * (y j ⬝ᵥ v₀) ≤ t * (x j ⬝ᵥ u₀) :=
      mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₂.2.1 j)) ht0
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle1 : 0 ≤ (1 - t) * u₁ i := mul_nonneg h1t (h₁.2.2.1 i)
    have hle2 : t * ε₀ ≤ t * u₀ i := mul_le_mul_of_nonneg_left (h₂.2.2.1 i) ht0
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle1 : 0 ≤ (1 - t) * v₁ r := mul_nonneg h1t (h₁.2.2.2 r)
    have hle2 : t * ε₀ ≤ t * v₀ r := mul_le_mul_of_nonneg_left (h₂.2.2.2 r) ht0
    linarith

private lemma dotProduct_pos_of_eq_one {n m : ℕ} {x : Fin n → Fin m → ℝ} {k : Fin n}
    {u : Fin m → ℝ} (hx_all_pos : ∀ j i, 0 < x j i) (hxk : x k ⬝ᵥ u = 1)
    (hu : ∀ i, 0 ≤ u i) (j : Fin n) : 0 < x j ⬝ᵥ u := by
  have hex : ∃ i₀, 0 < u i₀ := by
    by_contra hnone
    push Not at hnone
    have hzero : x k ⬝ᵥ u = 0 := Finset.sum_eq_zero fun i _ ↦ by
      have : u i = 0 := le_antisymm (hnone i) (hu i)
      simp [this]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (hx_all_pos j i)) (hu i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hx_all_pos j i₀) hi₀⟩

/-- Monotonicity of linearized CCR efficiency with respect to the multiplier floor `ε`:
increasing `ε` shrinks the feasible region and hence cannot increase `ccrLinearEfficiency`. -/
theorem ccrLinearEfficiency_antitone {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hfeas : ∃ u v, IsCcrLinearFeasible x y k ε₂ u v) :
    ccrLinearEfficiency x y k ε₂ ≤ ccrLinearEfficiency x y k ε₁ := by
  obtain ⟨u₀, v₀, h₀⟩ := hfeas
  have hne₂ :
      { val | ∃ u v, IsCcrLinearFeasible x y k ε₂ u v ∧ val = ccrLinearObj y k v }.Nonempty :=
    ⟨_, u₀, v₀, h₀, rfl⟩
  have hbdd₁ :
      BddAbove { val | ∃ u v, IsCcrLinearFeasible x y k ε₁ u v ∧ val = ccrLinearObj y k v } :=
    ⟨1, by rintro _ ⟨u, v, hf, rfl⟩; exact ccrLinearObj_le_one hf⟩
  rw [ccrLinearEfficiency_def, ccrLinearEfficiency_def]
  refine csSup_le hne₂ ?_
  rintro val ⟨u, v, hf, rfl⟩
  exact le_csSup hbdd₁ ⟨u, v, hf.mono hε, rfl⟩

/-- Monotonicity of fractional CCR efficiency with respect to the multiplier floor `ε`:
increasing `ε` shrinks the feasible region and hence cannot increase `ccrEfficiency`. -/
theorem ccrEfficiency_antitone {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hfeas : ∃ u v, IsCcrFractionalFeasible x y ε₂ u v) :
    ccrEfficiency x y k ε₂ ≤ ccrEfficiency x y k ε₁ := by
  obtain ⟨u₀, v₀, h₀⟩ := hfeas
  have hne₂ : (ccrFractionalRange x y k ε₂).Nonempty := ⟨_, u₀, v₀, h₀, rfl⟩
  rw [ccrEfficiency_def, ccrEfficiency_def]
  refine csSup_le hne₂ ?_
  rintro val ⟨u, v, hf, rfl⟩
  exact le_csSup (bddAbove_ccrFractionalRange x y k ε₁) ⟨u, v, hf.mono hε, rfl⟩

/-- Right-hand infinitesimal limit for linearized CCR efficiency: as `ε → 0⁺`,
`ccrLinearEfficiency x y k ε` converges to `ccrLinearEfficiency x y k 0`. -/
theorem tendsto_ccrLinearEfficiency_nhdsGT_zero {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n}
    (hx_all_pos : ∀ j i, 0 < x j i) (hyk : ∀ r, 0 < y k r)
    (hfeas_pos : ∃ ε₀ > 0, ∃ u v, IsCcrLinearFeasible x y k ε₀ u v) :
    Filter.Tendsto (fun ε ↦ ccrLinearEfficiency x y k ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ccrLinearEfficiency x y k 0)) := by
  obtain ⟨ε₀, hε₀_pos, u₀, v₀, h₀⟩ := hfeas_pos
  have hfeas₀ : ∃ u v, IsCcrLinearFeasible x y k 0 u v := ⟨u₀, v₀, h₀.mono hε₀_pos.le⟩
  obtain ⟨u_opt, v_opt, hopt, hopt_eq⟩ :=
    exists_isOptimal_ccrLinear (hx_all_pos k) hyk le_rfl hfeas₀
  let g : ℝ → ℝ := fun ε ↦
    (1 - ε / ε₀) * ccrLinearEfficiency x y k 0 + (ε / ε₀) * ccrLinearObj y k v₀
  have hg_cont : Continuous g := by
    refine Continuous.add (Continuous.mul ?_ continuous_const)
      (Continuous.mul (continuous_id.div_const ε₀) continuous_const)
    exact continuous_const.sub (continuous_id.div_const ε₀)
  have hg_tendsto :
      Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (ccrLinearEfficiency x y k 0)) := by
    have hg0 : g 0 = ccrLinearEfficiency x y k 0 := by simp [g]
    rw [← hg0]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : Set.Ioc (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT hε₀_pos
  have h_lower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      g ε ≤ ccrLinearEfficiency x y k ε := by
    filter_upwards [hmem] with ε hε
    have ht0 : 0 ≤ ε / ε₀ := div_nonneg hε.1.le hε₀_pos.le
    have ht1 : ε / ε₀ ≤ 1 := (div_le_one hε₀_pos).mpr hε.2
    have ht_feas := hopt.convex_comb ht0 ht1 h₀
    rw [div_mul_cancel₀ ε hε₀_pos.ne'] at ht_feas
    have hbdd : BddAbove
        { val | ∃ u v, IsCcrLinearFeasible x y k ε u v ∧ val = ccrLinearObj y k v } :=
      ⟨1, by rintro _ ⟨u, v, hf, rfl⟩; exact ccrLinearObj_le_one hf⟩
    have hobj : ccrLinearObj y k ((1 - ε / ε₀) • v_opt + (ε / ε₀) • v₀) = g ε := by
      rw [ccrLinearObj_def, dotProduct_add, dotProduct_smul_right, dotProduct_smul_right]
      change (1 - ε / ε₀) * ccrLinearObj y k v_opt + (ε / ε₀) * ccrLinearObj y k v₀ = g ε
      rw [hopt_eq]
    rw [ccrLinearEfficiency_def, ← hobj]
    exact le_csSup hbdd ⟨_, _, ht_feas, rfl⟩
  have h_upper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ccrLinearEfficiency x y k ε ≤ ccrLinearEfficiency x y k 0 := by
    filter_upwards [hmem] with ε hε
    exact ccrLinearEfficiency_antitone hε.1.le ⟨u₀, v₀, h₀.mono hε.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tendsto tendsto_const_nhds h_lower h_upper

/-- Right-hand infinitesimal limit for fractional CCR efficiency: as `ε → 0⁺`,
`ccrEfficiency x y k ε` converges to `ccrEfficiency x y k 0`. -/
theorem tendsto_ccrEfficiency_nhdsGT_zero {n m s : ℕ} {x : Fin n → Fin m → ℝ}
    {y : Fin n → Fin s → ℝ} {k : Fin n}
    (hx_all_pos : ∀ j i, 0 < x j i) (hyk : ∀ r, 0 < y k r)
    (hfeas_pos : ∃ ε₀ > 0, ∃ u v, IsCcrLinearFeasible x y k ε₀ u v) :
    Filter.Tendsto (fun ε ↦ ccrEfficiency x y k ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ccrEfficiency x y k 0)) := by
  obtain ⟨ε₀, hε₀_pos, u₀, v₀, h₀⟩ := hfeas_pos
  have hfeas₀ : ∃ u v, IsCcrLinearFeasible x y k 0 u v := ⟨u₀, v₀, h₀.mono hε₀_pos.le⟩
  have heq0 : ccrLinearEfficiency x y k 0 = ccrEfficiency x y k 0 :=
    ccrLinearEfficiency_eq_ccrEfficiency_of_zero hx_all_pos hfeas₀
  rw [← heq0]
  have hmem : Set.Ioc (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioc_mem_nhdsGT hε₀_pos
  have h_lower : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ccrLinearEfficiency x y k ε ≤ ccrEfficiency x y k ε := by
    filter_upwards [hmem] with ε hε
    have h₀_eps : IsCcrLinearFeasible x y k ε u₀ v₀ := h₀.mono hε.2
    have hne :
        { val | ∃ u v, IsCcrLinearFeasible x y k ε u v ∧ val = ccrLinearObj y k v }.Nonempty :=
      ⟨_, u₀, v₀, h₀_eps, rfl⟩
    rw [ccrLinearEfficiency_def, ccrEfficiency_def]
    refine csSup_le hne ?_
    rintro val ⟨u, v, hlin, rfl⟩
    have hx_u : ∀ j, 0 < x j ⬝ᵥ u :=
      dotProduct_pos_of_eq_one hx_all_pos hlin.1 fun i ↦ le_trans hε.1.le (hlin.2.2.1 i)
    obtain ⟨hf, heq⟩ := hlin.toFractional hx_u
    rw [← heq]
    exact le_csSup (bddAbove_ccrFractionalRange x y k ε) ⟨u, v, hf, rfl⟩
  have h_upper : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ccrEfficiency x y k ε ≤ ccrLinearEfficiency x y k 0 := by
    filter_upwards [hmem] with ε hε
    have h₀_eps : IsCcrLinearFeasible x y k ε u₀ v₀ := h₀.mono hε.2
    have hx_u₀ : ∀ j, 0 < x j ⬝ᵥ u₀ :=
      dotProduct_pos_of_eq_one hx_all_pos h₀_eps.1 fun i ↦ le_trans hε.1.le (h₀_eps.2.2.1 i)
    have hf_eps : IsCcrFractionalFeasible x y ε u₀ v₀ := (h₀_eps.toFractional hx_u₀).1
    rw [heq0]
    exact ccrEfficiency_antitone hε.1.le ⟨u₀, v₀, hf_eps⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ccrLinearEfficiency_nhdsGT_zero hx_all_pos hyk ⟨ε₀, hε₀_pos, u₀, v₀, h₀⟩)
    tendsto_const_nhds h_lower h_upper

end Model1

end Papers.arxiv_2206_01561
