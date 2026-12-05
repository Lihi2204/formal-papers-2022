module

/- Source paper attribution (adapted work): Awadh Pratap Singh and Shiv Prasad Yadav, "A Two-stage
Network Data Envelopment Analysis: An Education Sector Application", arXiv:2206.01561
(https://arxiv.org/abs/2206.01561), Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode); see Section 5 for disclaimer of
warranties. This Lean 4 formalization is an AI-generated adaptation of the source preprint and
does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2206_01561.RelationalNetwork

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real

/-!
# Stage Priority Models and Efficiency Characterization (Models 7–8, Theorem 1)

This module formalizes the Stage 1 and Stage 2 priority maximization programs (`Model 7`
`\label{itm:Model7}`, `Model 8` `\label{itm:Model8}`), `Theorem 1`
(`\label{theorem : theorem 3.1}`), and the single-intermediate/single-output exact
characterization (`p = 1, s = 1, ε = 0`) from Section 2 (`\label{itm:Twostagemodel}`) of
`arXiv:2206.01561`.

## Main declarations

- `Papers.«arxiv-2206.01561».TwoStageNetwork.IsModel7Feasible`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.model7Stage1Efficiency`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.exists_isOptimal_model7`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.model7Stage1Efficiency_mem_Icc`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.model7_residual_mul_eq`: Stage 1 priority program
  (`Model 7`), compactness attainment, `[Ek, 1]` bounds, and residual factorization
  $E_k^1 \cdot (E_k / E_k^1) = E_k$.
- `Papers.«arxiv-2206.01561».TwoStageNetwork.IsModel8Feasible`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.model8Stage2Efficiency`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.exists_isOptimal_model8`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.model8Stage2Efficiency_mem_Icc`,
  `Papers.«arxiv-2206.01561».TwoStageNetwork.model8_residual_mul_eq`: Stage 2 priority program
  (`Model 8`), compactness attainment, `[Ek, 1]` bounds, and residual factorization
  $(E_k / E_k^2) \cdot E_k^2 = E_k$.
- `TwoStageNetwork.relationalLinearEfficiency_le_stage1_and_stage2`: $E_k \le E_k^1$ and
  $E_k \le E_k^2$ (`Network_DEA_Crisp.tex:444`).
- `TwoStageNetwork.model7_eq_one_and_model8_eq_one_of_relationalLinearEfficiency_eq_one`:
  `Theorem 1` ($E_k = 1 \implies E_k^1 = E_k^2 = 1$).
- `Papers.«arxiv-2206.01561».TwoStageNetwork.relationalLinearEfficiency_singleIO_eq`:
  exact factorization and uniqueness of $(E_k^1, E_k^2)$ when $p = 1, s = 1, \varepsilon = 0$.

## Source correspondence

- Section 2 (`Network_DEA_Crisp.tex:224-308`) and Section 3.2 (`Network_DEA_Crisp.tex:444`):
  - Model 7 (`\label{itm:Model7}`, lines 228--241):
    `TwoStageNetwork.IsModel7Feasible`, `TwoStageNetwork.model7Stage1Efficiency`,
    `TwoStageNetwork.exists_isOptimal_model7`, `TwoStageNetwork.model7_residual_mul_eq`.
  - Model 8 (`\label{itm:Model8}`, lines 246--259):
    `TwoStageNetwork.IsModel8Feasible`, `TwoStageNetwork.model8Stage2Efficiency`,
    `TwoStageNetwork.exists_isOptimal_model8`, `TwoStageNetwork.model8_residual_mul_eq`.
  - Theorem 1 (`\label{theorem : theorem 3.1}`, lines 280--307):
    `TwoStageNetwork.model7_eq_one_and_model8_eq_one_of_relationalLinearEfficiency_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01561

open Finset

namespace TwoStageNetwork

private lemma dotProduct_smul_right'' {d : ℕ} (a w : Fin d → ℝ) (t : ℝ) :
    a ⬝ᵥ (t • w) = t * (a ⬝ᵥ w) := by
  simp [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private lemma continuous_dotProduct_right {d : ℕ} (a : Fin d → ℝ) :
    Continuous (fun u : Fin d → ℝ ↦ a ⬝ᵥ u) := by
  change Continuous fun u : Fin d → ℝ ↦ ∑ i, a i * u i
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma coord_le_div_of_dot_le {d : ℕ} {a x : Fin d → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (hx : ∀ i, 0 ≤ x i) (hdot : a ⬝ᵥ x ≤ c) (i : Fin d) :
    x i ≤ c / a i :=
  (le_div_iff₀' (ha i)).mpr <|
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (ha j).le (hx j)) (Finset.mem_univ i)).trans hdot

private lemma isClosed_forall_dot_sub_le {α ι : Type*} [TopologicalSpace α] {d₁ d₂ : ℕ}
    (f₁ : α → Fin d₁ → ℝ) (f₂ : α → Fin d₂ → ℝ) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (a₁ : ι → Fin d₁ → ℝ) (a₂ : ι → Fin d₂ → ℝ) :
    IsClosed { q | ∀ j, a₁ j ⬝ᵥ f₁ q - a₂ j ⬝ᵥ f₂ q ≤ 0 } := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j ↦
    isClosed_le (((continuous_dotProduct_right (a₁ j)).comp hf₁).sub
      ((continuous_dotProduct_right (a₂ j)).comp hf₂)) continuous_const

private lemma isClosed_forall_le_coord {α : Type*} [TopologicalSpace α] {d : ℕ}
    (f : α → Fin d → ℝ) (hf : Continuous f) (ε : ℝ) :
    IsClosed { q | ∀ i, ε ≤ f q i } := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp hf)

private lemma isClosed_stageCommon {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) :
    IsClosed { q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) |
      (P.outputs k ⬝ᵥ q.2.1 - Ek * (P.inputs k ⬝ᵥ q.1) = 0) ∧
      (∀ j, P.outputs j ⬝ᵥ q.2.1 - P.inputs j ⬝ᵥ q.1 ≤ 0) ∧
      (∀ j, P.intermediates j ⬝ᵥ q.2.2 - P.inputs j ⬝ᵥ q.1 ≤ 0) ∧
      (∀ j, P.outputs j ⬝ᵥ q.2.1 - P.intermediates j ⬝ᵥ q.2.2 ≤ 0) ∧
      (∀ i, ε ≤ q.1 i) ∧ (∀ r, ε ≤ q.2.1 r) ∧ (∀ d, ε ≤ q.2.2 d) } := by
  have hfU : Continuous (Prod.fst : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) → _) :=
    continuous_fst
  have hfV : Continuous (fun q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) ↦ q.2.1) :=
    continuous_fst.comp continuous_snd
  have hfW : Continuous (fun q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) ↦ q.2.2) :=
    continuous_snd.comp continuous_snd
  have h0 : IsClosed { q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) |
      P.outputs k ⬝ᵥ q.2.1 - Ek * (P.inputs k ⬝ᵥ q.1) = 0 } :=
    isClosed_eq
      (((continuous_dotProduct_right (P.outputs k)).comp hfV).sub
        (continuous_const.mul ((continuous_dotProduct_right (P.inputs k)).comp hfU)))
      continuous_const
  exact h0.inter
    ((isClosed_forall_dot_sub_le _ _ hfV hfU P.outputs P.inputs).inter
      ((isClosed_forall_dot_sub_le _ _ hfW hfU P.intermediates P.inputs).inter
        ((isClosed_forall_dot_sub_le _ _ hfV hfW P.outputs P.intermediates).inter
          ((isClosed_forall_le_coord _ hfU ε).inter
            ((isClosed_forall_le_coord _ hfV ε).inter
              (isClosed_forall_le_coord _ hfW ε))))))

private lemma exists_sSup_mem_of_isClosed_subset_box {m p s : ℕ}
    (S : Set ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)))
    (aU bU : Fin m → ℝ) (aV bV : Fin s → ℝ) (aW bW : Fin p → ℝ)
    (hS_sub : S ⊆ (Set.pi Set.univ fun i ↦ Set.Icc (aU i) (bU i)) ×ˢ
      ((Set.pi Set.univ fun r ↦ Set.Icc (aV r) (bV r)) ×ˢ
        (Set.pi Set.univ fun d ↦ Set.Icc (aW d) (bW d))))
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (obj : ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) → ℝ) (hobj : Continuous obj) :
    ∃ q ∈ S, obj q = sSup { val | ∃ q ∈ S, val = obj q } := by
  have hbox_compact :
      IsCompact ((Set.pi Set.univ fun i ↦ Set.Icc (aU i) (bU i)) ×ˢ
        ((Set.pi Set.univ fun r ↦ Set.Icc (aV r) (bV r)) ×ˢ
          (Set.pi Set.univ fun d ↦ Set.Icc (aW d) (bW d)))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  obtain ⟨q_opt, hmem, hmax⟩ :=
    (hbox_compact.of_isClosed_subset hS_closed hS_sub).exists_isMaxOn hS_ne hobj.continuousOn
  refine ⟨q_opt, hmem, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨obj q_opt, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩ ⟨q_opt, hmem, rfl⟩
  · exact csSup_le ⟨obj q_opt, q_opt, hmem, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)

section Model7AndModel8

/-- Feasibility predicate for `Model 7` (maximizing $E_k^1 = \sum_{d=1}^p z_{dk} w_{dk}$ while
maintaining the achieved overall efficiency score $E_k$). -/
def IsModel7Feasible {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) : Prop :=
  P.IsRelationalLinearFeasible k ε u v w ∧ P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u) = 0

lemma isModel7Feasible_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) :
    P.IsModel7Feasible k Ek ε u v w =
      (P.IsRelationalLinearFeasible k ε u v w ∧
        P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u) = 0) := rfl

@[simp, grind =]
lemma isModel7Feasible_iff {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ} :
    P.IsModel7Feasible k Ek ε u v w ↔
      P.IsRelationalLinearFeasible k ε u v w ∧ P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u) = 0 := .rfl

/-- Optimal Stage 1 efficiency $E_k^1$ from `Model 7` given overall efficiency parameter `Ek`. -/
noncomputable def model7Stage1Efficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) : ℝ :=
  sSup { val | ∃ u v w, P.IsModel7Feasible k Ek ε u v w ∧ val = P.intermediates k ⬝ᵥ w }

lemma model7Stage1Efficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) :
    P.model7Stage1Efficiency k Ek ε =
      sSup { val | ∃ u v w, P.IsModel7Feasible k Ek ε u v w ∧
        val = P.intermediates k ⬝ᵥ w } := rfl

/-- Any feasible solution of `Model 7` has Stage 1 objective `P.intermediates k ⬝ᵥ w ≤ 1`. -/
theorem IsModel7Feasible.obj_le_one {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsModel7Feasible k Ek ε u v w) : P.intermediates k ⬝ᵥ w ≤ 1 := by
  have hk := h.1.2.2.1 k
  rw [h.1.1] at hk
  linarith

/-- Any feasible solution of `Model 7` has `Ek ≤ P.intermediates k ⬝ᵥ w ≤ 1`. -/
theorem IsModel7Feasible.le_obj {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsModel7Feasible k Ek ε u v w) : Ek ≤ P.intermediates k ⬝ᵥ w := by
  have h1 := h.2
  rw [h.1.1, mul_one] at h1
  have h2 := h.1.2.2.2.1 k
  linarith

/-- Feasibility predicate for `Model 8` (maximizing $E_k^2 = \sum_{r=1}^s y_{rk} v_{rk}$ with
normalization $\sum_{d=1}^p z_{dk} w_{dk} = 1$ while maintaining $E_k$). -/
def IsModel8Feasible {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) : Prop :=
  P.intermediates k ⬝ᵥ w = 1 ∧
  P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u) = 0 ∧
  (∀ j, P.outputs j ⬝ᵥ v - P.inputs j ⬝ᵥ u ≤ 0) ∧
  (∀ j, P.intermediates j ⬝ᵥ w - P.inputs j ⬝ᵥ u ≤ 0) ∧
  (∀ j, P.outputs j ⬝ᵥ v - P.intermediates j ⬝ᵥ w ≤ 0) ∧
  (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d)

lemma isModel8Feasible_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) (u : Fin m → ℝ) (v : Fin s → ℝ) (w : Fin p → ℝ) :
    P.IsModel8Feasible k Ek ε u v w =
      (P.intermediates k ⬝ᵥ w = 1 ∧
      P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u) = 0 ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.intermediates j ⬝ᵥ w - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.intermediates j ⬝ᵥ w ≤ 0) ∧
      (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d)) := rfl

@[simp, grind =]
lemma isModel8Feasible_iff {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ} :
    P.IsModel8Feasible k Ek ε u v w ↔
      P.intermediates k ⬝ᵥ w = 1 ∧
      P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u) = 0 ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.intermediates j ⬝ᵥ w - P.inputs j ⬝ᵥ u ≤ 0) ∧
      (∀ j, P.outputs j ⬝ᵥ v - P.intermediates j ⬝ᵥ w ≤ 0) ∧
      (∀ i, ε ≤ u i) ∧ (∀ r, ε ≤ v r) ∧ (∀ d, ε ≤ w d) := .rfl

/-- Optimal Stage 2 efficiency $E_k^2$ from `Model 8` given overall efficiency parameter `Ek`. -/
noncomputable def model8Stage2Efficiency {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) : ℝ :=
  sSup { val | ∃ u v w, P.IsModel8Feasible k Ek ε u v w ∧ val = P.outputs k ⬝ᵥ v }

lemma model8Stage2Efficiency_def {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    (k : Fin n) (Ek ε : ℝ) :
    P.model8Stage2Efficiency k Ek ε =
      sSup { val | ∃ u v w, P.IsModel8Feasible k Ek ε u v w ∧
        val = P.outputs k ⬝ᵥ v } := rfl

/-- Any feasible solution of `Model 8` has Stage 2 objective `P.outputs k ⬝ᵥ v ≤ 1`. -/
theorem IsModel8Feasible.obj_le_one {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsModel8Feasible k Ek ε u v w) : P.outputs k ⬝ᵥ v ≤ 1 := by
  have hk := h.2.2.2.2.1 k
  rw [h.1] at hk
  linarith

/-- Rescaling an optimal `Model 6` solution `(u*, v*, w*)` with `0 < P.intermediates k ⬝ᵥ w*` and
`P.outputs k ⬝ᵥ v* = Ek` yields a feasible `Model 8` point with floor `t * ε` (so exact at `ε = 0`)
whenever `t = (P.intermediates k ⬝ᵥ w*)⁻¹ ≥ 1` (which holds automatically because `≤ 1`) and
`0 ≤ ε`. -/
theorem IsModel7Feasible.rescale_model8 {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (h : P.IsModel7Feasible k Ek ε u v w) (hw_pos : 0 < P.intermediates k ⬝ᵥ w)
    (hε : 0 ≤ ε) :
    let t := (P.intermediates k ⬝ᵥ w)⁻¹
    P.IsModel8Feasible k Ek ε (t • u) (t • v) (t • w) ∧
      P.outputs k ⬝ᵥ (t • v) = P.stage2Ratio k w v := by
  intro t
  have hw_le : P.intermediates k ⬝ᵥ w ≤ 1 := h.obj_le_one
  have ht_pos : 0 < t := inv_pos.mpr hw_pos
  have ht_ge_one : 1 ≤ t := (one_le_inv₀ hw_pos).mpr hw_le
  have hrel := h.1
  refine ⟨⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun d ↦ ?_⟩, ?_⟩
  · rw [dotProduct_smul_right'']
    exact inv_mul_cancel₀ (ne_of_gt hw_pos)
  · rw [dotProduct_smul_right'', dotProduct_smul_right'']
    have h0 := h.2
    calc
      t * (P.outputs k ⬝ᵥ v) - Ek * (t * (P.inputs k ⬝ᵥ u))
          = t * (P.outputs k ⬝ᵥ v - Ek * (P.inputs k ⬝ᵥ u)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · rw [dotProduct_smul_right'', dotProduct_smul_right'', ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (hrel.2.1 j)
  · rw [dotProduct_smul_right'', dotProduct_smul_right'', ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (hrel.2.2.1 j)
  · rw [dotProduct_smul_right'', dotProduct_smul_right'', ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (hrel.2.2.2.1 j)
  · exact le_trans (le_mul_of_one_le_left hε ht_ge_one)
      (mul_le_mul_of_nonneg_left (hrel.2.2.2.2.1 i) (le_of_lt ht_pos))
  · exact le_trans (le_mul_of_one_le_left hε ht_ge_one)
      (mul_le_mul_of_nonneg_left (hrel.2.2.2.2.2.1 r) (le_of_lt ht_pos))
  · exact le_trans (le_mul_of_one_le_left hε ht_ge_one)
      (mul_le_mul_of_nonneg_left (hrel.2.2.2.2.2.2 d) (le_of_lt ht_pos))
  · rw [dotProduct_smul_right'', stage2Ratio_def, div_eq_inv_mul]

/-- **Theorem 1** (`\label{theorem : theorem 3.1}`): For `DMU_k` with strictly positive inputs,
intermediate products, and outputs and `0 ≤ ε`, if Model 6 is feasible and attains overall
relational efficiency $E_k = 1$, then both the Stage 1 priority efficiency (`Model 7`) and the
Stage 2 priority efficiency (`Model 8`) equal `1`: $E_k^1 = E_k^2 = 1$. -/
theorem model7_eq_one_and_model8_eq_one_of_relationalLinearEfficiency_eq_one {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {ε : ℝ}
    (hxk : ∀ i, 0 < P.inputs k i) (hzk : ∀ d, 0 < P.intermediates k d)
    (hyk : ∀ r, 0 < P.outputs k r) (hε : 0 ≤ ε)
    (hfeas : ∃ u v w, P.IsRelationalLinearFeasible k ε u v w)
    (hEk : P.relationalLinearEfficiency k ε = 1) :
    P.model7Stage1Efficiency k 1 ε = 1 ∧ P.model8Stage2Efficiency k 1 ε = 1 := by
  obtain ⟨u_opt, v_opt, w_opt, hopt, hval⟩ :=
    P.exists_isOptimal_relationalLinear hxk hzk hyk hε hfeas
  rw [hEk] at hval
  have hv_one : P.outputs k ⬝ᵥ v_opt = 1 := by simpa [ccrLinearObj_def] using hval
  have hx_one : P.inputs k ⬝ᵥ u_opt = 1 := hopt.1
  have hv_le_w : P.outputs k ⬝ᵥ v_opt ≤ P.intermediates k ⬝ᵥ w_opt :=
    sub_nonpos.mp (hopt.2.2.2.1 k)
  have hw_le_x : P.intermediates k ⬝ᵥ w_opt ≤ P.inputs k ⬝ᵥ u_opt :=
    sub_nonpos.mp (hopt.2.2.1 k)
  have hw_one : P.intermediates k ⬝ᵥ w_opt = 1 := by linarith
  have h7 : P.IsModel7Feasible k 1 ε u_opt v_opt w_opt := by
    refine ⟨hopt, ?_⟩
    rw [hv_one, hx_one, mul_one, sub_self]
  have h8 : P.IsModel8Feasible k 1 ε u_opt v_opt w_opt := by
    refine ⟨hw_one, ?_, hopt.2.1, hopt.2.2.1, hopt.2.2.2.1, hopt.2.2.2.2⟩
    rw [hv_one, hx_one, mul_one, sub_self]
  constructor
  · rw [model7Stage1Efficiency_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, u_opt, v_opt, w_opt, h7, hw_one.symm⟩ ?_
      rintro val ⟨u, v, w, hf, rfl⟩
      exact hf.obj_le_one
    · refine le_csSup ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩ ?_
      exact ⟨u_opt, v_opt, w_opt, h7, hw_one.symm⟩
  · rw [model8Stage2Efficiency_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1, u_opt, v_opt, w_opt, h8, hv_one.symm⟩ ?_
      rintro val ⟨u, v, w, hf, rfl⟩
      exact hf.obj_le_one
    · refine le_csSup ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩ ?_
      exact ⟨u_opt, v_opt, w_opt, h8, hv_one.symm⟩

/-- When `0 ≤ Ek`, any feasible solution of `Model 8` satisfies `Ek ≤ P.outputs k ⬝ᵥ v`. -/
theorem IsModel8Feasible.le_obj {n m p s : ℕ} {P : TwoStageNetwork n m p s}
    {k : Fin n} {Ek ε : ℝ} {u : Fin m → ℝ} {v : Fin s → ℝ} {w : Fin p → ℝ}
    (hEk : 0 ≤ Ek) (h : P.IsModel8Feasible k Ek ε u v w) : Ek ≤ P.outputs k ⬝ᵥ v := by
  have h1 : 1 ≤ P.inputs k ⬝ᵥ u := by
    have hk := h.2.2.2.1 k
    rw [h.1] at hk
    linarith
  have h2 : P.outputs k ⬝ᵥ v = Ek * (P.inputs k ⬝ᵥ u) := sub_eq_zero.mp h.2.1
  calc
    Ek = Ek * 1 := (mul_one Ek).symm
    _ ≤ Ek * (P.inputs k ⬝ᵥ u) := mul_le_mul_of_nonneg_left h1 hEk
    _ = P.outputs k ⬝ᵥ v := h2.symm

/-- Compactness attainment for `Model 7`: when inputs, intermediate products, and outputs of
`DMU_k` are strictly positive, `0 ≤ ε`, and `Model 7` is feasible, there exists an optimal
multiplier triple `(u*, v*, w*)` attaining `P.model7Stage1Efficiency k Ek ε`. -/
theorem exists_isOptimal_model7 {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {Ek ε : ℝ} (hxk : ∀ i, 0 < P.inputs k i) (hzk : ∀ d, 0 < P.intermediates k d)
    (hyk : ∀ r, 0 < P.outputs k r) (hε : 0 ≤ ε)
    (hfeas : ∃ u v w, P.IsModel7Feasible k Ek ε u v w) :
    ∃ u v w, P.IsModel7Feasible k Ek ε u v w ∧
      P.intermediates k ⬝ᵥ w = P.model7Stage1Efficiency k Ek ε := by
  let S : Set ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) :=
    { q | P.IsModel7Feasible k Ek ε q.1 q.2.1 q.2.2 }
  let boxU : Set (Fin m → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc ε (1 / P.inputs k i)
  let boxV : Set (Fin s → ℝ) := Set.pi Set.univ fun r ↦ Set.Icc ε (1 / P.outputs k r)
  let boxW : Set (Fin p → ℝ) := Set.pi Set.univ fun d ↦ Set.Icc ε (1 / P.intermediates k d)
  have hS_sub : S ⊆ boxU ×ˢ (boxV ×ˢ boxW) := by
    rintro ⟨u, v, w⟩ h
    have hv_le : P.outputs k ⬝ᵥ v ≤ 1 := by
      have hk := h.1.2.1 k
      rw [h.1.1] at hk
      linarith
    refine ⟨fun i _ ↦ ⟨h.1.2.2.2.2.1 i,
        coord_le_div_of_dot_le hxk (fun j ↦ le_trans hε (h.1.2.2.2.2.1 j)) h.1.1.le i⟩,
      fun r _ ↦ ⟨h.1.2.2.2.2.2.1 r,
        coord_le_div_of_dot_le hyk (fun j ↦ le_trans hε (h.1.2.2.2.2.2.1 j)) hv_le r⟩,
      fun d _ ↦ ⟨h.1.2.2.2.2.2.2 d,
        coord_le_div_of_dot_le hzk (fun j ↦ le_trans hε (h.1.2.2.2.2.2.2 j)) h.obj_le_one d⟩⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = { q : (Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ) |
        P.inputs k ⬝ᵥ q.1 = 1 ∧
        (P.outputs k ⬝ᵥ q.2.1 - Ek * (P.inputs k ⬝ᵥ q.1) = 0) ∧
        (∀ j, P.outputs j ⬝ᵥ q.2.1 - P.inputs j ⬝ᵥ q.1 ≤ 0) ∧
        (∀ j, P.intermediates j ⬝ᵥ q.2.2 - P.inputs j ⬝ᵥ q.1 ≤ 0) ∧
        (∀ j, P.outputs j ⬝ᵥ q.2.1 - P.intermediates j ⬝ᵥ q.2.2 ≤ 0) ∧
        (∀ i, ε ≤ q.1 i) ∧ (∀ r, ε ≤ q.2.1 r) ∧ (∀ d, ε ≤ q.2.2 d) } := by
      ext ⟨u, v, w⟩
      simp [S, and_left_comm, and_comm]
    rw [hS_eq]
    exact (isClosed_eq ((continuous_dotProduct_right (P.inputs k)).comp continuous_fst)
      continuous_const).inter (isClosed_stageCommon P k Ek ε)
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  obtain ⟨⟨u_opt, v_opt, w_opt⟩, hmem, hmax⟩ :=
    exists_sSup_mem_of_isClosed_subset_box S (fun _ ↦ ε) (fun i ↦ 1 / P.inputs k i)
      (fun _ ↦ ε) (fun r ↦ 1 / P.outputs k r) (fun _ ↦ ε) (fun d ↦ 1 / P.intermediates k d)
      hS_sub hS_closed ⟨(u₀, v₀, w₀), h₀⟩ (fun q ↦ P.intermediates k ⬝ᵥ q.2.2)
      ((continuous_dotProduct_right (P.intermediates k)).comp (continuous_snd.comp continuous_snd))
  refine ⟨u_opt, v_opt, w_opt, hmem, ?_⟩
  simpa [S, model7Stage1Efficiency_def, Prod.exists] using hmax

/-- Compactness attainment for `Model 8`: when inputs, intermediate products, and outputs of
`DMU_k` are strictly positive, `0 < Ek`, `0 ≤ ε`, and `Model 8` is feasible, there exists an
optimal multiplier triple `(u*, v*, w*)` attaining `P.model8Stage2Efficiency k Ek ε`. -/
theorem exists_isOptimal_model8 {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {Ek ε : ℝ} (hxk : ∀ i, 0 < P.inputs k i) (hzk : ∀ d, 0 < P.intermediates k d)
    (hyk : ∀ r, 0 < P.outputs k r) (hEk : 0 < Ek) (hε : 0 ≤ ε)
    (hfeas : ∃ u v w, P.IsModel8Feasible k Ek ε u v w) :
    ∃ u v w, P.IsModel8Feasible k Ek ε u v w ∧
      P.outputs k ⬝ᵥ v = P.model8Stage2Efficiency k Ek ε := by
  let S : Set ((Fin m → ℝ) × (Fin s → ℝ) × (Fin p → ℝ)) :=
    { q | P.IsModel8Feasible k Ek ε q.1 q.2.1 q.2.2 }
  let boxU : Set (Fin m → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc ε (1 / (Ek * P.inputs k i))
  let boxV : Set (Fin s → ℝ) := Set.pi Set.univ fun r ↦ Set.Icc ε (1 / P.outputs k r)
  let boxW : Set (Fin p → ℝ) := Set.pi Set.univ fun d ↦ Set.Icc ε (1 / P.intermediates k d)
  have hS_sub : S ⊆ boxU ×ˢ (boxV ×ˢ boxW) := by
    rintro ⟨u, v, w⟩ h
    have hu_le : (fun i ↦ Ek * P.inputs k i) ⬝ᵥ u ≤ 1 := by
      have hdot : (fun i ↦ Ek * P.inputs k i) ⬝ᵥ u = Ek * (P.inputs k ⬝ᵥ u) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      linarith [sub_eq_zero.mp h.2.1, h.obj_le_one]
    refine ⟨fun i _ ↦ ⟨h.2.2.2.2.2.1 i,
        coord_le_div_of_dot_le (fun i ↦ mul_pos hEk (hxk i))
          (fun j ↦ le_trans hε (h.2.2.2.2.2.1 j)) hu_le i⟩,
      fun r _ ↦ ⟨h.2.2.2.2.2.2.1 r,
        coord_le_div_of_dot_le hyk (fun j ↦ le_trans hε (h.2.2.2.2.2.2.1 j)) h.obj_le_one r⟩,
      fun d _ ↦ ⟨h.2.2.2.2.2.2.2 d,
        coord_le_div_of_dot_le hzk (fun j ↦ le_trans hε (h.2.2.2.2.2.2.2 j)) h.1.le d⟩⟩
  have hS_closed : IsClosed S :=
    (isClosed_eq ((continuous_dotProduct_right (P.intermediates k)).comp
      (continuous_snd.comp continuous_snd)) continuous_const).inter
      (isClosed_stageCommon P k Ek ε)
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  obtain ⟨⟨u_opt, v_opt, w_opt⟩, hmem, hmax⟩ :=
    exists_sSup_mem_of_isClosed_subset_box S (fun _ ↦ ε) (fun i ↦ 1 / (Ek * P.inputs k i))
      (fun _ ↦ ε) (fun r ↦ 1 / P.outputs k r) (fun _ ↦ ε) (fun d ↦ 1 / P.intermediates k d)
      hS_sub hS_closed ⟨(u₀, v₀, w₀), h₀⟩ (fun q ↦ P.outputs k ⬝ᵥ q.2.1)
      ((continuous_dotProduct_right (P.outputs k)).comp (continuous_fst.comp continuous_snd))
  refine ⟨u_opt, v_opt, w_opt, hmem, ?_⟩
  simpa [S, model8Stage2Efficiency_def, Prod.exists] using hmax

/-- Whenever `Model 7` is feasible, its optimal Stage 1 efficiency lies in `[Ek, 1]`. -/
theorem model7Stage1Efficiency_mem_Icc {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {Ek ε : ℝ} (hfeas : ∃ u v w, P.IsModel7Feasible k Ek ε u v w) :
    P.model7Stage1Efficiency k Ek ε ∈ Set.Icc Ek 1 := by
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  have hbdd : BddAbove { val | ∃ u v w, P.IsModel7Feasible k Ek ε u v w ∧
      val = P.intermediates k ⬝ᵥ w } :=
    ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩
  rw [model7Stage1Efficiency_def]
  exact ⟨le_trans h₀.le_obj (le_csSup hbdd ⟨u₀, v₀, w₀, h₀, rfl⟩),
    csSup_le ⟨_, u₀, v₀, w₀, h₀, rfl⟩ (by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one)⟩

/-- Whenever `0 ≤ Ek` and `Model 8` is feasible, its optimal Stage 2 efficiency lies in
`[Ek, 1]`. -/
theorem model8Stage2Efficiency_mem_Icc {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {Ek ε : ℝ} (hEk : 0 ≤ Ek)
    (hfeas : ∃ u v w, P.IsModel8Feasible k Ek ε u v w) :
    P.model8Stage2Efficiency k Ek ε ∈ Set.Icc Ek 1 := by
  obtain ⟨u₀, v₀, w₀, h₀⟩ := hfeas
  have hbdd : BddAbove { val | ∃ u v w, P.IsModel8Feasible k Ek ε u v w ∧
      val = P.outputs k ⬝ᵥ v } :=
    ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩
  rw [model8Stage2Efficiency_def]
  exact ⟨le_trans (h₀.le_obj hEk) (le_csSup hbdd ⟨u₀, v₀, w₀, h₀, rfl⟩),
    csSup_le ⟨_, u₀, v₀, w₀, h₀, rfl⟩ (by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one)⟩

/-- For `Model 7` (`Network_DEA_Crisp.tex:241`), when `0 < Ek` and `Model 7` is feasible, the
residual Stage 2 score `E_k^2 = E_k / E_k^1` satisfies `E_k^1 * E_k^2 = E_k` and
`E_k^2 ∈ [E_k, 1]`. -/
theorem model7_residual_mul_eq {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {Ek ε : ℝ} (hEk : 0 < Ek)
    (hfeas : ∃ u v w, P.IsModel7Feasible k Ek ε u v w) :
    let E1 := P.model7Stage1Efficiency k Ek ε
    E1 * (Ek / E1) = Ek ∧ Ek / E1 ∈ Set.Icc Ek 1 := by
  intro E1
  obtain ⟨hEk_le, hE1_le⟩ := P.model7Stage1Efficiency_mem_Icc hfeas
  have hE1_pos : 0 < E1 := lt_of_lt_of_le hEk hEk_le
  refine ⟨mul_div_cancel₀ Ek hE1_pos.ne', ?_, (div_le_one hE1_pos).mpr hEk_le⟩
  exact (le_div_iff₀ hE1_pos).mpr (mul_le_of_le_one_right hEk.le hE1_le)

/-- For `Model 8` (`Network_DEA_Crisp.tex:259`), when `0 < Ek` and `Model 8` is feasible, the
residual Stage 1 score `E_k^1 = E_k / E_k^2` satisfies `E_k^1 * E_k^2 = E_k` and
`E_k^1 ∈ [E_k, 1]`. -/
theorem model8_residual_mul_eq {n m p s : ℕ} (P : TwoStageNetwork n m p s)
    {k : Fin n} {Ek ε : ℝ} (hEk : 0 < Ek)
    (hfeas : ∃ u v w, P.IsModel8Feasible k Ek ε u v w) :
    let E2 := P.model8Stage2Efficiency k Ek ε
    (Ek / E2) * E2 = Ek ∧ Ek / E2 ∈ Set.Icc Ek 1 := by
  intro E2
  obtain ⟨hEk_le, hE2_le⟩ := P.model8Stage2Efficiency_mem_Icc hEk.le hfeas
  have hE2_pos : 0 < E2 := lt_of_lt_of_le hEk hEk_le
  refine ⟨div_mul_cancel₀ Ek hE2_pos.ne', ?_, (div_le_one hE2_pos).mpr hEk_le⟩
  exact (le_div_iff₀ hE2_pos).mpr (mul_le_of_le_one_right hEk.le hE2_le)

/-- Whenever `0 ≤ Ek` and both `Model 7` and `Model 8` are feasible at `Ek`, neither priority
stage efficiency is smaller than `Ek`. -/
theorem le_model7Stage1Efficiency_and_le_model8Stage2Efficiency {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {Ek ε : ℝ} (hEk : 0 ≤ Ek)
    (hfeas7 : ∃ u v w, P.IsModel7Feasible k Ek ε u v w)
    (hfeas8 : ∃ u v w, P.IsModel8Feasible k Ek ε u v w) :
    Ek ≤ P.model7Stage1Efficiency k Ek ε ∧ Ek ≤ P.model8Stage2Efficiency k Ek ε :=
  ⟨(P.model7Stage1Efficiency_mem_Icc hfeas7).1,
    (P.model8Stage2Efficiency_mem_Icc hEk hfeas8).1⟩

/-- When `DMU_k` has strictly positive inputs, intermediates, and outputs, `0 ≤ ε`, and
`Model 6` attains a strictly positive relational efficiency `Ek = P.relationalLinearEfficiency k ε`,
both priority stage efficiencies `E_k^1` (`Model 7`) and `E_k^2` (`Model 8`) are at least `Ek`
(`Network_DEA_Crisp.tex:444`). -/
theorem relationalLinearEfficiency_le_stage1_and_stage2 {n m p s : ℕ}
    (P : TwoStageNetwork n m p s) {k : Fin n} {ε : ℝ}
    (hxk : ∀ i, 0 < P.inputs k i) (hzk : ∀ d, 0 < P.intermediates k d)
    (hyk : ∀ r, 0 < P.outputs k r) (hε : 0 ≤ ε)
    (hfeas : ∃ u v w, P.IsRelationalLinearFeasible k ε u v w)
    (hEk : 0 < P.relationalLinearEfficiency k ε) :
    let Ek := P.relationalLinearEfficiency k ε
    Ek ≤ P.model7Stage1Efficiency k Ek ε ∧ Ek ≤ P.model8Stage2Efficiency k Ek ε := by
  intro Ek
  obtain ⟨u_opt, v_opt, w_opt, hopt, hval⟩ :=
    P.exists_isOptimal_relationalLinear hxk hzk hyk hε hfeas
  have hv_eq : P.outputs k ⬝ᵥ v_opt = Ek := by simpa [ccrLinearObj_def, Ek] using hval
  have h7 : P.IsModel7Feasible k Ek ε u_opt v_opt w_opt := by
    refine ⟨hopt, ?_⟩
    rw [hv_eq, hopt.1, mul_one, sub_self]
  have hw_pos : 0 < P.intermediates k ⬝ᵥ w_opt := by
    have hv_le_w : P.outputs k ⬝ᵥ v_opt ≤ P.intermediates k ⬝ᵥ w_opt :=
      sub_nonpos.mp (hopt.2.2.2.1 k)
    linarith
  obtain ⟨h8, _⟩ := h7.rescale_model8 hw_pos hε
  exact P.le_model7Stage1Efficiency_and_le_model8Stage2Efficiency hEk.le
    ⟨u_opt, v_opt, w_opt, h7⟩ ⟨_, _, _, h8⟩

end Model7AndModel8

section SingleIntermediateOutput

/-- Structural specialization to a single intermediate product (`p = 1`) and single final output
(`s = 1`) at `ε = 0` (covering Section 3 of `arXiv:2206.01561`): if `m ≥ 1`, all inputs,
intermediates, and outputs are strictly positive, and `k₀` minimizes `z_{j,0} / y_{j,0}` over
all `j`, then `Model 6` efficiency decomposes uniquely as
`E_k = E_k^1 * ((y_{k,0} / z_{k,0}) * (z_{k₀,0} / y_{k₀,0}))`, `Model 7` uniquely attains
`P.stage1LinearEfficiency k 0`, and `Model 8` uniquely attains
`(P.outputs k 0 / P.intermediates k 0) * (P.intermediates k₀ 0 / P.outputs k₀ 0)`. -/
theorem relationalLinearEfficiency_singleIO_eq {n m : ℕ} [Nonempty (Fin m)]
    (P : TwoStageNetwork n m 1 1) {k₀ : Fin n} (k : Fin n)
    (hx_pos : ∀ j i, 0 < P.inputs j i) (hz_pos : ∀ j, 0 < P.intermediates j 0)
    (hy_pos : ∀ j, 0 < P.outputs j 0)
    (hmin : ∀ j, P.intermediates k₀ 0 / P.outputs k₀ 0 ≤ P.intermediates j 0 / P.outputs j 0) :
    let ratio₀ := P.intermediates k₀ 0 / P.outputs k₀ 0
    let e2 := (P.outputs k 0 / P.intermediates k 0) * ratio₀
    P.relationalLinearEfficiency k 0 = P.stage1LinearEfficiency k 0 * e2 ∧
      P.model7Stage1Efficiency k (P.relationalLinearEfficiency k 0) 0 =
        P.stage1LinearEfficiency k 0 ∧
      P.model8Stage2Efficiency k (P.relationalLinearEfficiency k 0) 0 = e2 := by
  classical
  intro ratio₀ e2
  have hratio_pos : 0 < ratio₀ := div_pos (hz_pos k₀) (hy_pos k₀)
  have he2_pos : 0 < e2 := mul_pos (div_pos (hy_pos k) (hz_pos k)) hratio_pos
  obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
  let u₀ : Fin m → ℝ := fun i ↦ if i = i₀ then 1 / P.inputs k i₀ else 0
  have hxu_pos : ∀ j, 0 < P.inputs j ⬝ᵥ u₀ := fun j ↦ by
    simp only [dotProduct, u₀, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← div_eq_mul_one_div]
    exact div_pos (hx_pos j i₀) (hx_pos k i₀)
  have hxu_k : P.inputs k ⬝ᵥ u₀ = 1 := by
    simp only [dotProduct, u₀, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_one_div_cancel (hx_pos k i₀).ne'
  let M_fin : Finset ℝ := Finset.univ.image fun j ↦ (P.inputs j ⬝ᵥ u₀) / P.intermediates j 0
  have hM_ne : M_fin.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  let c₀ : ℝ := M_fin.min' hM_ne
  have hc₀_pos : 0 < c₀ := by
    refine (Finset.lt_min'_iff _ hM_ne).mpr ?_
    rintro _ hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, rfl⟩ := hmem
    exact div_pos (hxu_pos j) (hz_pos j)
  have hc₀_le : ∀ j, c₀ ≤ (P.inputs j ⬝ᵥ u₀) / P.intermediates j 0 := fun j ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let w₀ : Fin 1 → ℝ := fun _ ↦ c₀
  have hfeas1_pt : IsCcrLinearFeasible P.inputs P.intermediates k 0 u₀ w₀ := by
    refine ⟨hxu_k, fun j ↦ ?_, fun i ↦ ?_, fun _ ↦ hc₀_pos.le⟩
    · have hzw : P.intermediates j ⬝ᵥ w₀ = P.intermediates j 0 * c₀ := by
        simp only [dotProduct, Fin.sum_univ_one, w₀]
      rw [hzw]
      have hzw_le : P.intermediates j 0 * c₀ ≤ P.inputs j ⬝ᵥ u₀ := by
        rw [mul_comm]
        exact (le_div_iff₀ (hz_pos j)).mp (hc₀_le j)
      exact sub_nonpos.mpr hzw_le
    · dsimp only [u₀]
      split_ifs
      · exact div_nonneg zero_le_one (hx_pos k i₀).le
      · exact le_rfl
  have hfeas1 : ∃ u w, IsCcrLinearFeasible P.inputs P.intermediates k 0 u w := ⟨u₀, w₀, hfeas1_pt⟩
  have h1_pos : 0 < P.stage1LinearEfficiency k 0 := by
    rw [stage1LinearEfficiency_def, ccrLinearEfficiency_def]
    have hbdd1 : BddAbove
        { val | ∃ u w, IsCcrLinearFeasible P.inputs P.intermediates k 0 u w ∧
          val = ccrLinearObj P.intermediates k w } :=
      ⟨1, by rintro _ ⟨u, w, hf, rfl⟩; exact ccrLinearObj_le_one hf⟩
    have hzw0 : 0 < ccrLinearObj P.intermediates k w₀ := by
      simp only [ccrLinearObj_def, dotProduct, Fin.sum_univ_one, w₀]
      exact mul_pos (hz_pos k) hc₀_pos
    exact lt_of_lt_of_le hzw0 (le_csSup hbdd1 ⟨u₀, w₀, hfeas1_pt, rfl⟩)
  have hrel_of_stage1 : ∀ u w, IsCcrLinearFeasible P.inputs P.intermediates k 0 u w →
      P.IsRelationalLinearFeasible k 0 u (fun _ ↦ ratio₀ * w 0) w := by
    intro u w h1
    refine ⟨h1.1, fun j ↦ ?_, h1.2.1, fun j ↦ ?_, h1.2.2.1,
      fun _ ↦ mul_nonneg hratio_pos.le (h1.2.2.2 0), h1.2.2.2⟩
    · have hj_zy : P.outputs j 0 * ratio₀ ≤ P.intermediates j 0 :=
        ((le_div_iff₀ (hy_pos j)).mp (hmin j)).trans_eq' (mul_comm _ _)
      have hw_nonneg : 0 ≤ w 0 := h1.2.2.2 0
      have hv_le_w : P.outputs j ⬝ᵥ (fun _ ↦ ratio₀ * w 0) ≤ P.intermediates j ⬝ᵥ w := by
        simp only [dotProduct, Fin.sum_univ_one]
        nlinarith
      exact sub_nonpos.mpr (hv_le_w.trans (sub_nonpos.mp (h1.2.1 j)))
    · simp only [dotProduct, Fin.sum_univ_one]
      have hj_zy : P.outputs j 0 * ratio₀ ≤ P.intermediates j 0 :=
        ((le_div_iff₀ (hy_pos j)).mp (hmin j)).trans_eq' (mul_comm _ _)
      have hw_nonneg : 0 ≤ w 0 := h1.2.2.2 0
      nlinarith
  have hstage1_bound : ∀ u v w, P.IsRelationalLinearFeasible k 0 u v w → v 0 ≤ ratio₀ * w 0 := by
    intro u v w hf
    have hk₀ := hf.2.2.2.1 k₀
    simp only [dotProduct, Fin.sum_univ_one] at hk₀
    have hy0 := hy_pos k₀
    have hmul : v 0 * P.outputs k₀ 0 ≤ w 0 * P.intermediates k₀ 0 := by linarith
    calc
      v 0 ≤ w 0 * P.intermediates k₀ 0 / P.outputs k₀ 0 := (le_div_iff₀ hy0).mpr hmul
      _ = ratio₀ * w 0 := by dsimp only [ratio₀]; ring
  have heq_rel : P.relationalLinearEfficiency k 0 = P.stage1LinearEfficiency k 0 * e2 := by
    rw [relationalLinearEfficiency_def, stage1LinearEfficiency_def, ccrLinearEfficiency_def]
    have hrel₀ := hrel_of_stage1 u₀ w₀ hfeas1_pt
    have hne6 :
        { val | ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w ∧
          val = ccrLinearObj P.outputs k v }.Nonempty := ⟨_, u₀, _, w₀, hrel₀, rfl⟩
    have hne1 :
        { val | ∃ u w, IsCcrLinearFeasible P.inputs P.intermediates k 0 u w ∧
          val = ccrLinearObj P.intermediates k w }.Nonempty := ⟨_, u₀, w₀, hfeas1_pt, rfl⟩
    have hbdd1 : BddAbove
        { val | ∃ u w, IsCcrLinearFeasible P.inputs P.intermediates k 0 u w ∧
          val = ccrLinearObj P.intermediates k w } :=
      ⟨1, by rintro _ ⟨u, w, hf, rfl⟩; exact ccrLinearObj_le_one hf⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne6 ?_
      rintro val ⟨u, v, w, hf, rfl⟩
      have hv_bound := hstage1_bound u v w hf
      have hw_le_sup : ccrLinearObj P.intermediates k w ≤
          sSup { val | ∃ u w, IsCcrLinearFeasible P.inputs P.intermediates k 0 u w ∧
            val = ccrLinearObj P.intermediates k w } :=
        le_csSup hbdd1 ⟨u, w, hf.toStage1Linear, rfl⟩
      have hobj_le : ccrLinearObj P.outputs k v ≤ ccrLinearObj P.intermediates k w * e2 := by
        simp only [ccrLinearObj_def, dotProduct, Fin.sum_univ_one]
        have hyk := hy_pos k
        have hzk := (hz_pos k).ne'
        have hstep1 : P.outputs k 0 * v 0 ≤ P.outputs k 0 * (ratio₀ * w 0) :=
          mul_le_mul_of_nonneg_left hv_bound hyk.le
        have hstep2 : P.outputs k 0 * (ratio₀ * w 0) = (P.intermediates k 0 * w 0) * e2 := by
          dsimp only [e2, ratio₀]; field_simp [hzk]
        exact hstep1.trans_eq hstep2
      exact hobj_le.trans (mul_le_mul_of_nonneg_right hw_le_sup he2_pos.le)
    · rw [← le_div_iff₀ he2_pos]
      refine csSup_le hne1 ?_
      rintro val ⟨u, w, hf, rfl⟩
      rw [le_div_iff₀ he2_pos]
      have hrel := hrel_of_stage1 u w hf
      have hbdd6 : BddAbove
          { val | ∃ u v w, P.IsRelationalLinearFeasible k 0 u v w ∧
            val = ccrLinearObj P.outputs k v } :=
        ⟨1, by rintro _ ⟨u', v', w', hf', rfl⟩; exact hf'.obj_le_one⟩
      have hle := le_csSup hbdd6 ⟨u, _, w, hrel, rfl⟩
      refine le_trans ?_ hle
      apply le_of_eq
      simp only [ccrLinearObj_def, dotProduct, Fin.sum_univ_one]
      dsimp only [e2, ratio₀]
      field_simp [(hz_pos k).ne']
  obtain ⟨u_opt, w_opt, hopt1, hopt1_val⟩ :=
    exists_isOptimal_ccrLinear (hx_pos k) (Fin.forall_fin_one.mpr (hz_pos k)) le_rfl hfeas1
  have hw_opt_eq : P.intermediates k ⬝ᵥ w_opt = P.stage1LinearEfficiency k 0 := by
    simpa [ccrLinearObj_def, stage1LinearEfficiency_def] using hopt1_val
  have hrel_opt := hrel_of_stage1 u_opt w_opt hopt1
  have h7_opt : P.IsModel7Feasible k (P.relationalLinearEfficiency k 0) 0
      u_opt (fun _ ↦ ratio₀ * w_opt 0) w_opt := by
    refine ⟨hrel_opt, ?_⟩
    rw [heq_rel, hrel_opt.1, mul_one]
    have hyw : P.outputs k ⬝ᵥ (fun _ ↦ ratio₀ * w_opt 0) =
        (P.intermediates k ⬝ᵥ w_opt) * e2 := by
      simp only [dotProduct, Fin.sum_univ_one]
      dsimp only [e2, ratio₀]
      field_simp [(hz_pos k).ne']
    rw [hyw, hw_opt_eq, stage1LinearEfficiency_def, sub_self]
  refine ⟨heq_rel, ?_, ?_⟩
  · rw [model7Stage1Efficiency_def]
    have hbdd7 : BddAbove
        { val | ∃ u v w, P.IsModel7Feasible k (P.relationalLinearEfficiency k 0) 0 u v w ∧
          val = P.intermediates k ⬝ᵥ w } :=
      ⟨1, by rintro _ ⟨u, v, w, hf, rfl⟩; exact hf.obj_le_one⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, u_opt, _, w_opt, h7_opt, rfl⟩ ?_
      rintro val ⟨u, v, w, hf, rfl⟩
      rw [stage1LinearEfficiency_def, ccrLinearEfficiency_def]
      exact le_csSup ⟨1, by rintro _ ⟨u', w', h1', rfl⟩; exact ccrLinearObj_le_one h1'⟩
        ⟨u, w, hf.1.toStage1Linear, rfl⟩
    · exact le_csSup hbdd7 ⟨u_opt, _, w_opt, h7_opt, hw_opt_eq.symm⟩
  · have h8_upper : ∀ u v w,
        P.IsModel8Feasible k (P.relationalLinearEfficiency k 0) 0 u v w →
        P.outputs k ⬝ᵥ v ≤ e2 := by
      intro u v w hf
      have hzk₀ := hf.2.2.2.2.1 k₀
      simp only [dotProduct, Fin.sum_univ_one] at hzk₀
      have hw_one : P.intermediates k 0 * w 0 = 1 := by
        simpa [dotProduct, Fin.sum_univ_one] using hf.1
      have hv_bound : v 0 ≤ ratio₀ * w 0 := by
        have hy0 := hy_pos k₀
        have hmul : v 0 * P.outputs k₀ 0 ≤ w 0 * P.intermediates k₀ 0 := by linarith
        calc
          v 0 ≤ w 0 * P.intermediates k₀ 0 / P.outputs k₀ 0 := (le_div_iff₀ hy0).mpr hmul
          _ = ratio₀ * w 0 := by dsimp only [ratio₀]; ring
      have hprod : P.outputs k 0 * v 0 ≤ e2 := by
        have hyk_nonneg : 0 ≤ P.outputs k 0 := (hy_pos k).le
        have hstep1 : P.outputs k 0 * v 0 ≤ P.outputs k 0 * (ratio₀ * w 0) :=
          mul_le_mul_of_nonneg_left hv_bound hyk_nonneg
        have hstep2 : P.outputs k 0 * (ratio₀ * w 0) = (P.intermediates k 0 * w 0) * e2 := by
          dsimp only [e2, ratio₀]; field_simp [(hz_pos k).ne']
        rw [hstep2, hw_one, one_mul] at hstep1
        exact hstep1
      simpa [dotProduct, Fin.sum_univ_one] using hprod
    have hw_pos : 0 < P.intermediates k ⬝ᵥ w_opt := hw_opt_eq.symm ▸ h1_pos
    obtain ⟨h8_opt, h8_val⟩ := h7_opt.rescale_model8 hw_pos le_rfl
    have hval_e2 :
        P.outputs k ⬝ᵥ ((P.intermediates k ⬝ᵥ w_opt)⁻¹ • (fun _ ↦ ratio₀ * w_opt 0)) = e2 := by
      rw [h8_val, stage2Ratio_def]
      simp only [dotProduct, Fin.sum_univ_one]
      have hw0_ne : w_opt 0 ≠ 0 := by
        intro h0
        simp only [dotProduct, Fin.sum_univ_one, h0, mul_zero] at hw_pos
        exact lt_irrefl 0 hw_pos
      dsimp only [e2, ratio₀]
      field_simp [(hz_pos k).ne', hw0_ne]
    rw [model8Stage2Efficiency_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, _, _, _, h8_opt, hval_e2.symm⟩ ?_
      rintro val ⟨u, v, w, hf, rfl⟩
      exact h8_upper u v w hf
    · exact le_csSup ⟨e2, by rintro _ ⟨u, v, w, hf, rfl⟩; exact h8_upper u v w hf⟩
        ⟨_, _, _, h8_opt, hval_e2.symm⟩

end SingleIntermediateOutput

end TwoStageNetwork

end Papers.arxiv_2206_01561
