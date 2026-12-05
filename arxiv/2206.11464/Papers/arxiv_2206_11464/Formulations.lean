module

/- Source paper attribution (adapted work):
   Adapted from: Sen Xue and Chuanhou Gao,
   "Use statistical analysis to approximate integrated order batching problem",
   arXiv:2206.11464 (2022-06-22), https://arxiv.org/abs/2206.11464.
   Copyright (c) 2022 Sen Xue and Chuanhou Gao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2206_11464.Warehouse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Return and S-Shape MIP Formulations for the Order Batching and Order Packing Problem

Formalization of the return-routing and S-shape-routing mixed-integer programming (MIP)
formulations from Section 2.2 and Section 3.1 of Sen Xue and Chuanhou Gao,
*"Use statistical analysis to approximate integrated order batching problem"*, `arXiv:2206.11464`
(`main.tex`), together with a repaired S-shape cumulative-ordinal
formulation.

## Main declarations

- **Return routing MIP**: `Papers.arxiv_2206_11464.ReturnPoint`,
  `Papers.arxiv_2206_11464.returnObj`, `Papers.arxiv_2206_11464.returnObj_def`,
  `Papers.arxiv_2206_11464.returnFeasible`, `Papers.arxiv_2206_11464.returnFeasible_def`,
  `Papers.arxiv_2206_11464.mem_returnFeasible_iff`, `Papers.arxiv_2206_11464.returnFixMinVal`,
  `Papers.arxiv_2206_11464.returnFixMinVal_def`, `Papers.arxiv_2206_11464.returnCanonicalZ`,
  `Papers.arxiv_2206_11464.returnCanonicalD`,
  `Papers.arxiv_2206_11464.returnCanonicalZ_eq_one_of_unique`,
  `Papers.arxiv_2206_11464.returnFixMinVal_unique_item`,
  `Papers.arxiv_2206_11464.projY_returnFeasible`,
  `Papers.arxiv_2206_11464.isMinOn_returnObj_fixedY`,
  `Papers.arxiv_2206_11464.sInf_returnObj_fixedY`,
  `Papers.arxiv_2206_11464.exists_isMinOn_returnObj`.
- **S-shape routing MIP**: `Papers.arxiv_2206_11464.SshapePoint`,
  `Papers.arxiv_2206_11464.sshapeObj`, `Papers.arxiv_2206_11464.sshapeObj_def`,
  `Papers.arxiv_2206_11464.sshapeFixObj`, `Papers.arxiv_2206_11464.sshapeFixObj_def`,
  `Papers.arxiv_2206_11464.sshapeFeasible`, `Papers.arxiv_2206_11464.sshapeFeasible_def`,
  `Papers.arxiv_2206_11464.mem_sshapeFeasible_iff`,
  `Papers.arxiv_2206_11464.projY_sshapeFeasible`,
  `Papers.arxiv_2206_11464.sshape_delta_upward_closed`,
  `Papers.arxiv_2206_11464.finite_sshapeFeasible`,
  `Papers.arxiv_2206_11464.exists_isMinOn_sshapeObj`,
  `Papers.arxiv_2206_11464.exists_isMinOn_sshapeFixObj`.
- **Repaired S-shape formulation**: `Papers.arxiv_2206_11464.sshapeRepairedFeasible`,
  `Papers.arxiv_2206_11464.sshapeRepairedFeasible_def`,
  `Papers.arxiv_2206_11464.mem_sshapeRepairedFeasible_iff`,
  `Papers.arxiv_2206_11464.sshapeRepaired_eq_cumulative_iff_linearBigM`,
  `Papers.arxiv_2206_11464.sshapeRepairedFeasible_q_eq`,
  `Papers.arxiv_2206_11464.sshapeRepairedFeasible_o_eq_one_iff`,
  `Papers.arxiv_2206_11464.sshapeFeasible_subset_sshapeRepairedFeasible`,
  `Papers.arxiv_2206_11464.mem_sshapeFeasible_iff_mem_sshapeRepairedFeasible`,
  `Papers.arxiv_2206_11464.projY_sshapeRepairedFeasible`,
  `Papers.arxiv_2206_11464.existsUnique_qou_of_delta_sshapeRepaired`,
  `Papers.arxiv_2206_11464.finite_sshapeRepairedFeasible`,
  `Papers.arxiv_2206_11464.exists_isMinOn_sshapeRepairedObj`,
  `Papers.arxiv_2206_11464.exists_isMinOn_sshapeRepairedFixObj`.
- **Concrete non-vacuity and separation**:
  `Papers.arxiv_2206_11464.exists_sshapeRepaired_not_sshapeFeasible`,
  `Papers.arxiv_2206_11464.sampleWarehouse_exists_isMinOn_returnObj`,
  `Papers.arxiv_2206_11464.sampleWarehouse_exists_isMinOn_sshapeObj`,
  `Papers.arxiv_2206_11464.sampleWarehouse_exists_isMinOn_sshapeRepairedObj`.

## Source correspondence

Anchored to `main.tex`:

- Line 161 (OBOPP degenerates to OBP when all items share a single type):
  `Papers.arxiv_2206_11464.returnCanonicalZ_eq_one_of_unique`,
  `Papers.arxiv_2206_11464.returnFixMinVal_unique_item`.
- Equations (`\ref{eq0}`–`\ref{db}`, lines 223–240) and (`\ref{return_fix}`, line 293):
  return-strategy objective and feasible set (`Papers.arxiv_2206_11464.ReturnPoint`,
  `Papers.arxiv_2206_11464.returnObj`, `Papers.arxiv_2206_11464.returnFeasible`,
  `Papers.arxiv_2206_11464.returnFixMinVal`,
  `Papers.arxiv_2206_11464.isMinOn_returnObj_fixedY`,
  `Papers.arxiv_2206_11464.exists_isMinOn_returnObj`).
- Equations (`\ref{objs}`–`\ref{o}`, lines 246–263) and (`\ref{Sshape_fix}`, line 298):
  S-shape objective, fixed-`y` objective, and feasible set
  (`Papers.arxiv_2206_11464.SshapePoint`, `Papers.arxiv_2206_11464.sshapeObj`,
  `Papers.arxiv_2206_11464.sshapeFixObj`, `Papers.arxiv_2206_11464.sshapeFeasible`,
  `Papers.arxiv_2206_11464.finite_sshapeFeasible`,
  `Papers.arxiv_2206_11464.exists_isMinOn_sshapeObj`,
  `Papers.arxiv_2206_11464.exists_isMinOn_sshapeFixObj`).
- Line 275 (`Proj_y(P^R_{IJKB}) = Proj_y(P^S_{IJKB}) = M_{IJ}`):
  `Papers.arxiv_2206_11464.projY_returnFeasible`,
  `Papers.arxiv_2206_11464.projY_sshapeFeasible`,
  `Papers.arxiv_2206_11464.projY_sshapeRepairedFeasible`.

## Formalization notes

- In `main.tex` equation (`\ref{middleboundw}`, line 256), the
  constraint `q_{j(b+1)} - q_{jb} = q_{j(b+1)}(1 - δ_{jb}) + δ_{jb}` implies `q_{jb} = 0` when
  `δ_{jb} = 0` and `q_{j(b+1)} = q_{jb} + 1` when `δ_{jb} = 1`. Together with
  (`\ref{lowerboundw}`) and (`\ref{upperboundw}`), this forces `δ_{jb}` to be upward-closed in `b`
  (`Papers.arxiv_2206_11464.sshape_delta_upward_closed`), excluding batches that visit an earlier
  aisle without visiting all subsequent aisles
  (`Papers.arxiv_2206_11464.exists_sshapeRepaired_not_sshapeFeasible`).
  `Papers.arxiv_2206_11464.sshapeRepairedFeasible` replaces (`\ref{middleboundw}`) with
  `q_{jb} = δ_{jb} ∑_{b' ≤ b} δ_{jb'}` while preserving the `y`-projection and unique auxiliary
  determination (`Papers.arxiv_2206_11464.existsUnique_qou_of_delta_sshapeRepaired`).
- Equation (`\ref{objs}`, line 247) uses `2 l_b o_{jb}` in the S-shape travel term, whereas
  equation (`\ref{Sshape_fix}`, line 298) uses `l_b δ_{jb}` without the factor of `2` and with
  `δ_{jb}` in place of `o_{jb}`. Both expressions are formalized separately as
  `Papers.arxiv_2206_11464.sshapeObj` and `Papers.arxiv_2206_11464.sshapeFixObj`.
-/

@[expose] public section

namespace Papers.arxiv_2206_11464

/-! ### Decision-variable spaces -/

/-- Decision-variable space `(y, z, d)` for the return routing MIP formulation. -/
abbrev ReturnPoint (I K J : Type*) (m : ℕ) :=
  (I → J → ℝ) × (J → K → ℝ) × (J → Fin m → ℝ)

/-- Decision-variable space `(y, z, δ, q, o, u)` for the S-shape routing MIP formulation. -/
abbrev SshapePoint (I K J : Type*) (m : ℕ) :=
  (I → J → ℝ) × (J → K → ℝ) × (J → Fin m → ℝ) ×
    (J → Fin m → ℝ) × (J → Fin m → ℝ) × (J → Fin m → ℝ)

/-! ### Common finiteness and big-`M` helpers -/

/-- The order-partition integer set `M_{IJ}` is finite. -/
theorem finite_partitionSet (I J : Type*) [Fintype I] [Fintype J] (C : ℕ) :
    (partitionSet I J C).Finite := by
  classical
  let f : (I → J → Bool) → (I → J → ℝ) := fun t i j ↦ if t i j then 1 else 0
  refine (Set.finite_range f).subset fun y hy ↦ ?_
  rw [mem_partitionSet_iff, isBatchAssign_iff] at hy
  refine ⟨fun i j ↦ decide (y i j = 1), funext fun i ↦ funext fun j ↦ ?_⟩
  rcases hy.1 i j with h0 | h1
  · simp [f, h0]
  · simp [f, h1]

section PartitionHelpers

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma sum_subset_batchAssign_le {C : ℕ} {y : I → J → ℝ} (hy : IsBatchAssign C y)
    (s : Finset I) (j : J) :
    ∑ i ∈ s, y i j ≤ (min C s.card : ℝ) := by
  rw [isBatchAssign_iff] at hy
  have hnonneg : ∀ i, 0 ≤ y i j := fun i ↦ by
    rcases hy.1 i j with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  have hle1 : ∀ i, y i j ≤ 1 := fun i ↦ by
    rcases hy.1 i j with h0 | h1
    · rw [h0]; exact zero_le_one
    · rw [h1]
  have hcap : ∑ i ∈ s, y i j ≤ (C : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg hnonneg).trans_eq (hy.2.2 j)
  have hcard : ∑ i ∈ s, y i j ≤ (s.card : ℝ) := by
    calc
      ∑ i ∈ s, y i j ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = (s.card : ℝ) := by simp
  exact le_min hcap hcard

end PartitionHelpers

/-! ### Return strategy MIP formulation -/

section ReturnFormulation

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Objective function of the return-strategy OBOPP formulation. -/
noncomputable def returnObj (W : Warehouse I K J) (p : ReturnPoint I K J W.numAisles) : ℝ :=
  W.tau * ∑ j : J, ∑ k : K, p.2.1 j k +
    (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, 2 * p.2.2 j b

lemma returnObj_def (W : Warehouse I K J) (p : ReturnPoint I K J W.numAisles) :
    returnObj W p =
      W.tau * ∑ j : J, ∑ k : K, p.2.1 j k +
        (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, 2 * p.2.2 j b :=
  rfl

/-- Feasible set `P^R_{IJKB}` of the return-strategy OBOPP formulation. -/
def returnFeasible (W : Warehouse I K J) : Set (ReturnPoint I K J W.numAisles) :=
  { p | IsBatchAssign W.capacity p.1 ∧
    (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
    (∀ i j b, furthestPos W i b * p.1 i j ≤ p.2.2 j b) ∧
    (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
    (∀ j b, 0 ≤ p.2.2 j b) }

lemma returnFeasible_def (W : Warehouse I K J) :
    returnFeasible W =
      { p | IsBatchAssign W.capacity p.1 ∧
        (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
        (∀ i j b, furthestPos W i b * p.1 i j ≤ p.2.2 j b) ∧
        (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
        (∀ j b, 0 ≤ p.2.2 j b) } :=
  rfl

@[simp, grind =]
lemma mem_returnFeasible_iff (W : Warehouse I K J) (p : ReturnPoint I K J W.numAisles) :
    p ∈ returnFeasible W ↔
      IsBatchAssign W.capacity p.1 ∧
      (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
      (∀ i j b, furthestPos W i b * p.1 i j ≤ p.2.2 j b) ∧
      (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
      (∀ j b, 0 ≤ p.2.2 j b) :=
  Iff.rfl

/-- Optimal return objective value at a fixed order-batch assignment `y`. -/
noncomputable def returnFixMinVal (W : Warehouse I K J) (y : I → J → ℝ) : ℝ := by
  classical
  exact
    W.tau * ∑ j : J, ∑ k : K, (if ∃ i ∈ ordersWithItem W k, y i j = 1 then (1 : ℝ) else 0) +
      (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles,
        2 * (Finset.univ.fold max (0 : ℝ) (fun i ↦ if y i j = 1 then furthestPos W i b else 0))

lemma returnFixMinVal_def (W : Warehouse I K J) (y : I → J → ℝ) :
    returnFixMinVal W y = by
      classical
      exact
        W.tau * ∑ j : J, ∑ k : K, (if ∃ i ∈ ordersWithItem W k, y i j = 1 then (1 : ℝ) else 0) +
          (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles,
            2 * (Finset.univ.fold max (0 : ℝ)
              (fun i ↦ if y i j = 1 then furthestPos W i b else 0)) :=
  rfl

/-- Canonical item-incidence indicator `z*_{jk}` associated with a batch assignment `y`. -/
noncomputable def returnCanonicalZ (W : Warehouse I K J) (y : I → J → ℝ)
    (j : J) (k : K) : ℝ := by
  classical exact if ∃ i ∈ ordersWithItem W k, y i j = 1 then 1 else 0

lemma returnCanonicalZ_def (W : Warehouse I K J) (y : I → J → ℝ) (j : J) (k : K) :
    returnCanonicalZ W y j k =
      by classical exact if ∃ i ∈ ordersWithItem W k, y i j = 1 then 1 else 0 :=
  rfl

/-- Canonical aisle-depth vector `d*_{jb}` associated with a batch assignment `y`. -/
noncomputable def returnCanonicalD (W : Warehouse I K J) (y : I → J → ℝ)
    (j : J) (b : Fin W.numAisles) : ℝ := by
  classical
  exact Finset.univ.fold max (0 : ℝ) (fun i ↦ if y i j = 1 then furthestPos W i b else 0)

lemma returnCanonicalD_def (W : Warehouse I K J) (y : I → J → ℝ)
    (j : J) (b : Fin W.numAisles) :
    returnCanonicalD W y j b = by
      classical
      exact Finset.univ.fold max (0 : ℝ) (fun i ↦ if y i j = 1 then furthestPos W i b else 0) :=
  rfl

private lemma returnCanonicalZ_eq3 (W : Warehouse I K J) (hM : HasSufficientBigM W)
    {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y) (j : J) (k : K) :
    ∑ i ∈ ordersWithItem W k, y i j ≤ W.bigMK k * returnCanonicalZ W y j k := by
  classical
  rw [returnCanonicalZ_def]
  rw [hasSufficientBigM_def] at hM
  rw [isBatchAssign_iff] at hy
  split_ifs with hex
  · rw [mul_one]
    exact (sum_subset_batchAssign_le hy (ordersWithItem W k) j).trans (hM.1 k)
  · rw [mul_zero]
    have hzero : ∀ i ∈ ordersWithItem W k, y i j = 0 := fun i hi ↦ by
      have hne : y i j ≠ 1 := fun h1 ↦ hex ⟨i, hi, h1⟩
      exact (hy.1 i j).resolve_right hne
    simp [Finset.sum_eq_zero hzero]

private lemma returnCanonical_mem (W : Warehouse I K J) (hM : HasSufficientBigM W)
    {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y) :
    (y, returnCanonicalZ W y, returnCanonicalD W y) ∈ returnFeasible W := by
  classical
  rw [mem_returnFeasible_iff]
  dsimp only
  refine ⟨hy, fun j k ↦ returnCanonicalZ_eq3 W hM hy j k, ?_, ?_, ?_⟩
  · intro i j b
    rw [returnCanonicalD_def, Finset.le_fold_max]
    rw [isBatchAssign_iff] at hy
    rcases hy.1 i j with h0 | h1
    · left
      simp [h0]
    · right
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp [h1]
  · intro j k
    rw [returnCanonicalZ_def]
    split_ifs <;> simp
  · intro j b
    rw [returnCanonicalD_def, Finset.le_fold_max]
    exact Or.inl le_rfl

/-- Under sufficient big-`M` bounds, the `y`-projection of `P^R_{IJKB}` equals `M_{IJ}`. -/
theorem projY_returnFeasible (W : Warehouse I K J) (hM : HasSufficientBigM W) :
    Prod.fst '' returnFeasible W = partitionSet I J W.capacity := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_returnFeasible_iff] at hp
    rw [mem_partitionSet_iff]
    exact hp.1
  · intro hy
    rw [mem_partitionSet_iff] at hy
    exact ⟨(y, returnCanonicalZ W y, returnCanonicalD W y), returnCanonical_mem W hM hy, rfl⟩

/-- At a fixed batch assignment `y`, under valid objective weight and sufficient big-`M`
bounds, `(y, z*, d*)` is feasible, attains `returnFixMinVal W y`, and minimizes `returnObj W`
over the fiber `{ p ∈ returnFeasible W | p.1 = y }`. -/
theorem isMinOn_returnObj_fixedY (W : Warehouse I K J)
    (hw : HasValidWeight W) (hM : HasSufficientBigM W)
    {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y) :
    (y, returnCanonicalZ W y, returnCanonicalD W y) ∈ returnFeasible W ∧
    returnObj W (y, returnCanonicalZ W y, returnCanonicalD W y) = returnFixMinVal W y ∧
    IsMinOn (returnObj W) { p ∈ returnFeasible W | p.1 = y }
      (y, returnCanonicalZ W y, returnCanonicalD W y) := by
  classical
  refine ⟨returnCanonical_mem W hM hy, ?_, ?_⟩
  · simp [returnObj_def, returnFixMinVal_def, returnCanonicalZ_def, returnCanonicalD_def]
  · rw [isMinOn_iff]
    rintro ⟨y', z, d⟩ ⟨hp, hy'⟩
    dsimp only at hy'
    rw [mem_returnFeasible_iff] at hp
    dsimp only at hp
    rw [hy'] at hp
    rcases hp with ⟨hy', h3, h4, hzd, hdb⟩
    rw [isBatchAssign_iff] at hy'
    rw [hasValidWeight_iff] at hw
    have hz_le : ∀ j k, returnCanonicalZ W y j k ≤ z j k := fun j k ↦ by
      rw [returnCanonicalZ_def]
      split_ifs with hex
      · obtain ⟨i₀, hi₀, hi₀1⟩ := hex
        have hnonneg : ∀ i ∈ ordersWithItem W k, 0 ≤ y i j := fun i _ ↦ by
          rcases hy'.1 i j with h0 | h1
          · rw [h0]
          · rw [h1]; exact zero_le_one
        have h1le : (1 : ℝ) ≤ W.bigMK k * z j k := by
          calc
            (1 : ℝ) = y i₀ j := hi₀1.symm
            _ ≤ ∑ i ∈ ordersWithItem W k, y i j :=
              Finset.single_le_sum hnonneg hi₀
            _ ≤ W.bigMK k * z j k := h3 j k
        rcases hzd j k with hz0 | hz1
        · exfalso
          rw [hz0, mul_zero] at h1le
          linarith
        · rw [hz1]
      · rcases hzd j k with hz0 | hz1
        · rw [hz0]
        · rw [hz1]; exact zero_le_one
    have hd_le : ∀ j b, returnCanonicalD W y j b ≤ d j b := fun j b ↦ by
      rw [returnCanonicalD_def, Finset.fold_max_le]
      refine ⟨hdb j b, fun i _ ↦ ?_⟩
      split_ifs with hi1
      · simpa [hi1] using h4 i j b
      · exact hdb j b
    rw [returnObj_def, returnObj_def]
    dsimp only
    have hsumZ :
        ∑ j : J, ∑ k : K, returnCanonicalZ W y j k ≤ ∑ j : J, ∑ k : K, z j k :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hz_le j k
    have hsumD :
        ∑ j : J, ∑ b : Fin W.numAisles, 2 * returnCanonicalD W y j b ≤
          ∑ j : J, ∑ b : Fin W.numAisles, 2 * d j b :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hd_le j b) (by norm_num)
    have htau1 : 0 ≤ 1 - W.tau := sub_nonneg.mpr hw.2
    exact add_le_add
      (mul_le_mul_of_nonneg_left hsumZ hw.1)
      (mul_le_mul_of_nonneg_left hsumD htau1)

/-- Under valid objective weight and sufficient big-`M` bounds, at a feasible batch assignment
`y`, the infimum of `returnObj W` over `{ p ∈ returnFeasible W | p.1 = y }` equals
`returnFixMinVal W y`. -/
theorem sInf_returnObj_fixedY (W : Warehouse I K J)
    (hw : HasValidWeight W) (hM : HasSufficientBigM W)
    {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y) :
    sInf (returnObj W '' { p ∈ returnFeasible W | p.1 = y }) = returnFixMinVal W y := by
  obtain ⟨hmem, hval, hmin⟩ := isMinOn_returnObj_fixedY W hw hM hy
  let pStar : ReturnPoint I K J W.numAisles :=
    (y, returnCanonicalZ W y, returnCanonicalD W y)
  have hpStar : pStar ∈ { p ∈ returnFeasible W | p.1 = y } := ⟨hmem, rfl⟩
  have hne : (returnObj W '' { p ∈ returnFeasible W | p.1 = y }).Nonempty :=
    ⟨returnObj W pStar, pStar, hpStar, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← hval]
    exact csInf_le hmin.bddBelow ⟨pStar, hpStar, rfl⟩
  · rw [← hval]
    refine le_csInf hne ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmin hp

/-- Under balanced cardinalities, valid objective weight, and sufficient big-`M` constants, the
return-strategy MIP attains its minimum over `returnFeasible W`. -/
theorem exists_isMinOn_returnObj (W : Warehouse I K J)
    (hbal : IsBalanced I J W.capacity) (hw : HasValidWeight W) (hM : HasSufficientBigM W) :
    ∃ p ∈ returnFeasible W, IsMinOn (returnObj W) (returnFeasible W) p := by
  rw [isBalanced_iff] at hbal
  obtain ⟨y0, hy0⟩ := exists_isBatchAssign_of_card_eq hbal
  have hne : (partitionSet I J W.capacity).Nonempty := ⟨y0, hy0⟩
  obtain ⟨yStar, hyStar, hyMin⟩ :=
    Set.exists_min_image (partitionSet I J W.capacity) (returnFixMinVal W)
      (finite_partitionSet I J W.capacity) hne
  rw [mem_partitionSet_iff] at hyStar
  obtain ⟨hmemStar, hvalStar, _⟩ := isMinOn_returnObj_fixedY W hw hM hyStar
  refine ⟨(yStar, returnCanonicalZ W yStar, returnCanonicalD W yStar), hmemStar, fun p hp ↦ ?_⟩
  have hpY : p.1 ∈ partitionSet I J W.capacity := by
    rw [mem_returnFeasible_iff] at hp
    rw [mem_partitionSet_iff]
    exact hp.1
  have hpY_assign : IsBatchAssign W.capacity p.1 := mem_partitionSet_iff.mp hpY
  obtain ⟨_, hvalP, hminP⟩ := isMinOn_returnObj_fixedY W hw hM hpY_assign
  have hpFiber : p ∈ { q ∈ returnFeasible W | q.1 = p.1 } := ⟨hp, rfl⟩
  calc
    returnObj W (yStar, returnCanonicalZ W yStar, returnCanonicalD W yStar) =
        returnFixMinVal W yStar := hvalStar
    _ ≤ returnFixMinVal W p.1 := hyMin p.1 hpY
    _ = returnObj W (p.1, returnCanonicalZ W p.1, returnCanonicalD W p.1) := hvalP.symm
    _ ≤ returnObj W p := hminP hpFiber

/-- When all items have the same type (`[Unique K]`) and `0 < W.capacity`, every batch includes
every item type `k`, so `returnCanonicalZ W y j k = 1`. -/
theorem returnCanonicalZ_eq_one_of_unique (W : Warehouse I K J) [Unique K]
    (hcap : 0 < W.capacity) {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y)
    (j : J) (k : K) :
    returnCanonicalZ W y j k = 1 := by
  classical
  rw [returnCanonicalZ_def]
  split_ifs with hex
  · rfl
  · exfalso
    have hall : ∀ i : I, k ∈ W.orderItems i := fun i ↦ by
      obtain ⟨k', hk'⟩ := W.orderItems_nonempty i
      rwa [Subsingleton.elim k' k] at hk'
    rw [isBatchAssign_iff] at hy
    have hzero : ∀ i : I, y i j = 0 := fun i ↦ by
      have hne : y i j ≠ 1 := fun h1 ↦ hex ⟨i, mem_ordersWithItem_iff.mpr (hall i), h1⟩
      exact (hy.1 i j).resolve_right hne
    have hsum : (W.capacity : ℝ) = 0 := by
      simpa [hzero] using (hy.2.2 j).symm
    have hpos : (0 : ℝ) < (W.capacity : ℝ) := Nat.cast_pos.mpr hcap
    linarith

/-- Under a single item type (`[Unique K]`) and `0 < W.capacity`, the packing-time term in
`returnFixMinVal W y` reduces to the constant `W.tau * |J|`, leaving a pure OBP objective. -/
theorem returnFixMinVal_unique_item (W : Warehouse I K J) [Unique K]
    (hcap : 0 < W.capacity) {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y) :
    returnFixMinVal W y =
      W.tau * (Fintype.card J : ℝ) +
        (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, 2 * returnCanonicalD W y j b := by
  classical
  have hz : ∀ j : J, ∀ k : K,
      (if ∃ i ∈ ordersWithItem W k, y i j = 1 then (1 : ℝ) else 0) = 1 := fun j k ↦ by
    have h := returnCanonicalZ_eq_one_of_unique W hcap hy j k
    rwa [returnCanonicalZ_def] at h
  have hsum :
      ∑ j : J, ∑ k : K, (if ∃ i ∈ ordersWithItem W k, y i j = 1 then (1 : ℝ) else 0) =
        (Fintype.card J : ℝ) := by
    calc
      ∑ j : J, ∑ k : K, (if ∃ i ∈ ordersWithItem W k, y i j = 1 then (1 : ℝ) else 0) =
          ∑ _j : J, ∑ _k : K, (1 : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hz j k
      _ = (Fintype.card J : ℝ) := by simp
  rw [returnFixMinVal_def, hsum]
  simp [returnCanonicalD_def]

end ReturnFormulation

/-! ### S-shape strategy MIP formulation -/

section SshapeFormulation

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Objective function of the S-shape OBOPP formulation. -/
noncomputable def sshapeObj (W : Warehouse I K J) (p : SshapePoint I K J W.numAisles) : ℝ :=
  W.tau * ∑ j : J, ∑ k : K, p.2.1 j k +
    (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, 2 * W.aisleLen b * p.2.2.2.2.1 j b

lemma sshapeObj_def (W : Warehouse I K J) (p : SshapePoint I K J W.numAisles) :
    sshapeObj W p =
      W.tau * ∑ j : J, ∑ k : K, p.2.1 j k +
        (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, 2 * W.aisleLen b * p.2.2.2.2.1 j b :=
  rfl

/-- Fixed-`y` S-shape objective expression weighting aisle visitation indicators `δ_{jb}` by
`l_b`. -/
noncomputable def sshapeFixObj (W : Warehouse I K J) (p : SshapePoint I K J W.numAisles) : ℝ :=
  W.tau * ∑ j : J, ∑ k : K, p.2.1 j k +
    (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, W.aisleLen b * p.2.2.1 j b

lemma sshapeFixObj_def (W : Warehouse I K J) (p : SshapePoint I K J W.numAisles) :
    sshapeFixObj W p =
      W.tau * ∑ j : J, ∑ k : K, p.2.1 j k +
        (1 - W.tau) * ∑ j : J, ∑ b : Fin W.numAisles, W.aisleLen b * p.2.2.1 j b :=
  rfl

/-- Feasible set `P^S_{IJKB}` of the S-shape OBOPP formulation. -/
def sshapeFeasible (W : Warehouse I K J) : Set (SshapePoint I K J W.numAisles) :=
  { p | IsBatchAssign W.capacity p.1 ∧
    (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
    (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
    (∀ j b, ∑ i ∈ ordersInAisle W b, p.1 i j ≤ W.bigMB b * p.2.2.1 j b) ∧
    (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
    (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
    (∀ j (b : Fin W.numAisles) (hb : b.1 + 1 < W.numAisles),
      p.2.2.2.1 j ⟨b.1 + 1, hb⟩ - p.2.2.2.1 j b =
        p.2.2.2.1 j ⟨b.1 + 1, hb⟩ * (1 - p.2.2.1 j b) + p.2.2.1 j b) ∧
    (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
    (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
    (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
    (∀ j b, ∃ n : ℤ, p.2.2.2.2.2 j b = (n : ℝ)) ∧
    (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) }

lemma sshapeFeasible_def (W : Warehouse I K J) :
    sshapeFeasible W =
      { p | IsBatchAssign W.capacity p.1 ∧
        (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
        (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
        (∀ j b, ∑ i ∈ ordersInAisle W b, p.1 i j ≤ W.bigMB b * p.2.2.1 j b) ∧
        (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
        (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
        (∀ j (b : Fin W.numAisles) (hb : b.1 + 1 < W.numAisles),
          p.2.2.2.1 j ⟨b.1 + 1, hb⟩ - p.2.2.2.1 j b =
            p.2.2.2.1 j ⟨b.1 + 1, hb⟩ * (1 - p.2.2.1 j b) + p.2.2.1 j b) ∧
        (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
        (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
        (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
        (∀ j b, ∃ n : ℤ, p.2.2.2.2.2 j b = (n : ℝ)) ∧
        (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) } :=
  rfl

@[simp, grind =]
lemma mem_sshapeFeasible_iff (W : Warehouse I K J) (p : SshapePoint I K J W.numAisles) :
    p ∈ sshapeFeasible W ↔
      IsBatchAssign W.capacity p.1 ∧
      (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
      (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
      (∀ j b, ∑ i ∈ ordersInAisle W b, p.1 i j ≤ W.bigMB b * p.2.2.1 j b) ∧
      (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
      (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
      (∀ j (b : Fin W.numAisles) (hb : b.1 + 1 < W.numAisles),
        p.2.2.2.1 j ⟨b.1 + 1, hb⟩ - p.2.2.2.1 j b =
          p.2.2.2.1 j ⟨b.1 + 1, hb⟩ * (1 - p.2.2.1 j b) + p.2.2.1 j b) ∧
      (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
      (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
      (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
      (∀ j b, ∃ n : ℤ, p.2.2.2.2.2 j b = (n : ℝ)) ∧
      (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) :=
  Iff.rfl

/-- Under sufficient big-`M` bounds, the `y`-projection of `P^S_{IJKB}` equals `M_{IJ}`. -/
theorem projY_sshapeFeasible (W : Warehouse I K J) (hM : HasSufficientBigM W) :
    Prod.fst '' sshapeFeasible W = partitionSet I J W.capacity := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_sshapeFeasible_iff] at hp
    rw [mem_partitionSet_iff]
    exact hp.1
  · intro hy
    rw [mem_partitionSet_iff] at hy
    let z : J → K → ℝ := returnCanonicalZ W y
    let δ : J → Fin W.numAisles → ℝ := fun _ _ ↦ 1
    let q : J → Fin W.numAisles → ℝ := fun _ b ↦ ((b.1 + 1 : ℕ) : ℝ)
    let o : J → Fin W.numAisles → ℝ := fun _ b ↦ (((b.1 + 1) % 2 : ℕ) : ℝ)
    let u : J → Fin W.numAisles → ℝ := fun _ b ↦ (((b.1 + 1) / 2 : ℕ) : ℝ)
    refine ⟨(y, z, δ, q, o, u), ?_, rfl⟩
    rw [mem_sshapeFeasible_iff]
    refine ⟨hy, fun j k ↦ returnCanonicalZ_eq3 W hM hy j k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro j k
      dsimp [z]
      rw [returnCanonicalZ_def]
      split_ifs <;> simp
    · intro j b
      dsimp [δ]
      rw [mul_one]
      rw [hasSufficientBigM_def] at hM
      exact (sum_subset_batchAssign_le hy (ordersInAisle W b) j).trans (hM.2 b)
    · intro j b
      dsimp [q, δ]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr b.isLt
    · intro j b
      dsimp [q, δ]
      have h1 : (1 : ℕ) ≤ b.1 + 1 := Nat.succ_le_succ (Nat.zero_le b.1)
      exact_mod_cast h1
    · intro j b hb
      dsimp [q, δ]
      simp only [Nat.cast_add]
      ring
    · intro j b
      dsimp [q, o, u]
      have hdiv : b.1 + 1 = 2 * ((b.1 + 1) / 2) + (b.1 + 1) % 2 := (Nat.div_add_mod _ _).symm
      exact_mod_cast hdiv
    · intro j b
      exact Or.inr rfl
    · intro j b
      exact ⟨(b.1 + 1 : ℤ), by dsimp [q]; push_cast; rfl⟩
    · intro j b
      exact ⟨(((b.1 + 1) / 2 : ℕ) : ℤ), by dsimp [u]; rfl⟩
    · intro j b
      dsimp [o]
      rcases Nat.mod_two_eq_zero_or_one (b.1 + 1) with h0 | h1
      · left; simp [h0]
      · right; simp [h1]

private lemma sshape_q_ge_of_delta_eq_one {m : ℕ} {δ q : Fin m → ℝ}
    (hlower : ∀ b, δ b ≤ q b)
    (hmid : ∀ (b : Fin m) (hb : b.1 + 1 < m),
      q ⟨b.1 + 1, hb⟩ - q b = q ⟨b.1 + 1, hb⟩ * (1 - δ b) + δ b)
    (hδ : ∀ b, δ b = 0 ∨ δ b = 1)
    {b₀ b : Fin m} (hb₀ : δ b₀ = 1) (hle : b₀ ≤ b) :
    1 + ((b.1 - b₀.1 : ℕ) : ℝ) ≤ q b := by
  have hstep : ∀ d : ℕ, ∀ (h : b₀.1 + d < m), 1 + (d : ℝ) ≤ q ⟨b₀.1 + d, h⟩ := by
    intro d
    induction d with
    | zero =>
      intro h
      have heq : (⟨b₀.1 + 0, h⟩ : Fin m) = b₀ := Fin.ext (Nat.add_zero b₀.1)
      rw [heq]
      simpa [hb₀] using hlower b₀
    | succ d ih =>
      intro h'
      have h : b₀.1 + d < m := Nat.lt_of_succ_lt h'
      have ihd := ih h
      let c : Fin m := ⟨b₀.1 + d, h⟩
      have hne0 : q c ≠ 0 := by
        have hpos : (0 : ℝ) < 1 + (d : ℝ) := by positivity
        linarith
      have hc1 : δ c = 1 := by
        rcases hδ c with hc0 | hc1
        · exfalso
          have hm := hmid c h'
          rw [hc0, sub_zero, mul_one, add_zero, sub_eq_self] at hm
          exact hne0 hm
        · exact hc1
      have hm := hmid c h'
      rw [hc1, sub_self, mul_zero, zero_add] at hm
      have hnext : (⟨b₀.1 + (d + 1), h'⟩ : Fin m) = ⟨c.1 + 1, h'⟩ := rfl
      rw [hnext]
      push_cast
      linarith
  have hlt : b₀.1 + (b.1 - b₀.1) < m := by
    rw [Nat.add_sub_of_le hle]
    exact b.isLt
  have heqb : (⟨b₀.1 + (b.1 - b₀.1), hlt⟩ : Fin m) = b := Fin.ext (Nat.add_sub_of_le hle)
  simpa [heqb] using hstep (b.1 - b₀.1) hlt

private lemma sshape_delta_upward_closed_aux {m : ℕ} {δ q : Fin m → ℝ}
    (hupper : ∀ b, q b ≤ ∑ b', δ b')
    (hlower : ∀ b, δ b ≤ q b)
    (hmid : ∀ (b : Fin m) (hb : b.1 + 1 < m),
      q ⟨b.1 + 1, hb⟩ - q b = q ⟨b.1 + 1, hb⟩ * (1 - δ b) + δ b)
    (hδ : ∀ b, δ b = 0 ∨ δ b = 1)
    {b₁ b₂ : Fin m} (hb₁ : δ b₁ = 1) (hle : b₁ ≤ b₂) :
    δ b₂ = 1 := by
  classical
  have hq : 1 + ((b₂.1 - b₁.1 : ℕ) : ℝ) ≤ q b₂ :=
    sshape_q_ge_of_delta_eq_one hlower hmid hδ hb₁ hle
  by_cases hb₂_lt : b₂.1 + 1 < m
  · rcases hδ b₂ with hb₂0 | hb₂1
    · exfalso
      have hm := hmid b₂ hb₂_lt
      rw [hb₂0, sub_zero, mul_one, add_zero, sub_eq_self] at hm
      have hpos : (0 : ℝ) < 1 + ((b₂.1 - b₁.1 : ℕ) : ℝ) := by positivity
      linarith
    · exact hb₂1
  · rcases hδ b₂ with hb₂0 | hb₂1
    · exfalso
      let S : Finset (Fin m) := Finset.univ.filter fun c ↦ δ c = 1
      have hb₁S : b₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, hb₁⟩
      let c₀ : Fin m := S.min' ⟨b₁, hb₁S⟩
      have hc₀S : c₀ ∈ S := Finset.min'_mem S ⟨b₁, hb₁S⟩
      have hc₀1 : δ c₀ = 1 := (Finset.mem_filter.mp hc₀S).2
      have hc₀_le_b₁ : c₀ ≤ b₁ := Finset.min'_le S b₁ hb₁S
      have hq_c₀ : 1 + ((b₂.1 - c₀.1 : ℕ) : ℝ) ≤ q b₂ :=
        sshape_q_ge_of_delta_eq_one hlower hmid hδ hc₀1 (hc₀_le_b₁.trans hle)
      have hb₂_max : ∀ c : Fin m, c ≤ b₂ := fun c ↦ by
        change c.1 ≤ b₂.1
        omega
      have hS_sub : S ⊆ Finset.Ico c₀ b₂ := fun c hc ↦ by
        rw [Finset.mem_Ico]
        refine ⟨Finset.min'_le S c hc, lt_of_le_of_ne (hb₂_max c) ?_⟩
        intro heq
        have hc1 : δ c = 1 := (Finset.mem_filter.mp hc).2
        rw [heq, hb₂0] at hc1
        exact zero_ne_one hc1
      have hsum_eq : ∑ c : Fin m, δ c = (S.card : ℝ) := by
        calc
          ∑ c : Fin m, δ c = ∑ c : Fin m, (if c ∈ S then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            split_ifs with hc
            · exact (Finset.mem_filter.mp hc).2
            · have hne1 : δ c ≠ 1 := fun h1 ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1⟩)
              exact (hδ c).resolve_right hne1
          _ = ∑ _c ∈ S, (1 : ℝ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = (S.card : ℝ) := by simp
      have hcard_le : (S.card : ℝ) ≤ ((b₂.1 - c₀.1 : ℕ) : ℝ) := by
        have hle_nat : S.card ≤ (Finset.Ico c₀ b₂).card := Finset.card_le_card hS_sub
        rw [Fin.card_Ico] at hle_nat
        exact_mod_cast hle_nat
      have hupper_b₂ := hupper b₂
      linarith
    · exact hb₂1

/-- In `sshapeFeasible W`, the aisle-traversal indicator `δ j` is upward-closed in the aisle
index: `δ j b₁ = 1` and `b₁ ≤ b₂` force `δ j b₂ = 1`. -/
theorem sshape_delta_upward_closed (W : Warehouse I K J)
    {p : SshapePoint I K J W.numAisles} (hp : p ∈ sshapeFeasible W)
    {j : J} {b₁ b₂ : Fin W.numAisles} (hb₁ : p.2.2.1 j b₁ = 1) (hle : b₁ ≤ b₂) :
    p.2.2.1 j b₂ = 1 := by
  rw [mem_sshapeFeasible_iff] at hp
  rcases hp with ⟨_, _, _, _, hupper, hlower, hmid, _, hδ, _, _, _⟩
  exact sshape_delta_upward_closed_aux (hupper j) (hlower j) (hmid j) (hδ j) hb₁ hle

private lemma finite_sshapeBounds (W : Warehouse I K J) :
    Set.Finite { p : SshapePoint I K J W.numAisles |
      (∀ i j, p.1 i j = 0 ∨ p.1 i j = 1) ∧
      (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
      (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
      (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
      (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
      (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
      (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
      (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) } := by
  classical
  let f : (I → J → Bool) × (J → K → Bool) × (J → Fin W.numAisles → Bool) ×
      (J → Fin W.numAisles → Fin (W.numAisles + 1)) × (J → Fin W.numAisles → Bool) →
      SshapePoint I K J W.numAisles := fun t ↦
    let y : I → J → ℝ := fun i j ↦ if t.1 i j then 1 else 0
    let z : J → K → ℝ := fun j k ↦ if t.2.1 j k then 1 else 0
    let δ : J → Fin W.numAisles → ℝ := fun j b ↦ if t.2.2.1 j b then 1 else 0
    let q : J → Fin W.numAisles → ℝ := fun j b ↦ ((t.2.2.2.1 j b : ℕ) : ℝ)
    let o : J → Fin W.numAisles → ℝ := fun j b ↦ if t.2.2.2.2 j b then 1 else 0
    let u : J → Fin W.numAisles → ℝ := fun j b ↦ (q j b - o j b) / 2
    (y, z, δ, q, o, u)
  refine (Set.finite_range f).subset ?_
  rintro ⟨y, z, δ, q, o, u⟩ ⟨hy, hz, hδ, hupper, hlower, hodd, hq, ho⟩
  dsimp only at hy hz hδ hupper hlower hodd hq ho
  have hqNat : ∀ j b, ∃ m : Fin (W.numAisles + 1), (m.1 : ℝ) = q j b := fun j b ↦ by
    obtain ⟨n, hn⟩ := hq j b
    have hδ0 : 0 ≤ δ j b := by
      rcases hδ j b with h0 | h1
      · rw [h0]
      · rw [h1]; exact zero_le_one
    have hδ1 : ∀ b', δ j b' ≤ 1 := fun b' ↦ by
      rcases hδ j b' with h0 | h1
      · rw [h0]; exact zero_le_one
      · rw [h1]
    have hq0 : (0 : ℝ) ≤ (n : ℝ) := by
      rw [← hn]
      exact hδ0.trans (hlower j b)
    have hqm : (n : ℝ) ≤ (W.numAisles : ℝ) := by
      rw [← hn]
      calc
        q j b ≤ ∑ b' : Fin W.numAisles, δ j b' := hupper j b
        _ ≤ ∑ _b' : Fin W.numAisles, (1 : ℝ) := Finset.sum_le_sum fun b' _ ↦ hδ1 b'
        _ = (W.numAisles : ℝ) := by simp
    have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast hq0
    have hnm : n ≤ (W.numAisles : ℤ) := by exact_mod_cast hqm
    have hlt : n.toNat < W.numAisles + 1 := by omega
    refine ⟨⟨n.toNat, hlt⟩, ?_⟩
    have hcast : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg hn0]
    exact_mod_cast hcast.trans hn.symm
  choose qFin hqFin using hqNat
  refine ⟨(fun i j ↦ decide (y i j = 1), fun j k ↦ decide (z j k = 1),
      fun j b ↦ decide (δ j b = 1), qFin, fun j b ↦ decide (o j b = 1)), ?_⟩
  dsimp [f]
  refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
    (Prod.ext (funext fun j ↦ funext fun k ↦ ?_)
      (Prod.ext (funext fun j ↦ funext fun b ↦ ?_)
        (Prod.ext (funext fun j ↦ funext fun b ↦ ?_)
          (Prod.ext (funext fun j ↦ funext fun b ↦ ?_)
            (funext fun j ↦ funext fun b ↦ ?_)))))
  · rcases hy i j with h | h <;> simp [h]
  · rcases hz j k with h | h <;> simp [h]
  · rcases hδ j b with h | h <;> simp [h]
  · exact hqFin j b
  · rcases ho j b with h | h <;> simp [h]
  · dsimp only
    have hqjb : ((qFin j b : ℕ) : ℝ) = q j b := hqFin j b
    have hojb : (if decide (o j b = 1) then (1 : ℝ) else 0) = o j b := by
      rcases ho j b with h | h <;> simp [h]
    rw [hqjb, hojb, hodd j b]
    ring

/-- The feasible set `P^S_{IJKB}` of the S-shape MIP is finite. -/
theorem finite_sshapeFeasible (W : Warehouse I K J) : (sshapeFeasible W).Finite := by
  refine (finite_sshapeBounds W).subset fun p hp ↦ ?_
  rw [mem_sshapeFeasible_iff] at hp
  rcases hp with ⟨hy, _, hz, _, hupper, hlower, _, hodd, hδ, hq, _, ho⟩
  exact ⟨hy.1, hz, hδ, hupper, hlower, hodd, hq, ho⟩

/-- Under balanced cardinalities and sufficient big-`M` bounds, `sshapeObj W` attains its
minimum over `sshapeFeasible W`. -/
theorem exists_isMinOn_sshapeObj (W : Warehouse I K J)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    ∃ p ∈ sshapeFeasible W, IsMinOn (sshapeObj W) (sshapeFeasible W) p := by
  rw [isBalanced_iff] at hbal
  obtain ⟨y0, hy0⟩ := exists_isBatchAssign_of_card_eq hbal
  have hmem : y0 ∈ Prod.fst '' sshapeFeasible W := by
    rw [projY_sshapeFeasible W hM, mem_partitionSet_iff]
    exact hy0
  obtain ⟨p0, hp0, _⟩ := hmem
  exact Set.exists_min_image (sshapeFeasible W) (sshapeObj W)
    (finite_sshapeFeasible W) ⟨p0, hp0⟩

/-- Under balanced cardinalities and sufficient big-`M` bounds, `sshapeFixObj W` attains its
minimum over `sshapeFeasible W`. -/
theorem exists_isMinOn_sshapeFixObj (W : Warehouse I K J)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    ∃ p ∈ sshapeFeasible W, IsMinOn (sshapeFixObj W) (sshapeFeasible W) p := by
  rw [isBalanced_iff] at hbal
  obtain ⟨y0, hy0⟩ := exists_isBatchAssign_of_card_eq hbal
  have hmem : y0 ∈ Prod.fst '' sshapeFeasible W := by
    rw [projY_sshapeFeasible W hM, mem_partitionSet_iff]
    exact hy0
  obtain ⟨p0, hp0, _⟩ := hmem
  exact Set.exists_min_image (sshapeFeasible W) (sshapeFixObj W)
    (finite_sshapeFeasible W) ⟨p0, hp0⟩

end SshapeFormulation

/-! ### Repaired S-shape formulation -/

section SshapeRepairedFormulation

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

/-- Repaired feasible set for the S-shape formulation enforcing the cumulative-ordinal
constraint `q_{jb} = δ_{jb} ∑_{b' ≤ b} δ_{jb'}` in place of the upward-closing difference
equation. -/
def sshapeRepairedFeasible (W : Warehouse I K J) : Set (SshapePoint I K J W.numAisles) :=
  { p | IsBatchAssign W.capacity p.1 ∧
    (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
    (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
    (∀ j b, ∑ i ∈ ordersInAisle W b, p.1 i j ≤ W.bigMB b * p.2.2.1 j b) ∧
    (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
    (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
    (∀ j b, p.2.2.2.1 j b = p.2.2.1 j b * ∑ b' ∈ Finset.Iic b, p.2.2.1 j b') ∧
    (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
    (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
    (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
    (∀ j b, ∃ n : ℤ, p.2.2.2.2.2 j b = (n : ℝ)) ∧
    (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) }

lemma sshapeRepairedFeasible_def (W : Warehouse I K J) :
    sshapeRepairedFeasible W =
      { p | IsBatchAssign W.capacity p.1 ∧
        (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
        (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
        (∀ j b, ∑ i ∈ ordersInAisle W b, p.1 i j ≤ W.bigMB b * p.2.2.1 j b) ∧
        (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
        (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
        (∀ j b, p.2.2.2.1 j b = p.2.2.1 j b * ∑ b' ∈ Finset.Iic b, p.2.2.1 j b') ∧
        (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
        (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
        (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
        (∀ j b, ∃ n : ℤ, p.2.2.2.2.2 j b = (n : ℝ)) ∧
        (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) } :=
  rfl

@[simp, grind =]
lemma mem_sshapeRepairedFeasible_iff (W : Warehouse I K J)
    (p : SshapePoint I K J W.numAisles) :
    p ∈ sshapeRepairedFeasible W ↔
      IsBatchAssign W.capacity p.1 ∧
      (∀ j k, ∑ i ∈ ordersWithItem W k, p.1 i j ≤ W.bigMK k * p.2.1 j k) ∧
      (∀ j k, p.2.1 j k = 0 ∨ p.2.1 j k = 1) ∧
      (∀ j b, ∑ i ∈ ordersInAisle W b, p.1 i j ≤ W.bigMB b * p.2.2.1 j b) ∧
      (∀ j b, p.2.2.2.1 j b ≤ ∑ b', p.2.2.1 j b') ∧
      (∀ j b, p.2.2.1 j b ≤ p.2.2.2.1 j b) ∧
      (∀ j b, p.2.2.2.1 j b = p.2.2.1 j b * ∑ b' ∈ Finset.Iic b, p.2.2.1 j b') ∧
      (∀ j b, p.2.2.2.1 j b = 2 * p.2.2.2.2.2 j b + p.2.2.2.2.1 j b) ∧
      (∀ j b, p.2.2.1 j b = 0 ∨ p.2.2.1 j b = 1) ∧
      (∀ j b, ∃ n : ℤ, p.2.2.2.1 j b = (n : ℝ)) ∧
      (∀ j b, ∃ n : ℤ, p.2.2.2.2.2 j b = (n : ℝ)) ∧
      (∀ j b, p.2.2.2.2.1 j b = 0 ∨ p.2.2.2.2.1 j b = 1) :=
  Iff.rfl

/-- For binary `δ`, the quadratic cumulative constraint `q = δ * ∑_{b' ≤ b} δ_{b'}` is
equivalent to the linear big-`M` inequalities with `M = W.numAisles`. -/
theorem sshapeRepaired_eq_cumulative_iff_linearBigM (W : Warehouse I K J)
    {δ : J → Fin W.numAisles → ℝ} {q : J → Fin W.numAisles → ℝ}
    (hδ : ∀ j b, δ j b = 0 ∨ δ j b = 1) (j : J) (b : Fin W.numAisles) :
    q j b = δ j b * ∑ b' ∈ Finset.Iic b, δ j b' ↔
      0 ≤ q j b ∧
      q j b ≤ (W.numAisles : ℝ) * δ j b ∧
      q j b ≤ ∑ b' ∈ Finset.Iic b, δ j b' ∧
      (∑ b' ∈ Finset.Iic b, δ j b') - (W.numAisles : ℝ) * (1 - δ j b) ≤ q j b := by
  have hnonneg : 0 ≤ ∑ b' ∈ Finset.Iic b, δ j b' :=
    Finset.sum_nonneg fun b' _ ↦ by
      rcases hδ j b' with h0 | h1
      · rw [h0]
      · rw [h1]; exact zero_le_one
  have hle_m : ∑ b' ∈ Finset.Iic b, δ j b' ≤ (W.numAisles : ℝ) := by
    calc
      ∑ b' ∈ Finset.Iic b, δ j b' ≤ ∑ _b' ∈ Finset.Iic b, (1 : ℝ) :=
        Finset.sum_le_sum fun b' _ ↦ by
          rcases hδ j b' with h0 | h1
          · rw [h0]; exact zero_le_one
          · rw [h1]
      _ = ((Finset.Iic b).card : ℝ) := by simp
      _ ≤ (W.numAisles : ℝ) := by
        rw [Fin.card_Iic]
        exact_mod_cast b.isLt
  rcases hδ j b with hb0 | hb1
  · constructor
    · intro hq
      rw [hb0, zero_mul] at hq
      rw [hq]
      refine ⟨le_rfl, by rw [hb0, mul_zero], hnonneg, ?_⟩
      rw [hb0, sub_zero, mul_one]
      exact sub_nonpos.mpr hle_m
    · rintro ⟨hq0, hqm, _, _⟩
      rw [hb0, mul_zero] at hqm
      rw [hb0, zero_mul]
      exact le_antisymm hqm hq0
  · constructor
    · intro hq
      rw [hb1, one_mul] at hq
      rw [hq]
      refine ⟨hnonneg, ?_, le_rfl, ?_⟩
      · rw [hb1, mul_one]; exact hle_m
      · rw [hb1, sub_self, mul_zero, sub_zero]
    · rintro ⟨_, _, hqu, hql⟩
      rw [hb1, sub_self, mul_zero, sub_zero] at hql
      rw [hb1, one_mul]
      exact le_antisymm hqu hql

private lemma sum_Iic_delta_eq_card {m : ℕ} {δ : Fin m → ℝ} (hδ : ∀ b, δ b = 0 ∨ δ b = 1)
    (b : Fin m) :
    ∑ b' ∈ Finset.Iic b, δ b' =
      by classical exact (((Finset.Iic b).filter fun b' ↦ δ b' = 1).card : ℝ) := by
  classical
  calc
    ∑ b' ∈ Finset.Iic b, δ b' =
        ∑ b' ∈ Finset.Iic b, (if δ b' = 1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rcases hδ b' with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ∑ _b' ∈ (Finset.Iic b).filter (fun b' ↦ δ b' = 1), (1 : ℝ) := by
      rw [Finset.sum_filter]
    _ = (((Finset.Iic b).filter fun b' ↦ δ b' = 1).card : ℝ) := by simp

/-- Every feasible point of `sshapeRepairedFeasible W` has `q_{jb}` equal to the count of
active aisles up to `b` when `δ_{jb} = 1`, and `0` otherwise. -/
theorem sshapeRepairedFeasible_q_eq (W : Warehouse I K J)
    {p : SshapePoint I K J W.numAisles} (hp : p ∈ sshapeRepairedFeasible W)
    (j : J) (b : Fin W.numAisles) :
    p.2.2.2.1 j b = by
      classical
      exact if p.2.2.1 j b = 1 then
        (((Finset.Iic b).filter fun b' ↦ p.2.2.1 j b' = 1).card : ℝ) else 0 := by
  classical
  rw [mem_sshapeRepairedFeasible_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, hcum, _, hδ, _, _, _⟩
  rw [hcum j b, sum_Iic_delta_eq_card (hδ j) b]
  rcases hδ j b with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every feasible point of `sshapeRepairedFeasible W` has `o_{jb} = 1` if and only if
`δ_{jb} = 1` and the number of active aisles in `Finset.Iic b` is odd. -/
theorem sshapeRepairedFeasible_o_eq_one_iff (W : Warehouse I K J)
    {p : SshapePoint I K J W.numAisles} (hp : p ∈ sshapeRepairedFeasible W)
    (j : J) (b : Fin W.numAisles) :
    p.2.2.2.2.1 j b = 1 ↔
      p.2.2.1 j b = 1 ∧
        Odd (α := ℕ) (by
          classical
          exact ((Finset.Iic b).filter fun b' ↦ p.2.2.1 j b' = 1).card) := by
  classical
  have hq := sshapeRepairedFeasible_q_eq W hp j b
  rw [mem_sshapeRepairedFeasible_iff] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, hodd, hδ, _, hu, ho⟩
  obtain ⟨m, hm⟩ := hu j b
  let cnt : ℕ := ((Finset.Iic b).filter fun b' ↦ p.2.2.1 j b' = 1).card
  have hoddEq : p.2.2.2.1 j b = 2 * (m : ℝ) + p.2.2.2.2.1 j b := by
    simpa [hm] using hodd j b
  rcases hδ j b with hδ0 | hδ1
  · have hq0 : p.2.2.2.1 j b = 0 := by simpa [hδ0] using hq
    have ho0 : p.2.2.2.2.1 j b = 0 := by
      rcases ho j b with h0 | h1
      · exact h0
      · exfalso
        have heq : (0 : ℤ) = 2 * m + 1 := by
          rw [hq0, h1] at hoddEq
          have hR : ((0 : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
            push_cast
            linarith
          exact Int.cast_injective hR
        omega
    simp [hδ0, ho0]
  · have hq_cnt : p.2.2.2.1 j b = (cnt : ℝ) := by simpa [hδ1, cnt] using hq
    simp only [hδ1, true_and]
    constructor
    · intro ho1
      have heq : (cnt : ℤ) = 2 * m + 1 := by
        rw [hq_cnt, ho1] at hoddEq
        have hR : ((cnt : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
          push_cast
          linarith
        exact Int.cast_injective hR
      have hmod : cnt % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod
    · intro hcntOdd
      rcases ho j b with ho0 | ho1
      · exfalso
        have heq : (cnt : ℤ) = 2 * m := by
          rw [hq_cnt, ho0] at hoddEq
          have hR : ((cnt : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
            push_cast
            linarith
          exact Int.cast_injective hR
        have hmod : cnt % 2 = 0 := by omega
        rw [Nat.odd_iff] at hcntOdd
        omega
      · exact ho1

/-- Every point of `sshapeFeasible W` belongs to `sshapeRepairedFeasible W`. -/
theorem sshapeFeasible_subset_sshapeRepairedFeasible (W : Warehouse I K J) :
    sshapeFeasible W ⊆ sshapeRepairedFeasible W := by
  classical
  intro p hp
  have hup : ∀ j {b₁ b₂ : Fin W.numAisles},
      p.2.2.1 j b₁ = 1 → b₁ ≤ b₂ → p.2.2.1 j b₂ = 1 :=
    fun j _ _ hb₁ hle ↦ sshape_delta_upward_closed W hp hb₁ hle
  rw [mem_sshapeFeasible_iff] at hp
  rcases hp with ⟨hy, h3, hzd, hMs, hupper, hlower, hmid, hodd, hδ, hq, hu, ho⟩
  rw [mem_sshapeRepairedFeasible_iff]
  refine ⟨hy, h3, hzd, hMs, hupper, hlower, fun j b ↦ ?_, hodd, hδ, hq, hu, ho⟩
  rcases hδ j b with hb0 | hb1
  · rw [hb0, zero_mul]
    by_cases hlt : b.1 + 1 < W.numAisles
    · have hm := hmid j b hlt
      rw [hb0, sub_zero, mul_one, add_zero, sub_eq_self] at hm
      exact hm
    · have hmax : ∀ c : Fin W.numAisles, c ≤ b := fun c ↦ by
        change c.1 ≤ b.1
        omega
      have hall0 : ∀ c : Fin W.numAisles, p.2.2.1 j c = 0 := fun c ↦ by
        rcases hδ j c with hc0 | hc1
        · exact hc0
        · exfalso
          have h1 := hup j hc1 (hmax c)
          rw [hb0] at h1
          exact zero_ne_one h1
      have hsum0 : ∑ b', p.2.2.1 j b' = 0 := Finset.sum_eq_zero fun b' _ ↦ hall0 b'
      have h0le : 0 ≤ p.2.2.2.1 j b := by simpa [hb0] using hlower j b
      have hle0 : p.2.2.2.1 j b ≤ 0 := by simpa [hsum0] using hupper j b
      exact le_antisymm hle0 h0le
  · rw [hb1, one_mul]
    let S : Finset (Fin W.numAisles) := Finset.univ.filter fun c ↦ p.2.2.1 j c = 1
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb1⟩
    let c₀ : Fin W.numAisles := S.min' ⟨b, hbS⟩
    have hc₀S : c₀ ∈ S := Finset.min'_mem S ⟨b, hbS⟩
    have hc₀1 : p.2.2.1 j c₀ = 1 := (Finset.mem_filter.mp hc₀S).2
    have hc₀_le_b : c₀ ≤ b := Finset.min'_le S b hbS
    have hm_pos : 0 < W.numAisles := Fin.pos b
    let last : Fin W.numAisles := ⟨W.numAisles - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    have hb_le_last : b ≤ last := by
      change b.1 ≤ W.numAisles - 1
      omega
    have hq_b : 1 + ((b.1 - c₀.1 : ℕ) : ℝ) ≤ p.2.2.2.1 j b :=
      sshape_q_ge_of_delta_eq_one (hlower j) (hmid j) (hδ j) hc₀1 hc₀_le_b
    have hstep_from_b :
        ∀ d : ℕ, ∀ h : b.1 + d < W.numAisles,
          p.2.2.2.1 j ⟨b.1 + d, h⟩ = p.2.2.2.1 j b + (d : ℝ) := by
      intro d
      induction d with
      | zero =>
        intro h
        simp
      | succ d ih =>
        intro h'
        have h : b.1 + d < W.numAisles := Nat.lt_of_succ_lt h'
        let c : Fin W.numAisles := ⟨b.1 + d, h⟩
        have hbc : b ≤ c := Nat.le_add_right b.1 d
        have hc1 : p.2.2.1 j c = 1 := hup j hb1 hbc
        have hm := hmid j c h'
        rw [hc1, sub_self, mul_zero, zero_add] at hm
        have ihd := ih h
        have hnext : (⟨b.1 + (d + 1), h'⟩ : Fin W.numAisles) = ⟨c.1 + 1, h'⟩ := rfl
        rw [hnext]
        push_cast
        linarith
    have hlt_last : b.1 + (last.1 - b.1) < W.numAisles := by
      rw [Nat.add_sub_of_le hb_le_last]
      exact last.isLt
    have heq_last : (⟨b.1 + (last.1 - b.1), hlt_last⟩ : Fin W.numAisles) = last :=
      Fin.ext (Nat.add_sub_of_le hb_le_last)
    have hq_last : p.2.2.2.1 j last = p.2.2.2.1 j b + ((last.1 - b.1 : ℕ) : ℝ) := by
      simpa [heq_last] using hstep_from_b (last.1 - b.1) hlt_last
    have hS_eq_Ici : S = Finset.Ici c₀ := by
      ext c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      exact ⟨fun hc ↦ Finset.min'_le S c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩),
        fun hle ↦ hup j hc₀1 hle⟩
    have hsum_all : ∑ b' : Fin W.numAisles, p.2.2.1 j b' = ((W.numAisles - c₀.1 : ℕ) : ℝ) := by
      calc
        ∑ b' : Fin W.numAisles, p.2.2.1 j b' =
            ∑ b' : Fin W.numAisles, (if b' ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          split_ifs with hb'
          · exact (Finset.mem_filter.mp hb').2
          · have hne1 : p.2.2.1 j b' ≠ 1 :=
              fun h1 ↦ hb' (Finset.mem_filter.mpr ⟨Finset.mem_univ b', h1⟩)
            exact (hδ j b').resolve_right hne1
        _ = (S.card : ℝ) := by rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
        _ = ((Finset.Ici c₀).card : ℝ) := by rw [hS_eq_Ici]
        _ = ((W.numAisles - c₀.1 : ℕ) : ℝ) := by rw [Fin.card_Ici]
    have hsum_Iic : ∑ b' ∈ Finset.Iic b, p.2.2.1 j b' = ((b.1 + 1 - c₀.1 : ℕ) : ℝ) := by
      have hfilter_eq : (Finset.Iic b).filter (fun b' ↦ p.2.2.1 j b' = 1) = Finset.Icc c₀ b := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
        constructor
        · rintro ⟨hcb, hc1⟩
          exact ⟨Finset.min'_le S c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc1⟩), hcb⟩
        · rintro ⟨hc0c, hcb⟩
          exact ⟨hcb, hup j hc₀1 hc0c⟩
      rw [sum_Iic_delta_eq_card (hδ j) b, hfilter_eq, Fin.card_Icc]
    have hupper_last : p.2.2.2.1 j last ≤ ((W.numAisles - c₀.1 : ℕ) : ℝ) :=
      hsum_all ▸ hupper j last
    have hnat_eq : (1 + (b.1 - c₀.1)) + (last.1 - b.1) = W.numAisles - c₀.1 := by
      change (1 + (b.1 - c₀.1)) + ((W.numAisles - 1) - b.1) = W.numAisles - c₀.1
      have hc₀_le_b_nat : c₀.1 ≤ b.1 := hc₀_le_b
      have hb_le_last_nat : b.1 ≤ W.numAisles - 1 := hb_le_last
      omega
    have hnat_eq2 : 1 + (b.1 - c₀.1) = b.1 + 1 - c₀.1 := by
      have hc₀_le_b_nat : c₀.1 ≤ b.1 := hc₀_le_b
      omega
    have hcast1 : (1 + ((b.1 - c₀.1 : ℕ) : ℝ)) + ((last.1 - b.1 : ℕ) : ℝ) =
        ((W.numAisles - c₀.1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_eq
    have hcast2 : 1 + ((b.1 - c₀.1 : ℕ) : ℝ) = ((b.1 + 1 - c₀.1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_eq2
    rw [hsum_Iic, ← hcast2]
    linarith

/-- A point belongs to `sshapeFeasible W` if and only if it belongs to `sshapeRepairedFeasible W`
and its aisle-traversal indicator `δ j` is upward-closed in the aisle index. -/
theorem mem_sshapeFeasible_iff_mem_sshapeRepairedFeasible (W : Warehouse I K J)
    (p : SshapePoint I K J W.numAisles) :
    p ∈ sshapeFeasible W ↔
      p ∈ sshapeRepairedFeasible W ∧
      ∀ j {b₁ b₂ : Fin W.numAisles}, b₁ ≤ b₂ → p.2.2.1 j b₁ = 1 → p.2.2.1 j b₂ = 1 := by
  constructor
  · intro hp
    exact ⟨sshapeFeasible_subset_sshapeRepairedFeasible W hp,
      fun j _ _ hle hb₁ ↦ sshape_delta_upward_closed W hp hb₁ hle⟩
  · rintro ⟨hp, hup⟩
    rw [mem_sshapeRepairedFeasible_iff] at hp
    rcases hp with ⟨hy, h3, hzd, hMs, hupper, hlower, hcum, hodd, hδ, hq, hu, ho⟩
    rw [mem_sshapeFeasible_iff]
    refine ⟨hy, h3, hzd, hMs, hupper, hlower, fun j b hb ↦ ?_, hodd, hδ, hq, hu, ho⟩
    let b' : Fin W.numAisles := ⟨b.1 + 1, hb⟩
    have hbb' : b ≤ b' := Nat.le_succ b.1
    rcases hδ j b with hb0 | hb1
    · have hqb0 : p.2.2.2.1 j b = 0 := by rw [hcum j b, hb0, zero_mul]
      rw [hqb0, hb0, sub_zero, sub_zero, mul_one, add_zero]
    · have hb'1 : p.2.2.1 j b' = 1 := hup j hbb' hb1
      have hIic_split : Finset.Iic b' = insert b' (Finset.Iic b) := by
        ext c
        simp only [Finset.mem_Iic, Finset.mem_insert]
        constructor
        · intro hc
          change c.1 ≤ b.1 + 1 at hc
          rcases Nat.lt_or_eq_of_le hc with hlt | heq
          · right; exact Nat.lt_succ_iff.mp hlt
          · left; exact Fin.ext heq
        · rintro (rfl | hc)
          · exact le_rfl
          · exact hc.trans hbb'
      have hb'_notMem : b' ∉ Finset.Iic b := by
        simp only [Finset.mem_Iic, not_le]
        exact Nat.lt_succ_self b.1
      have hqb : p.2.2.2.1 j b = ∑ c ∈ Finset.Iic b, p.2.2.1 j c := by
        rw [hcum j b, hb1, one_mul]
      have hqb' : p.2.2.2.1 j b' = ∑ c ∈ Finset.Iic b', p.2.2.1 j c := by
        rw [hcum j b', hb'1, one_mul]
      rw [hqb', hIic_split, Finset.sum_insert hb'_notMem, hb'1, ← hqb]
      rw [hb1, sub_self, mul_zero, zero_add]
      ring

/-- Under sufficient big-`M` bounds, the `y`-projection of `sshapeRepairedFeasible W` equals
`M_{IJ}`. -/
theorem projY_sshapeRepairedFeasible (W : Warehouse I K J) (hM : HasSufficientBigM W) :
    Prod.fst '' sshapeRepairedFeasible W = partitionSet I J W.capacity := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_sshapeRepairedFeasible_iff] at hp
    rw [mem_partitionSet_iff]
    exact hp.1
  · intro hy
    have hmem : y ∈ Prod.fst '' sshapeFeasible W := by
      rw [projY_sshapeFeasible W hM]
      exact hy
    obtain ⟨p, hp, rfl⟩ := hmem
    exact ⟨p, sshapeFeasible_subset_sshapeRepairedFeasible W hp, rfl⟩

/-- For any `(y, z, δ)` satisfying the batch-assignment, item-incidence, and aisle-incidence
constraints, there exist unique `(q, o, u)` making `(y, z, δ, q, o, u)` feasible in
`sshapeRepairedFeasible W`. -/
theorem existsUnique_qou_of_delta_sshapeRepaired (W : Warehouse I K J)
    {y : I → J → ℝ} {z : J → K → ℝ} {δ : J → Fin W.numAisles → ℝ}
    (hy : IsBatchAssign W.capacity y)
    (hz3 : ∀ j k, ∑ i ∈ ordersWithItem W k, y i j ≤ W.bigMK k * z j k)
    (hzd : ∀ j k, z j k = 0 ∨ z j k = 1)
    (hMs : ∀ j b, ∑ i ∈ ordersInAisle W b, y i j ≤ W.bigMB b * δ j b)
    (hδ : ∀ j b, δ j b = 0 ∨ δ j b = 1) :
    ∃! t : (J → Fin W.numAisles → ℝ) × (J → Fin W.numAisles → ℝ) ×
      (J → Fin W.numAisles → ℝ),
      (y, z, δ, t.1, t.2.1, t.2.2) ∈ sshapeRepairedFeasible W := by
  classical
  let cnt : J → Fin W.numAisles → ℕ :=
    fun j b ↦ ((Finset.Iic b).filter fun b' ↦ δ j b' = 1).card
  let q0 : J → Fin W.numAisles → ℝ :=
    fun j b ↦ if δ j b = 1 then (cnt j b : ℝ) else 0
  let o0 : J → Fin W.numAisles → ℝ :=
    fun j b ↦ if δ j b = 1 ∧ Odd (cnt j b) then 1 else 0
  let u0 : J → Fin W.numAisles → ℝ :=
    fun j b ↦ if δ j b = 1 then ((cnt j b / 2 : ℕ) : ℝ) else 0
  have hodd0 : ∀ j b, q0 j b = 2 * u0 j b + o0 j b := fun j b ↦ by
    dsimp [q0, o0, u0]
    rcases hδ j b with h0 | h1
    · simp [h0]
    · simp only [h1, ↓reduceIte, true_and]
      by_cases hodd : Odd (cnt j b)
      · have hmod : cnt j b % 2 = 1 := Nat.odd_iff.mp hodd
        simp only [hodd, ↓reduceIte]
        have hdiv1 : cnt j b = 2 * (cnt j b / 2) + 1 := by omega
        exact_mod_cast hdiv1
      · have hmod : cnt j b % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (cnt j b) with h0' | h1'
          · exact h0'
          · exact False.elim (hodd (Nat.odd_iff.mpr h1'))
        simp only [hodd, ↓reduceIte, add_zero]
        have hdiv0 : cnt j b = 2 * (cnt j b / 2) := by omega
        exact_mod_cast hdiv0
  refine ⟨(q0, o0, u0), ?_, ?_⟩
  · dsimp only
    rw [mem_sshapeRepairedFeasible_iff]
    refine ⟨hy, hz3, hzd, hMs, ?_, ?_, ?_, hodd0, hδ, ?_, ?_, ?_⟩
    · intro j b
      have hsum_all : ∑ b' : Fin W.numAisles, δ j b' =
          ((Finset.univ.filter fun b' ↦ δ j b' = 1).card : ℝ) := by
        calc
          ∑ b' : Fin W.numAisles, δ j b' =
              ∑ b' : Fin W.numAisles, (if δ j b' = 1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            rcases hδ j b' with h0 | h1
            · simp [h0]
            · simp [h1]
          _ = ((Finset.univ.filter fun b' ↦ δ j b' = 1).card : ℝ) := by
            rw [← Finset.sum_filter]
            simp
      rw [hsum_all]
      dsimp [q0, cnt]
      split_ifs with h1
      · exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_univ (Finset.Iic b)))
      · exact Nat.cast_nonneg _
    · intro j b
      dsimp [q0, cnt]
      rcases hδ j b with h0 | h1
      · simp [h0]
      · simp only [h1, ↓reduceIte]
        have hbMem : b ∈ (Finset.Iic b).filter fun b' ↦ δ j b' = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, h1⟩
        exact_mod_cast Finset.card_pos.mpr ⟨b, hbMem⟩
    · intro j b
      rw [sum_Iic_delta_eq_card (hδ j) b]
      dsimp [q0, cnt]
      rcases hδ j b with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro j b
      dsimp [q0]
      split_ifs
      · exact ⟨(cnt j b : ℤ), rfl⟩
      · exact ⟨0, by simp⟩
    · intro j b
      dsimp [u0]
      split_ifs
      · exact ⟨((cnt j b / 2 : ℕ) : ℤ), rfl⟩
      · exact ⟨0, by simp⟩
    · intro j b
      dsimp [o0]
      split_ifs <;> simp
  · rintro ⟨q, o, u⟩ hp
    have hq_eq := fun j b ↦ sshapeRepairedFeasible_q_eq W hp j b
    have ho_iff := fun j b ↦ sshapeRepairedFeasible_o_eq_one_iff W hp j b
    rw [mem_sshapeRepairedFeasible_iff] at hp
    rcases hp with ⟨_, _, _, _, _, _, _, hodd, _, _, _, ho⟩
    have hq_eq' : q = q0 := by
      ext j b
      exact hq_eq j b
    have ho_eq' : o = o0 := by
      ext j b
      dsimp [o0]
      by_cases hcond : δ j b = 1 ∧ Odd (cnt j b)
      · simp only [hcond]
        exact (ho_iff j b).mpr hcond
      · simp only [hcond, ↓reduceIte]
        have hne1 : o j b ≠ 1 := fun h1 ↦ hcond ((ho_iff j b).mp h1)
        exact (ho j b).resolve_right hne1
    have hu_eq' : u = u0 := by
      ext j b
      have hqjb : q j b = q0 j b := congrFun (congrFun hq_eq' j) b
      have hojb : o j b = o0 j b := congrFun (congrFun ho_eq' j) b
      have hodd1 := hodd j b
      have hodd0_jb := hodd0 j b
      linarith
    ext j b
    · exact congrFun (congrFun hq_eq' j) b
    · exact congrFun (congrFun ho_eq' j) b
    · exact congrFun (congrFun hu_eq' j) b

/-- The repaired S-shape feasible set `sshapeRepairedFeasible W` is finite. -/
theorem finite_sshapeRepairedFeasible (W : Warehouse I K J) :
    (sshapeRepairedFeasible W).Finite := by
  refine (finite_sshapeBounds W).subset fun p hp ↦ ?_
  rw [mem_sshapeRepairedFeasible_iff] at hp
  rcases hp with ⟨hy, _, hz, _, hupper, hlower, _, hodd, hδ, hq, _, ho⟩
  exact ⟨hy.1, hz, hδ, hupper, hlower, hodd, hq, ho⟩

/-- Under balanced cardinalities and sufficient big-`M` bounds, `sshapeObj W` attains its
minimum over `sshapeRepairedFeasible W`. -/
theorem exists_isMinOn_sshapeRepairedObj (W : Warehouse I K J)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    ∃ p ∈ sshapeRepairedFeasible W, IsMinOn (sshapeObj W) (sshapeRepairedFeasible W) p := by
  rw [isBalanced_iff] at hbal
  obtain ⟨y0, hy0⟩ := exists_isBatchAssign_of_card_eq hbal
  have hmem : y0 ∈ Prod.fst '' sshapeRepairedFeasible W := by
    rw [projY_sshapeRepairedFeasible W hM, mem_partitionSet_iff]
    exact hy0
  obtain ⟨p0, hp0, _⟩ := hmem
  exact Set.exists_min_image (sshapeRepairedFeasible W) (sshapeObj W)
    (finite_sshapeRepairedFeasible W) ⟨p0, hp0⟩

/-- Under balanced cardinalities and sufficient big-`M` bounds, `sshapeFixObj W` attains its
minimum over `sshapeRepairedFeasible W`. -/
theorem exists_isMinOn_sshapeRepairedFixObj (W : Warehouse I K J)
    (hbal : IsBalanced I J W.capacity) (hM : HasSufficientBigM W) :
    ∃ p ∈ sshapeRepairedFeasible W, IsMinOn (sshapeFixObj W) (sshapeRepairedFeasible W) p := by
  rw [isBalanced_iff] at hbal
  obtain ⟨y0, hy0⟩ := exists_isBatchAssign_of_card_eq hbal
  have hmem : y0 ∈ Prod.fst '' sshapeRepairedFeasible W := by
    rw [projY_sshapeRepairedFeasible W hM, mem_partitionSet_iff]
    exact hy0
  obtain ⟨p0, hp0, _⟩ := hmem
  exact Set.exists_min_image (sshapeRepairedFeasible W) (sshapeFixObj W)
    (finite_sshapeRepairedFeasible W) ⟨p0, hp0⟩

/-- Under sufficient big-`M` bounds, if a feasible batch assignment `y` has some batch `j`
visiting aisle `b₁` and skipping a later aisle `b₂` (`b₁ ≤ b₂`), then `sshapeRepairedFeasible W`
strictly extends `sshapeFeasible W`. -/
theorem exists_sshapeRepaired_not_sshapeFeasible (W : Warehouse I K J)
    (hM : HasSufficientBigM W) {y : I → J → ℝ} (hy : IsBatchAssign W.capacity y)
    {j : J} {b₁ b₂ : Fin W.numAisles} (hle : b₁ ≤ b₂)
    (hvis : ∃ i ∈ ordersInAisle W b₁, y i j = 1)
    (hskip : ∀ i ∈ ordersInAisle W b₂, y i j = 0) :
    ∃ p ∈ sshapeRepairedFeasible W, p ∉ sshapeFeasible W := by
  classical
  let z : J → K → ℝ := returnCanonicalZ W y
  let δ : J → Fin W.numAisles → ℝ :=
    fun j' b' ↦ if ∃ i ∈ ordersInAisle W b', y i j' = 1 then 1 else 0
  have hzd : ∀ j' k, z j' k = 0 ∨ z j' k = 1 := fun j' k ↦ by
    dsimp [z]
    rw [returnCanonicalZ_def]
    split_ifs <;> simp
  have hMs : ∀ j' b', ∑ i ∈ ordersInAisle W b', y i j' ≤ W.bigMB b' * δ j' b' := fun j' b' ↦ by
    dsimp [δ]
    rw [hasSufficientBigM_def] at hM
    rw [isBatchAssign_iff] at hy
    split_ifs with hex
    · rw [mul_one]
      exact (sum_subset_batchAssign_le hy (ordersInAisle W b') j').trans (hM.2 b')
    · rw [mul_zero]
      have hzero : ∀ i ∈ ordersInAisle W b', y i j' = 0 := fun i hi ↦ by
        have hne : y i j' ≠ 1 := fun h1 ↦ hex ⟨i, hi, h1⟩
        exact (hy.1 i j').resolve_right hne
      simp [Finset.sum_eq_zero hzero]
  have hδ : ∀ j' b', δ j' b' = 0 ∨ δ j' b' = 1 := fun j' b' ↦ by
    dsimp [δ]
    split_ifs <;> simp
  obtain ⟨⟨q, o, u⟩, hp, _⟩ :=
    existsUnique_qou_of_delta_sshapeRepaired W hy (fun j' k ↦ returnCanonicalZ_eq3 W hM hy j' k)
      hzd hMs hδ
  refine ⟨(y, z, δ, q, o, u), hp, fun hS ↦ ?_⟩
  have hδ1 : δ j b₁ = 1 := by
    dsimp [δ]
    split_ifs
    rfl
  have hδ2 : δ j b₂ = 0 := by
    simp only [δ]
    split_ifs with hex
    · obtain ⟨i, hi, hi1⟩ := hex
      exfalso
      linarith [hskip i hi, hi1]
    · rfl
  have hup := sshape_delta_upward_closed W hS hδ1 hle
  dsimp only at hup
  rw [hδ2] at hup
  exact zero_ne_one hup

end SshapeRepairedFormulation

/-! ### Concrete non-vacuity on `sampleWarehouse` -/

section SampleWarehouseFormulations

/-- `returnObj sampleWarehouse` attains a minimum on `returnFeasible sampleWarehouse`. -/
theorem sampleWarehouse_exists_isMinOn_returnObj :
    ∃ p ∈ returnFeasible sampleWarehouse,
      IsMinOn (returnObj sampleWarehouse) (returnFeasible sampleWarehouse) p :=
  exists_isMinOn_returnObj sampleWarehouse
    sampleWarehouse_balanced sampleWarehouse_hasValidWeight sampleWarehouse_hasSufficientBigM

/-- `sshapeObj sampleWarehouse` attains a minimum on `sshapeFeasible sampleWarehouse`. -/
theorem sampleWarehouse_exists_isMinOn_sshapeObj :
    ∃ p ∈ sshapeFeasible sampleWarehouse,
      IsMinOn (sshapeObj sampleWarehouse) (sshapeFeasible sampleWarehouse) p :=
  exists_isMinOn_sshapeObj sampleWarehouse
    sampleWarehouse_balanced sampleWarehouse_hasSufficientBigM

/-- `sshapeObj sampleWarehouse` attains a minimum on `sshapeRepairedFeasible sampleWarehouse`. -/
theorem sampleWarehouse_exists_isMinOn_sshapeRepairedObj :
    ∃ p ∈ sshapeRepairedFeasible sampleWarehouse,
      IsMinOn (sshapeObj sampleWarehouse) (sshapeRepairedFeasible sampleWarehouse) p :=
  exists_isMinOn_sshapeRepairedObj sampleWarehouse
    sampleWarehouse_balanced sampleWarehouse_hasSufficientBigM

end SampleWarehouseFormulations

end Papers.arxiv_2206_11464
