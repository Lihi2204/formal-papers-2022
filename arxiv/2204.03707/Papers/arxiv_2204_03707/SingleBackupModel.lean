module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Elena Fernández, Yolanda
   Hinojosa, "Hub Location with Protection under Link Failures", arXiv:2204.03707 (v1),
   https://arxiv.org/abs/2204.03707v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03707.Problem
public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Arc Backup Model (`HLPLF-1BP`)

Formalizes Section 3 (up to the linearized MILP `(HLPLF-1BP)` / `M1`, `HLPF_Arxiv.tex:350`) of
`HLPF_Arxiv.tex` (`arXiv:2204.03707v1`): the integer nonlinear
programming formulation `(HLPLF-1BP)` with Marín valid inequalities, combinatorial-to-INLP
equivalence, objective rearrangement, and the linearized MILP `(M1)` with finite-domain optimal
attainment. Arc-orientation reduction (Proposition 3.1) and clustered failure probabilities
(Remark 3.1) are formalized in `Papers.arxiv_2204_03707.ClusteredBackup`.

## Main declarations

- `Papers.arxiv_2204_03707.IsHlp1bpBaseFeasible`,
  `Papers.arxiv_2204_03707.IsHlp1bpInlpFeasible`,
  `Papers.arxiv_2204_03707.isHlp1bpInlpFeasible_iff_base`: INLP constraints `(1.1)`–`(1.11)` and
  derivability of the Marín valid inequalities `(1.7)`–`(1.8)`.
- `Papers.arxiv_2204_03707.hlp1bpInlpObjRaw`, `Papers.arxiv_2204_03707.hlp1bpInlpObj`,
  `Papers.arxiv_2204_03707.hlp1bpInlpObjRaw_eq_hlp1bpInlpObj`: Raw and rearranged bilinear
  expected-cost objectives and their algebraic identity.
- `Papers.arxiv_2204_03707.IsComb1bpFeasible`,
  `Papers.arxiv_2204_03707.IsComb1bpFeasible.to_inlp`,
  `Papers.arxiv_2204_03707.IsHlp1bpInlpFeasible.to_comb`: Exact equivalence between combinatorial
  single-arc backup solutions and binary INLP solutions.
- `Papers.arxiv_2204_03707.IsM1MilpFeasible`, `Papers.arxiv_2204_03707.m1MilpObj`,
  `Papers.arxiv_2204_03707.canonicalBackupProb`,
  `Papers.arxiv_2204_03707.exists_optimal_m1_of_feasible`: Linearized MILP `(M1)` (`(1.12)`–
  `(1.14)`), tight probability characterization, and optimal attainment.

## Source correspondence

- `HLPF_Arxiv.tex` Section 3 (lines 203–354): `(HLPLF-1BP)` INLP constraints `(1.1)`–`(1.11)`
  (lines 313–327) and Section 3.1 linearization `(1.12)`–`(1.14)` (lines 337–353).

## Formalization Notes

None for the formulations up to `(HLPLF-1BP)` / `(M1)` (`HLPF_Arxiv.tex:350`) (note that
display line 314 omits the outer `\sum_{r \in R}` symbol that is written explicitly in lines
199, 343, and 351).
-/

public section

open Finset

namespace Papers.arxiv_2204_03707

universe u v

/-! ### INLP constraints `(1.1)`–`(1.11)` and Marín valid inequalities -/

section InlpConstraints

variable {V : Type u} {R : Type v}

/-- Base INLP feasibility for `(HLPLF-1BP)` without the redundant Marín inequalities:
constraints `(1.1)`–`(1.6)` and binary domains `(1.9)`–`(1.11)`. -/
def IsHlp1bpBaseFeasible [Fintype V] (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ)
    (z : V → ℝ) : Prop :=
  (∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
  (∀ r : R, ∑ k : V, ∑ l : V, xBar r k l = 1) ∧
  (∀ r : R, ∀ k l : V, k ≠ l → x r k l + x r l k + xBar r k l + xBar r l k ≤ y s(k, l)) ∧
  (∀ r : R, ∀ k : V, x r k k + xBar r k k ≤ y s(k, k)) ∧
  (∀ k l : V, y s(k, l) ≤ z k) ∧
  (∀ k l : V, k ≠ l → y s(k, l) ≤ z l) ∧
  (∀ r : R, ∀ k l : V, Optimization.IsBinary (x r k l)) ∧
  (∀ r : R, ∀ k l : V, Optimization.IsBinary (xBar r k l)) ∧
  (∀ k : V, Optimization.IsBinary (z k)) ∧
  (∀ e : Sym2 V, Optimization.IsBinary (y e))

lemma isHlp1bpBaseFeasible_def [Fintype V] (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ)
    (z : V → ℝ) :
    IsHlp1bpBaseFeasible x xBar y z =
      ((∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
       (∀ r : R, ∑ k : V, ∑ l : V, xBar r k l = 1) ∧
       (∀ r : R, ∀ k l : V, k ≠ l → x r k l + x r l k + xBar r k l + xBar r l k ≤ y s(k, l)) ∧
       (∀ r : R, ∀ k : V, x r k k + xBar r k k ≤ y s(k, k)) ∧
       (∀ k l : V, y s(k, l) ≤ z k) ∧ (∀ k l : V, k ≠ l → y s(k, l) ≤ z l) ∧
       (∀ r : R, ∀ k l : V, Optimization.IsBinary (x r k l)) ∧
       (∀ r : R, ∀ k l : V, Optimization.IsBinary (xBar r k l)) ∧
       (∀ k : V, Optimization.IsBinary (z k)) ∧ (∀ e : Sym2 V, Optimization.IsBinary (y e))) := by
  rw [IsHlp1bpBaseFeasible]

@[simp, grind =]
lemma isHlp1bpBaseFeasible_iff [Fintype V] (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ)
    (z : V → ℝ) :
    IsHlp1bpBaseFeasible x xBar y z ↔
      (∀ r : R, ∑ k : V, ∑ l : V, x r k l = 1) ∧
      (∀ r : R, ∑ k : V, ∑ l : V, xBar r k l = 1) ∧
      (∀ r : R, ∀ k l : V, k ≠ l → x r k l + x r l k + xBar r k l + xBar r l k ≤ y s(k, l)) ∧
      (∀ r : R, ∀ k : V, x r k k + xBar r k k ≤ y s(k, k)) ∧
      (∀ k l : V, y s(k, l) ≤ z k) ∧ (∀ k l : V, k ≠ l → y s(k, l) ≤ z l) ∧
      (∀ r : R, ∀ k l : V, Optimization.IsBinary (x r k l)) ∧
      (∀ r : R, ∀ k l : V, Optimization.IsBinary (xBar r k l)) ∧
      (∀ k : V, Optimization.IsBinary (z k)) ∧ (∀ e : Sym2 V, Optimization.IsBinary (y e)) := by
  rw [isHlp1bpBaseFeasible_def]

section BaseProjections

variable [Fintype V] {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}

lemma IsHlp1bpBaseFeasible.sum_x (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) :
    ∑ k : V, ∑ l : V, x r k l = 1 := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).1 r

lemma IsHlp1bpBaseFeasible.sum_xBar (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) :
    ∑ k : V, ∑ l : V, xBar r k l = 1 := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.1 r

lemma IsHlp1bpBaseFeasible.edge_nonloop (h : IsHlp1bpBaseFeasible x xBar y z) (r : R)
    {k l : V} (hkl : k ≠ l) : x r k l + x r l k + xBar r k l + xBar r l k ≤ y s(k, l) :=
  ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.1 r k l hkl

lemma IsHlp1bpBaseFeasible.edge_loop (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) (k : V) :
    x r k k + xBar r k k ≤ y s(k, k) := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.1 r k

lemma IsHlp1bpBaseFeasible.hub_left (h : IsHlp1bpBaseFeasible x xBar y z) (k l : V) :
    y s(k, l) ≤ z k := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.2.1 k l

lemma IsHlp1bpBaseFeasible.hub_right (h : IsHlp1bpBaseFeasible x xBar y z) {k l : V}
    (hkl : k ≠ l) : y s(k, l) ≤ z l := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.2.2.1 k l hkl

lemma IsHlp1bpBaseFeasible.hub_mem (h : IsHlp1bpBaseFeasible x xBar y z) {e : Sym2 V} {m : V}
    (hm : m ∈ e) : y e ≤ z m := by
  induction e using Sym2.ind with
  | _ k l =>
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact h.hub_left m l
    · by_cases hkm : k = m
      · subst hkm; exact h.hub_left k k
      · exact h.hub_right hkm

lemma IsHlp1bpBaseFeasible.x_binary (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) (k l : V) :
    Optimization.IsBinary (x r k l) := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.2.2.2.1 r k l

lemma IsHlp1bpBaseFeasible.xBar_binary (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) (k l : V) :
    Optimization.IsBinary (xBar r k l) :=
  ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.2.2.2.2.1 r k l

lemma IsHlp1bpBaseFeasible.z_binary (h : IsHlp1bpBaseFeasible x xBar y z) (k : V) :
    Optimization.IsBinary (z k) := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.2.2.2.2.2.1 k

lemma IsHlp1bpBaseFeasible.y_binary (h : IsHlp1bpBaseFeasible x xBar y z) (e : Sym2 V) :
    Optimization.IsBinary (y e) := ((isHlp1bpBaseFeasible_iff _ _ _ _).mp h).2.2.2.2.2.2.2.2.2 e

end BaseProjections

private lemma marin_bound_aux [Fintype V] [DecidableEq V] {u : V → V → ℝ} {zk : ℝ} {k : V}
    (hu0 : ∀ a b : V, 0 ≤ u a b) (hsum : ∑ a : V, ∑ b : V, u a b ≤ 1)
    (hz : Optimization.IsBinary zk)
    (hzero : zk = 0 → u k k = 0 ∧ ∀ l : V, l ≠ k → u k l = 0 ∧ u l k = 0) :
    u k k + ∑ l ∈ univ.erase k, (u k l + u l k) ≤ zk := by
  rcases hz with rfl | rfl
  · obtain ⟨hkk, hkl⟩ := hzero rfl
    have hsum0 : ∑ l ∈ univ.erase k, (u k l + u l k) = 0 := sum_eq_zero fun l hl ↦ by
      obtain ⟨h1, h2⟩ := hkl l (mem_erase.mp hl).1; rw [h1, h2, add_zero]
    rw [hkk, hsum0, add_zero]
  · have hsplit1 : ∑ a : V, ∑ b : V, u a b =
        (∑ b : V, u k b) + ∑ a ∈ univ.erase k, ∑ b : V, u a b := by
      rw [← add_sum_erase univ (fun a ↦ ∑ b : V, u a b) (mem_univ k)]
    have hsplit2 : ∑ b : V, u k b = u k k + ∑ l ∈ univ.erase k, u k l := by
      rw [← add_sum_erase univ (fun b ↦ u k b) (mem_univ k)]
    have hsplit3 : ∑ l ∈ univ.erase k, u l k ≤ ∑ a ∈ univ.erase k, ∑ b : V, u a b :=
      sum_le_sum fun a _ ↦ single_le_sum (fun b _ ↦ hu0 a b) (mem_univ k)
    have hsum_split : u k k + ∑ l ∈ univ.erase k, (u k l + u l k) =
        u k k + ∑ l ∈ univ.erase k, u k l + ∑ l ∈ univ.erase k, u l k := by
      rw [sum_add_distrib, add_assoc]
    linarith

private lemma marin_zero_of_z [Fintype V] {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) {k : V} (hzk : z k = 0) :
    (x r k k = 0 ∧ ∀ l : V, l ≠ k → x r k l = 0 ∧ x r l k = 0) ∧
    (xBar r k k = 0 ∧ ∀ l : V, l ≠ k → xBar r k l = 0 ∧ xBar r l k = 0) := by
  have hx0 : ∀ a b, 0 ≤ x r a b := fun a b ↦ (h.x_binary r a b).nonneg
  have hxb0 : ∀ a b, 0 ≤ xBar r a b := fun a b ↦ (h.xBar_binary r a b).nonneg
  have hyk : y s(k, k) ≤ 0 := (h.hub_left k k).trans_eq hzk
  have hkk := h.edge_loop r k
  refine ⟨⟨by linarith [hx0 k k, hxb0 k k], fun l hlk ↦ ?_⟩,
    ⟨by linarith [hx0 k k, hxb0 k k], fun l hlk ↦ ?_⟩⟩ <;>
  · have hkl := h.edge_nonloop r hlk.symm
    have hykl : y s(k, l) ≤ 0 := (h.hub_left k l).trans_eq hzk
    exact ⟨by linarith [hx0 k l, hx0 l k, hxb0 k l, hxb0 l k],
      by linarith [hx0 k l, hx0 l k, hxb0 k l, hxb0 l k]⟩

/-- Marín valid inequality `(1.7)` follows from base INLP feasibility `(1.1)`–`(1.6)` and
binary integrality `(1.9)`–`(1.11)`. -/
theorem IsHlp1bpBaseFeasible.marin_orig [Fintype V] [DecidableEq V]
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) (k : V) :
    x r k k + ∑ l ∈ univ.erase k, (x r k l + x r l k) ≤ z k :=
  marin_bound_aux (fun a b ↦ (h.x_binary r a b).nonneg) (h.sum_x r).le (h.z_binary k)
    fun hzk ↦ (marin_zero_of_z h r hzk).1

/-- Marín valid inequality `(1.8)` for backup routing variables follows from base INLP
feasibility `(1.1)`–`(1.6)` and binary integrality `(1.9)`–`(1.11)`. -/
theorem IsHlp1bpBaseFeasible.marin_backup [Fintype V] [DecidableEq V]
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpBaseFeasible x xBar y z) (r : R) (k : V) :
    xBar r k k + ∑ l ∈ univ.erase k, (xBar r k l + xBar r l k) ≤ z k :=
  marin_bound_aux (fun a b ↦ (h.xBar_binary r a b).nonneg) (h.sum_xBar r).le (h.z_binary k)
    fun hzk ↦ (marin_zero_of_z h r hzk).2

/-- Full INLP feasibility for `(HLPLF-1BP)`: base constraints `(1.1)`–`(1.6)`, `(1.9)`–`(1.11)`
together with the Marín valid inequalities `(1.7)` and `(1.8)`. -/
def IsHlp1bpInlpFeasible [Fintype V] [DecidableEq V] (x xBar : R → V → V → ℝ)
    (y : Sym2 V → ℝ) (z : V → ℝ) : Prop :=
  IsHlp1bpBaseFeasible x xBar y z ∧
  (∀ r : R, ∀ k : V, x r k k + ∑ l ∈ univ.erase k, (x r k l + x r l k) ≤ z k) ∧
  (∀ r : R, ∀ k : V, xBar r k k + ∑ l ∈ univ.erase k, (xBar r k l + xBar r l k) ≤ z k)

lemma isHlp1bpInlpFeasible_def [Fintype V] [DecidableEq V] (x xBar : R → V → V → ℝ)
    (y : Sym2 V → ℝ) (z : V → ℝ) :
    IsHlp1bpInlpFeasible x xBar y z =
      (IsHlp1bpBaseFeasible x xBar y z ∧
       (∀ r : R, ∀ k : V, x r k k + ∑ l ∈ univ.erase k, (x r k l + x r l k) ≤ z k) ∧
       (∀ r : R, ∀ k : V, xBar r k k + ∑ l ∈ univ.erase k, (xBar r k l + xBar r l k) ≤ z k)) := by
  rw [IsHlp1bpInlpFeasible]

@[simp, grind =]
lemma isHlp1bpInlpFeasible_iff [Fintype V] [DecidableEq V] (x xBar : R → V → V → ℝ)
    (y : Sym2 V → ℝ) (z : V → ℝ) :
    IsHlp1bpInlpFeasible x xBar y z ↔
      IsHlp1bpBaseFeasible x xBar y z ∧
      (∀ r : R, ∀ k : V, x r k k + ∑ l ∈ univ.erase k, (x r k l + x r l k) ≤ z k) ∧
      (∀ r : R, ∀ k : V, xBar r k k + ∑ l ∈ univ.erase k, (xBar r k l + xBar r l k) ≤ z k) := by
  rw [isHlp1bpInlpFeasible_def]

/-- Under integrality `(1.9)`–`(1.11)`, full INLP feasibility with Marín valid inequalities
`(1.7)`–`(1.8)` is equivalent to base INLP feasibility. -/
theorem isHlp1bpInlpFeasible_iff_base [Fintype V] [DecidableEq V]
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    IsHlp1bpInlpFeasible x xBar y z ↔ IsHlp1bpBaseFeasible x xBar y z := by
  rw [isHlp1bpInlpFeasible_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.marin_orig, h.marin_backup⟩⟩

section InlpProjections

variable [Fintype V] [DecidableEq V] {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}

lemma IsHlp1bpInlpFeasible.toBase (h : IsHlp1bpInlpFeasible x xBar y z) :
    IsHlp1bpBaseFeasible x xBar y z := ((isHlp1bpInlpFeasible_iff _ _ _ _).mp h).1
lemma IsHlp1bpInlpFeasible.sum_x (h : IsHlp1bpInlpFeasible x xBar y z) (r : R) :
    ∑ k : V, ∑ l : V, x r k l = 1 := h.toBase.sum_x r
lemma IsHlp1bpInlpFeasible.sum_xBar (h : IsHlp1bpInlpFeasible x xBar y z) (r : R) :
    ∑ k : V, ∑ l : V, xBar r k l = 1 := h.toBase.sum_xBar r
lemma IsHlp1bpInlpFeasible.edge_nonloop (h : IsHlp1bpInlpFeasible x xBar y z) (r : R)
    {k l : V} (hkl : k ≠ l) : x r k l + x r l k + xBar r k l + xBar r l k ≤ y s(k, l) :=
  h.toBase.edge_nonloop r hkl
lemma IsHlp1bpInlpFeasible.edge_loop (h : IsHlp1bpInlpFeasible x xBar y z) (r : R) (k : V) :
    x r k k + xBar r k k ≤ y s(k, k) := h.toBase.edge_loop r k
lemma IsHlp1bpInlpFeasible.hub_left (h : IsHlp1bpInlpFeasible x xBar y z) (k l : V) :
    y s(k, l) ≤ z k := h.toBase.hub_left k l
lemma IsHlp1bpInlpFeasible.hub_right (h : IsHlp1bpInlpFeasible x xBar y z) {k l : V}
    (hkl : k ≠ l) : y s(k, l) ≤ z l := h.toBase.hub_right hkl
lemma IsHlp1bpInlpFeasible.hub_mem (h : IsHlp1bpInlpFeasible x xBar y z) {e : Sym2 V} {m : V}
    (hm : m ∈ e) : y e ≤ z m := h.toBase.hub_mem hm
lemma IsHlp1bpInlpFeasible.x_binary (h : IsHlp1bpInlpFeasible x xBar y z) (r : R) (k l : V) :
    Optimization.IsBinary (x r k l) := h.toBase.x_binary r k l
lemma IsHlp1bpInlpFeasible.xBar_binary (h : IsHlp1bpInlpFeasible x xBar y z) (r : R) (k l : V) :
    Optimization.IsBinary (xBar r k l) := h.toBase.xBar_binary r k l
lemma IsHlp1bpInlpFeasible.z_binary (h : IsHlp1bpInlpFeasible x xBar y z) (k : V) :
    Optimization.IsBinary (z k) := h.toBase.z_binary k
lemma IsHlp1bpInlpFeasible.y_binary (h : IsHlp1bpInlpFeasible x xBar y z) (e : Sym2 V) :
    Optimization.IsBinary (y e) := h.toBase.y_binary e
lemma IsHlp1bpInlpFeasible.marin_orig_ineq (h : IsHlp1bpInlpFeasible x xBar y z) (r : R)
    (k : V) : x r k k + ∑ l ∈ univ.erase k, (x r k l + x r l k) ≤ z k :=
  ((isHlp1bpInlpFeasible_iff _ _ _ _).mp h).2.1 r k
lemma IsHlp1bpInlpFeasible.marin_backup_ineq (h : IsHlp1bpInlpFeasible x xBar y z) (r : R)
    (k : V) : xBar r k k + ∑ l ∈ univ.erase k, (xBar r k l + xBar r l k) ≤ z k :=
  ((isHlp1bpInlpFeasible_iff _ _ _ _).mp h).2.2 r k

end InlpProjections

end InlpConstraints

/-! ### Objective rearrangement `(1.1)`–`(1.11)` -/

section ObjectiveRearrangement

variable {V : Type u} {R : Type v}

/-- Raw bilinear INLP expected-cost objective for `(HLPLF-1BP)`. -/
def hlp1bpInlpObjRaw [Fintype V] [DecidableEq V] [Fintype R] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) : ℝ :=
  ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
    ∑ r : R, ∑ k : V, ∑ l : V, x r k l *
      (arcRoutingCost N r k l * (1 - N.p s(k, l)) +
        N.p s(k, l) *
          ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
            arcRoutingCost N r a.1 a.2 * xBar r a.1 a.2)

lemma hlp1bpInlpObjRaw_def [Fintype V] [DecidableEq V] [Fintype R] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    hlp1bpInlpObjRaw N x xBar y z =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, ∑ k : V, ∑ l : V, x r k l *
          (arcRoutingCost N r k l * (1 - N.p s(k, l)) +
            N.p s(k, l) *
              ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
                arcRoutingCost N r a.1 a.2 * xBar r a.1 a.2) := by
  rw [hlp1bpInlpObjRaw]

/-- Rearranged bilinear INLP objective for `(HLPLF-1BP)` factored by `arcRoutingCost`. -/
def hlp1bpInlpObj [Fintype V] [DecidableEq V] [Fintype R] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) : ℝ :=
  ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
    ∑ r : R, ∑ k : V, ∑ l : V, arcRoutingCost N r k l *
      ((1 - N.p s(k, l)) * x r k l +
        xBar r k l *
          ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
            N.p s(a.1, a.2) * x r a.1 a.2)

lemma hlp1bpInlpObj_def [Fintype V] [DecidableEq V] [Fintype R] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    hlp1bpInlpObj N x xBar y z =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, ∑ k : V, ∑ l : V, arcRoutingCost N r k l *
          ((1 - N.p s(k, l)) * x r k l +
            xBar r k l *
              ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
                N.p s(a.1, a.2) * x r a.1 a.2) := by
  rw [hlp1bpInlpObj]

/-- Exact algebraic equivalence between the raw and rearranged `(HLPLF-1BP)` INLP objectives. -/
theorem hlp1bpInlpObjRaw_eq_hlp1bpInlpObj [Fintype V] [DecidableEq V] [Fintype R]
    (N : HubNetwork V R) (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    hlp1bpInlpObjRaw N x xBar y z = hlp1bpInlpObj N x xBar y z := by
  rw [hlp1bpInlpObjRaw_def, hlp1bpInlpObj_def]; congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  have hL :
      (∑ k : V, ∑ l : V, x r k l * (arcRoutingCost N r k l * (1 - N.p s(k, l)) +
        N.p s(k, l) * ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
          arcRoutingCost N r a.1 a.2 * xBar r a.1 a.2)) =
        (∑ k : V, ∑ l : V, arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l)) +
        ∑ p : V × V, ∑ a : V × V, if s(a.1, a.2) ≠ s(p.1, p.2) then
          x r p.1 p.2 * N.p s(p.1, p.2) * arcRoutingCost N r a.1 a.2 * xBar r a.1 a.2 else 0 := by
    simp only [mul_add, sum_add_distrib, mul_sum, sum_filter]; congr 1
    · exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
    · rw [← Fintype.sum_prod_type' (f := fun k l ↦ ∑ a : V × V, x r k l * (N.p s(k, l) *
        if s(a.1, a.2) ≠ s(k, l) then arcRoutingCost N r a.1 a.2 * xBar r a.1 a.2 else 0))]
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun a _ ↦ ?_; split_ifs <;> [ring; simp]
  have hR :
      (∑ k : V, ∑ l : V, arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l +
        xBar r k l * ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
          N.p s(a.1, a.2) * x r a.1 a.2)) =
        (∑ k : V, ∑ l : V, arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l)) +
        ∑ p : V × V, ∑ a : V × V, if s(a.1, a.2) ≠ s(p.1, p.2) then
          arcRoutingCost N r p.1 p.2 * xBar r p.1 p.2 * N.p s(a.1, a.2) * x r a.1 a.2 else 0 := by
    simp only [mul_add, sum_add_distrib, mul_sum, sum_filter]; congr 1
    rw [← Fintype.sum_prod_type' (f := fun k l ↦ ∑ a : V × V, arcRoutingCost N r k l *
      (xBar r k l * if s(a.1, a.2) ≠ s(k, l) then N.p s(a.1, a.2) * x r a.1 a.2 else 0))]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun a _ ↦ ?_; split_ifs <;> [ring; simp]
  rw [hL, hR]; congr 1; rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases hne : s(a.1, a.2) = s(b.1, b.2) <;> [simp [hne]; (simp [hne, Ne.symm hne]; ring)]

end ObjectiveRearrangement

/-! ### Combinatorial ↔ INLP equivalence -/

section CombinatorialEquivalence

variable {V : Type u} {R : Type v}

/-- Combinatorial feasibility for `(HLPLF-1BP)`: `(H, E_H)` is a valid backbone and each
commodity `r` has single-arc original and backup hub paths on distinct underlying edges. -/
def IsComb1bpFeasible (H : Finset V) (E_H : Finset (Sym2 V))
    (orig backup : R → V × V) : Prop :=
  IsBackbone H E_H ∧
  ∀ r : R,
    IsSingleArcPath H E_H (orig r).1 (orig r).2 ∧
    IsSingleArcPath H E_H (backup r).1 (backup r).2 ∧
    s((orig r).1, (orig r).2) ≠ s((backup r).1, (backup r).2)

lemma isComb1bpFeasible_def (H : Finset V) (E_H : Finset (Sym2 V)) (orig backup : R → V × V) :
    IsComb1bpFeasible H E_H orig backup =
      (IsBackbone H E_H ∧ ∀ r : R, IsSingleArcPath H E_H (orig r).1 (orig r).2 ∧
        IsSingleArcPath H E_H (backup r).1 (backup r).2 ∧
        s((orig r).1, (orig r).2) ≠ s((backup r).1, (backup r).2)) := by
  rw [IsComb1bpFeasible]

@[simp, grind =]
lemma isComb1bpFeasible_iff (H : Finset V) (E_H : Finset (Sym2 V)) (orig backup : R → V × V) :
    IsComb1bpFeasible H E_H orig backup ↔
      IsBackbone H E_H ∧ ∀ r : R, IsSingleArcPath H E_H (orig r).1 (orig r).2 ∧
        IsSingleArcPath H E_H (backup r).1 (backup r).2 ∧
        s((orig r).1, (orig r).2) ≠ s((backup r).1, (backup r).2) := by
  rw [isComb1bpFeasible_def]

lemma IsComb1bpFeasible.isBackbone {H : Finset V} {E_H : Finset (Sym2 V)}
    {orig backup : R → V × V} (h : IsComb1bpFeasible H E_H orig backup) :
    IsBackbone H E_H := ((isComb1bpFeasible_iff _ _ _ _).mp h).1

lemma IsComb1bpFeasible.orig_feasible {H : Finset V} {E_H : Finset (Sym2 V)}
    {orig backup : R → V × V} (h : IsComb1bpFeasible H E_H orig backup) (r : R) :
    IsSingleArcPath H E_H (orig r).1 (orig r).2 :=
  (((isComb1bpFeasible_iff _ _ _ _).mp h).2 r).1

lemma IsComb1bpFeasible.backup_feasible {H : Finset V} {E_H : Finset (Sym2 V)}
    {orig backup : R → V × V} (h : IsComb1bpFeasible H E_H orig backup) (r : R) :
    IsSingleArcPath H E_H (backup r).1 (backup r).2 :=
  (((isComb1bpFeasible_iff _ _ _ _).mp h).2 r).2.1

lemma IsComb1bpFeasible.arc_disjoint {H : Finset V} {E_H : Finset (Sym2 V)}
    {orig backup : R → V × V} (h : IsComb1bpFeasible H E_H orig backup) (r : R) :
    s((orig r).1, (orig r).2) ≠ s((backup r).1, (backup r).2) :=
  (((isComb1bpFeasible_iff _ _ _ _).mp h).2 r).2.2

/-- Every combinatorially feasible `(HLPLF-1BP)` solution induces an INLP-feasible indicator
tuple with identical objective value `hlp1bpInlpObj = hlplf1bpCombCost`. -/
theorem IsComb1bpFeasible.to_inlp [Fintype V] [DecidableEq V] [Fintype R]
    (N : HubNetwork V R) {H : Finset V} {E_H : Finset (Sym2 V)}
    {orig backup : R → V × V} (h : IsComb1bpFeasible H E_H orig backup) :
    let x : R → V → V → ℝ := fun r k l ↦ if orig r = (k, l) then 1 else 0
    let xBar : R → V → V → ℝ := fun r k l ↦ if backup r = (k, l) then 1 else 0
    let y : Sym2 V → ℝ := fun e ↦ if e ∈ E_H then 1 else 0
    let z : V → ℝ := fun k ↦ if k ∈ H then 1 else 0
    IsHlp1bpInlpFeasible x xBar y z ∧
      hlp1bpInlpObj N x xBar y z = hlplf1bpCombCost N H E_H orig backup := by
  classical
  dsimp only
  set x : R → V → V → ℝ := fun r k l ↦ if orig r = (k, l) then 1 else 0
  set xBar : R → V → V → ℝ := fun r k l ↦ if backup r = (k, l) then 1 else 0
  set y : Sym2 V → ℝ := fun e ↦ if e ∈ E_H then 1 else 0
  set z : V → ℝ := fun k ↦ if k ∈ H then 1 else 0
  have hbase : IsHlp1bpBaseFeasible x xBar y z := by
    rw [isHlp1bpBaseFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ ↦ Optimization.isBinary_ite _,
      fun _ _ _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_ite _,
      fun _ ↦ Optimization.isBinary_ite _⟩
    · intro r; rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_eq_single (orig r) fun p hp ↦ by simp [x, hp.symm]).trans (by simp [x])
    · intro r; rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_eq_single (backup r) fun p hp ↦ by simp [xBar, hp.symm]).trans
        (by simp [xBar])
    · intro r k l hkl
      have hdisj := h.arc_disjoint r
      have horig := (isSingleArcPath_iff H E_H (orig r).1 (orig r).2).mp (h.orig_feasible r)
      have hback :=
        (isSingleArcPath_iff H E_H (backup r).1 (backup r).2).mp (h.backup_feasible r)
      dsimp only [x, xBar, y]
      split_ifs with h1 h2 h3 h4 <;> simp_all [Sym2.eq_swap]
    · intro r k
      have hdisj := h.arc_disjoint r
      have horig := (isSingleArcPath_iff H E_H (orig r).1 (orig r).2).mp (h.orig_feasible r)
      have hback :=
        (isSingleArcPath_iff H E_H (backup r).1 (backup r).2).mp (h.backup_feasible r)
      dsimp only [x, xBar, y]
      split_ifs with h1 h2 <;> simp_all
    · intro k l; dsimp only [y, z]
      split_ifs with he hk <;>
        [norm_num; exact absurd (h.isBackbone.left_mem he) hk; norm_num; norm_num]
    · intro k l _; dsimp only [y, z]
      split_ifs with he hl <;>
        [norm_num; exact absurd (h.isBackbone.right_mem he) hl; norm_num; norm_num]
  refine ⟨(isHlp1bpInlpFeasible_iff_base x xBar y z).mpr hbase, ?_⟩
  rw [hlp1bpInlpObj_def, hlplf1bpCombCost_def, setupCost_def]
  rw [show ∑ k : V, N.f k * z k = ∑ k ∈ H, N.f k by simp [z, mul_ite],
      show ∑ e : Sym2 V, N.h e * y e = ∑ e ∈ E_H, N.h e by simp [y, mul_ite]]
  congr 1; refine sum_congr rfl fun r _ ↦ ?_; rw [expectedArcCost_def]
  have hr1 :
      (∑ k : V, ∑ l : V, arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l +
        xBar r k l * ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
          N.p s(a.1, a.2) * x r a.1 a.2)) =
        (∑ p : V × V, arcRoutingCost N r p.1 p.2 * (1 - N.p s(p.1, p.2)) * x r p.1 p.2) +
        ∑ q : V × V, arcRoutingCost N r q.1 q.2 * xBar r q.1 q.2 *
          ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(q.1, q.2)),
            N.p s(a.1, a.2) * x r a.1 a.2 := by
    simp only [mul_add, sum_add_distrib]
    congr 1
    · rw [← Fintype.sum_prod_type' (f := fun k l ↦
        arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l))]
      exact sum_congr rfl fun p _ ↦ by ring
    · rw [← Fintype.sum_prod_type' (f := fun k l ↦ arcRoutingCost N r k l * (xBar r k l *
        ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
          N.p s(a.1, a.2) * x r a.1 a.2))]
      exact sum_congr rfl fun q _ ↦ by ring
  rw [hr1, Fintype.sum_eq_single (orig r) (fun p hp ↦ by simp [x, hp.symm]),
    Fintype.sum_eq_single (backup r) (fun q hq ↦ by simp [xBar, hq.symm])]
  have hinner :
      (∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s((backup r).1, (backup r).2)),
        N.p s(a.1, a.2) * x r a.1 a.2) = N.p s((orig r).1, (orig r).2) := by
    rw [sum_filter, Fintype.sum_eq_single (orig r) (fun a ha ↦ by simp [x, ha.symm])]
    simp [x, h.arc_disjoint r]
  rw [hinner]; simp [x, xBar]; ring

private lemma existsUnique_eq_one_of_binary_sum [Fintype V] {u : V → V → ℝ}
    (hu : ∀ k l : V, Optimization.IsBinary (u k l)) (hsum : ∑ k : V, ∑ l : V, u k l = 1) :
    ∃! p : V × V, u p.1 p.2 = 1 := by
  classical
  have hsum' : ∑ p : V × V, u p.1 p.2 = 1 := by simpa [Fintype.sum_prod_type] using hsum
  have hex : ∃ p : V × V, u p.1 p.2 = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ p : V × V, u p.1 p.2 = 0 :=
      sum_eq_zero fun p _ ↦ (hu p.1 p.2).eq_zero_of_ne_one (hnone p)
    linarith
  rcases hex with ⟨p, hp⟩
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hqp
  have h1 := add_sum_erase univ (fun a : V × V ↦ u a.1 a.2) (mem_univ p)
  have h2 := single_le_sum (fun a _ ↦ (hu a.1 a.2).nonneg) (mem_erase.mpr ⟨hqp, mem_univ q⟩)
  linarith

/-- Every INLP-feasible tuple `(x, xBar, y, z)` decodes to a combinatorially feasible backbone
and routing plan with identical indicator entries and equal objective value. -/
theorem IsHlp1bpInlpFeasible.to_comb [Fintype V] [DecidableEq V] [Fintype R]
    (N : HubNetwork V R) {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpInlpFeasible x xBar y z) :
    ∃ (H : Finset V) (E_H : Finset (Sym2 V)) (orig backup : R → V × V),
      IsComb1bpFeasible H E_H orig backup ∧
      (∀ r k l, x r k l = if orig r = (k, l) then 1 else 0) ∧
      (∀ r k l, xBar r k l = if backup r = (k, l) then 1 else 0) ∧
      (∀ e, y e = if e ∈ E_H then 1 else 0) ∧
      (∀ k, z k = if k ∈ H then 1 else 0) ∧
      hlp1bpInlpObj N x xBar y z = hlplf1bpCombCost N H E_H orig backup := by
  classical
  let H : Finset V := univ.filter fun k ↦ z k = 1
  let E_H : Finset (Sym2 V) := univ.filter fun e ↦ y e = 1
  have huniqX : ∀ r : R, ∃! p : V × V, x r p.1 p.2 = 1 :=
    fun r ↦ existsUnique_eq_one_of_binary_sum (h.x_binary r) (h.sum_x r)
  have huniqXb : ∀ r : R, ∃! p : V × V, xBar r p.1 p.2 = 1 :=
    fun r ↦ existsUnique_eq_one_of_binary_sum (h.xBar_binary r) (h.sum_xBar r)
  let orig : R → V × V := fun r ↦ (huniqX r).choose
  let backup : R → V × V := fun r ↦ (huniqXb r).choose
  have horig1 : ∀ r, x r (orig r).1 (orig r).2 = 1 := fun r ↦ (huniqX r).choose_spec.1
  have hback1 : ∀ r, xBar r (backup r).1 (backup r).2 = 1 := fun r ↦ (huniqXb r).choose_spec.1
  have hx_ind : ∀ r k l, x r k l = if orig r = (k, l) then 1 else 0 := fun r k l ↦ by
    split_ifs with heq
    · have h' := horig1 r; rwa [heq] at h'
    · exact (h.x_binary r k l).eq_zero_of_ne_one fun h1 ↦
        heq ((huniqX r).choose_spec.2 (k, l) h1).symm
  have hxb_ind : ∀ r k l, xBar r k l = if backup r = (k, l) then 1 else 0 := fun r k l ↦ by
    split_ifs with heq
    · have h' := hback1 r; rwa [heq] at h'
    · exact (h.xBar_binary r k l).eq_zero_of_ne_one fun h1 ↦
        heq ((huniqXb r).choose_spec.2 (k, l) h1).symm
  have hy_ind : ∀ e, y e = if e ∈ E_H then 1 else 0 := fun e ↦ by
    split_ifs with he
    · exact (mem_filter.mp he).2
    · exact (h.y_binary e).eq_zero_of_ne_one fun h1 ↦ he (mem_filter.mpr ⟨mem_univ e, h1⟩)
  have hz_ind : ∀ k, z k = if k ∈ H then 1 else 0 := fun k ↦ by
    split_ifs with hk
    · exact (mem_filter.mp hk).2
    · exact (h.z_binary k).eq_zero_of_ne_one fun h1 ↦ hk (mem_filter.mpr ⟨mem_univ k, h1⟩)
  have hbb : IsBackbone H E_H := (isBackbone_iff H E_H).mpr fun e he k hk ↦ mem_filter.mpr
    ⟨mem_univ k, (h.z_binary k).eq_one_of_ne_zero fun h0 ↦ by
      linarith [(mem_filter.mp he).2 ▸ h.hub_mem hk]⟩
  have hsingle : ∀ {u : R → V → V → ℝ} {p : R → V × V},
      (∀ r k l, u r k l ≤ y s(k, l)) → (∀ r, u r (p r).1 (p r).2 = 1) →
      ∀ r, IsSingleArcPath H E_H (p r).1 (p r).2 := by
    intro u p hle hp1 r
    have hye : y s((p r).1, (p r).2) = 1 :=
      (h.y_binary _).eq_one_of_ne_zero fun h0 ↦ by linarith [hp1 r, hle r (p r).1 (p r).2]
    have hemem : s((p r).1, (p r).2) ∈ E_H := mem_filter.mpr ⟨mem_univ _, hye⟩
    exact (isSingleArcPath_iff _ _ _ _).mpr ⟨((isBackbone_iff _ _).mp hbb) _ hemem _
      (Sym2.mem_mk_left _ _), ((isBackbone_iff _ _).mp hbb) _ hemem _
      (Sym2.mem_mk_right _ _), hemem⟩
  have hx_le : ∀ r k l, x r k l ≤ y s(k, l) := fun r k l ↦ by
    by_cases hkl : k = l
    · subst hkl; linarith [h.edge_loop r k, (h.xBar_binary r k k).nonneg]
    · linarith [h.edge_nonloop r hkl, (h.x_binary r l k).nonneg,
        (h.xBar_binary r k l).nonneg, (h.xBar_binary r l k).nonneg]
  have hxb_le : ∀ r k l, xBar r k l ≤ y s(k, l) := fun r k l ↦ by
    by_cases hkl : k = l
    · subst hkl; linarith [h.edge_loop r k, (h.x_binary r k k).nonneg]
    · linarith [h.edge_nonloop r hkl, (h.x_binary r k l).nonneg,
        (h.x_binary r l k).nonneg, (h.xBar_binary r l k).nonneg]
  have hcomb : IsComb1bpFeasible H E_H orig backup := by
    refine (isComb1bpFeasible_iff _ _ _ _).mpr ⟨hbb, fun r ↦
      ⟨hsingle hx_le horig1 r, hsingle hxb_le hback1 r, fun heq ↦ ?_⟩⟩
    have hx1 := horig1 r; have hxb1 := hback1 r
    set a := (orig r).1; set b := (orig r).2; set c := (backup r).1; set d := (backup r).2
    by_cases hab : a = b
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [rw [← h1, ← h2] at hxb1; rw [← h2, ← h1] at hxb1] <;>
        [rw [← hab] at hx1 hxb1; rw [← hab] at hx1 hxb1] <;>
        linarith [h.edge_loop r a, (h.y_binary s(a, a)).le_one]
    · have hle := h.edge_nonloop r hab; have hy1 := (h.y_binary s(a, b)).le_one
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] at hxb1
      · linarith [(h.x_binary r b a).nonneg, (h.xBar_binary r b a).nonneg]
      · linarith [(h.x_binary r b a).nonneg, (h.xBar_binary r a b).nonneg]
  refine ⟨H, E_H, orig, backup, hcomb, hx_ind, hxb_ind, hy_ind, hz_ind, ?_⟩
  rw [show x = fun r k l ↦ if orig r = (k, l) then 1 else 0 from funext fun _ ↦
      funext fun _ ↦ funext (hx_ind _ _),
    show xBar = fun r k l ↦ if backup r = (k, l) then 1 else 0 from funext fun _ ↦
      funext fun _ ↦ funext (hxb_ind _ _),
    show y = fun e ↦ if e ∈ E_H then 1 else 0 from funext hy_ind,
    show z = fun k ↦ if k ∈ H then 1 else 0 from funext hz_ind]
  exact (hcomb.to_inlp N).2

end CombinatorialEquivalence

/-! ### Linearized MILP `(M1)` (`(1.12)`–`(1.14)`) and attainment -/

section LinearizedMilp

variable {V : Type u} {R : Type v}

lemma sym2_univ_nonempty [Fintype V] [Nonempty V] :
    (univ : Finset (Sym2 V)).Nonempty :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨s(v, v), mem_univ _⟩

/-- Feasibility for the linearized MILP `(M1)` (`(HLPLF-1BP)`): INLP constraints `(1.1)`–`(1.11)`
together with McCormick-style probability constraints `(1.12)`–`(1.14)`. -/
def IsM1MilpFeasible [Fintype V] [DecidableEq V] [Nonempty V] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (P : R → V → V → ℝ) : Prop :=
  IsHlp1bpInlpFeasible x xBar y z ∧
  (∀ r : R, ∀ k l : V,
    (∑ k' : V, ∑ l' : V, N.p s(k', l') * x r k' l') + (xBar r k l - 1) ≤ P r k l) ∧
  (∀ r : R, ∀ k l : V, 0 ≤ P r k l) ∧
  (∀ r : R, ∑ k : V, ∑ l : V, P r k l ≤ univ.sup' sym2_univ_nonempty N.p)

lemma isM1MilpFeasible_def [Fintype V] [DecidableEq V] [Nonempty V] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (P : R → V → V → ℝ) :
    IsM1MilpFeasible N x xBar y z P =
      (IsHlp1bpInlpFeasible x xBar y z ∧
       (∀ r : R, ∀ k l : V,
         (∑ k' : V, ∑ l' : V, N.p s(k', l') * x r k' l') + (xBar r k l - 1) ≤ P r k l) ∧
       (∀ r : R, ∀ k l : V, 0 ≤ P r k l) ∧
       (∀ r : R, ∑ k : V, ∑ l : V, P r k l ≤ univ.sup' sym2_univ_nonempty N.p)) := by
  rw [IsM1MilpFeasible]

@[simp, grind =]
lemma isM1MilpFeasible_iff [Fintype V] [DecidableEq V] [Nonempty V] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (P : R → V → V → ℝ) :
    IsM1MilpFeasible N x xBar y z P ↔
      IsHlp1bpInlpFeasible x xBar y z ∧
      (∀ r : R, ∀ k l : V,
        (∑ k' : V, ∑ l' : V, N.p s(k', l') * x r k' l') + (xBar r k l - 1) ≤ P r k l) ∧
      (∀ r : R, ∀ k l : V, 0 ≤ P r k l) ∧
      (∀ r : R, ∑ k : V, ∑ l : V, P r k l ≤ univ.sup' sym2_univ_nonempty N.p) := by
  rw [isM1MilpFeasible_def]

lemma IsM1MilpFeasible.toInlp [Fintype V] [DecidableEq V] [Nonempty V] {N : HubNetwork V R}
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ} {P : R → V → V → ℝ}
    (h : IsM1MilpFeasible N x xBar y z P) : IsHlp1bpInlpFeasible x xBar y z :=
  ((isM1MilpFeasible_iff N _ _ _ _ _).mp h).1

lemma IsM1MilpFeasible.prob_lower [Fintype V] [DecidableEq V] [Nonempty V] {N : HubNetwork V R}
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ} {P : R → V → V → ℝ}
    (h : IsM1MilpFeasible N x xBar y z P) (r : R) (k l : V) :
    (∑ k' : V, ∑ l' : V, N.p s(k', l') * x r k' l') + (xBar r k l - 1) ≤ P r k l :=
  ((isM1MilpFeasible_iff N _ _ _ _ _).mp h).2.1 r k l

lemma IsM1MilpFeasible.prob_nonneg [Fintype V] [DecidableEq V] [Nonempty V] {N : HubNetwork V R}
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ} {P : R → V → V → ℝ}
    (h : IsM1MilpFeasible N x xBar y z P) (r : R) (k l : V) : 0 ≤ P r k l :=
  ((isM1MilpFeasible_iff N _ _ _ _ _).mp h).2.2.1 r k l

lemma IsM1MilpFeasible.prob_sum_le [Fintype V] [DecidableEq V] [Nonempty V] {N : HubNetwork V R}
    {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ} {P : R → V → V → ℝ}
    (h : IsM1MilpFeasible N x xBar y z P) (r : R) :
    ∑ k : V, ∑ l : V, P r k l ≤ univ.sup' sym2_univ_nonempty N.p :=
  ((isM1MilpFeasible_iff N _ _ _ _ _).mp h).2.2.2 r

/-- Linearized MILP `(M1)` objective function. -/
def m1MilpObj [Fintype V] [Fintype R] (N : HubNetwork V R)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (P : R → V → V → ℝ) : ℝ :=
  ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
    ∑ r : R, ∑ k : V, ∑ l : V, arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l + P r k l)

lemma m1MilpObj_def [Fintype V] [Fintype R] (N : HubNetwork V R)
    (x : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) (P : R → V → V → ℝ) :
    m1MilpObj N x y z P =
      ∑ k : V, N.f k * z k + ∑ e : Sym2 V, N.h e * y e +
        ∑ r : R, ∑ k : V, ∑ l : V,
          arcRoutingCost N r k l * ((1 - N.p s(k, l)) * x r k l + P r k l) := by
  rw [m1MilpObj]

/-- Exact backup failure probability `P^r_{kl}` induced by routing variables `(x, xBar)`. -/
def canonicalBackupProb [Fintype V] [DecidableEq V] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (r : R) (k l : V) : ℝ :=
  xBar r k l *
    ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)), N.p s(a.1, a.2) * x r a.1 a.2

lemma canonicalBackupProb_def [Fintype V] [DecidableEq V] (N : HubNetwork V R)
    (x xBar : R → V → V → ℝ) (r : R) (k l : V) :
    canonicalBackupProb N x xBar r k l =
      xBar r k l *
        ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
          N.p s(a.1, a.2) * x r a.1 a.2 := by
  rw [canonicalBackupProb]

/-- Evaluating `m1MilpObj` at `canonicalBackupProb` recovers the exact INLP objective. -/
@[simp]
theorem m1MilpObj_canonicalBackupProb [Fintype V] [DecidableEq V] [Fintype R]
    (N : HubNetwork V R) (x xBar : R → V → V → ℝ) (y : Sym2 V → ℝ) (z : V → ℝ) :
    m1MilpObj N x y z (canonicalBackupProb N x xBar) = hlp1bpInlpObj N x xBar y z := by
  rw [m1MilpObj_def, hlp1bpInlpObj_def]
  simp only [canonicalBackupProb_def]

private lemma canonicalBackupProb_eq_full_of_xBar_one [Fintype V] [DecidableEq V]
    (N : HubNetwork V R) {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    (h : IsHlp1bpInlpFeasible x xBar y z) {r : R} {k l : V} (hxb : xBar r k l = 1) :
    canonicalBackupProb N x xBar r k l = ∑ k' : V, ∑ l' : V, N.p s(k', l') * x r k' l' := by
  rw [canonicalBackupProb_def, hxb, one_mul, sum_filter, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs with hne
  · rfl
  · push Not at hne
    have hzero : x r a.1 a.2 = 0 := by
      rcases Sym2.eq_iff.mp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hkl : k = l
        · subst hkl; rw [h1, h2]
          linarith [h.edge_loop r k, (h.x_binary r k k).nonneg, (h.y_binary s(k, k)).le_one]
        · rw [h1, h2]
          linarith [h.edge_nonloop r hkl, (h.x_binary r k l).nonneg, (h.x_binary r l k).nonneg,
            (h.xBar_binary r l k).nonneg, (h.y_binary s(k, l)).le_one]
      · by_cases hkl : k = l
        · subst hkl; rw [h1, h2]
          linarith [h.edge_loop r k, (h.x_binary r k k).nonneg, (h.y_binary s(k, k)).le_one]
        · rw [h1, h2]
          linarith [h.edge_nonloop r hkl, (h.x_binary r k l).nonneg, (h.x_binary r l k).nonneg,
            (h.xBar_binary r l k).nonneg, (h.y_binary s(k, l)).le_one]
    simp [hzero]

/-- Any INLP-feasible `(x, xBar, y, z)` together with `canonicalBackupProb N x xBar` is feasible
for `(M1)` under `N.ValidProbs`. -/
theorem IsHlp1bpInlpFeasible.canonicalBackupProb_m1Feasible [Fintype V] [DecidableEq V]
    [Nonempty V] {N : HubNetwork V R} (hp : N.ValidProbs) {x xBar : R → V → V → ℝ}
    {y : Sym2 V → ℝ} {z : V → ℝ} (h : IsHlp1bpInlpFeasible x xBar y z) :
    IsM1MilpFeasible N x xBar y z (canonicalBackupProb N x xBar) := by
  rw [isM1MilpFeasible_iff]
  refine ⟨h, fun r k l ↦ ?_, fun r k l ↦ ?_, fun r ↦ ?_⟩
  · rcases h.xBar_binary r k l with h0 | h1
    · rw [canonicalBackupProb_def, h0, zero_mul]
      have hle : ∑ k' : V, ∑ l' : V, N.p s(k', l') * x r k' l' ≤ ∑ k' : V, ∑ l' : V, x r k' l' :=
        sum_le_sum fun k' _ ↦ sum_le_sum fun l' _ ↦
          mul_le_of_le_one_left (h.x_binary r k' l').nonneg (hp.le_one s(k', l'))
      linarith [h.sum_x r]
    · rw [canonicalBackupProb_eq_full_of_xBar_one N h h1, h1, sub_self, add_zero]
  · rw [canonicalBackupProb_def]
    exact mul_nonneg (h.xBar_binary r k l).nonneg
      (sum_nonneg fun a _ ↦ mul_nonneg (hp.nonneg _) (h.x_binary r a.1 a.2).nonneg)
  · have hbound : ∀ k l : V, canonicalBackupProb N x xBar r k l ≤
        xBar r k l * univ.sup' sym2_univ_nonempty N.p := fun k l ↦ by
      rw [canonicalBackupProb_def]
      refine mul_le_mul_of_nonneg_left ?_ (h.xBar_binary r k l).nonneg
      calc ∑ a ∈ univ.filter (fun a : V × V ↦ s(a.1, a.2) ≠ s(k, l)),
              N.p s(a.1, a.2) * x r a.1 a.2
          ≤ ∑ a : V × V, N.p s(a.1, a.2) * x r a.1 a.2 :=
            sum_le_univ_sum_of_nonneg fun a ↦
              mul_nonneg (hp.nonneg _) (h.x_binary r a.1 a.2).nonneg
        _ ≤ ∑ a : V × V, univ.sup' sym2_univ_nonempty N.p * x r a.1 a.2 :=
            sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (le_sup' N.p (mem_univ _))
              (h.x_binary r a.1 a.2).nonneg
        _ = univ.sup' sym2_univ_nonempty N.p * ∑ k' : V, ∑ l' : V, x r k' l' := by
            rw [← mul_sum, Fintype.sum_prod_type']
        _ = univ.sup' sym2_univ_nonempty N.p := by rw [h.sum_x r, mul_one]
    calc ∑ k : V, ∑ l : V, canonicalBackupProb N x xBar r k l
        ≤ ∑ k : V, ∑ l : V, xBar r k l * univ.sup' sym2_univ_nonempty N.p :=
          sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ hbound k l
      _ = (∑ k : V, ∑ l : V, xBar r k l) * univ.sup' sym2_univ_nonempty N.p := by
          simp_rw [← sum_mul]
      _ = univ.sup' sym2_univ_nonempty N.p := by rw [h.sum_xBar r, one_mul]

/-- Every `(M1)`-feasible vector `P` bounds `canonicalBackupProb` from above. -/
theorem IsM1MilpFeasible.canonicalBackupProb_le [Fintype V] [DecidableEq V] [Nonempty V]
    {N : HubNetwork V R} {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ} {z : V → ℝ}
    {P : R → V → V → ℝ} (h : IsM1MilpFeasible N x xBar y z P) (r : R) (k l : V) :
    canonicalBackupProb N x xBar r k l ≤ P r k l := by
  rcases h.toInlp.xBar_binary r k l with h0 | h1
  · rw [canonicalBackupProb_def, h0, zero_mul]; exact h.prob_nonneg r k l
  · rw [canonicalBackupProb_eq_full_of_xBar_one N h.toInlp h1]
    have hlow := h.prob_lower r k l
    rw [h1, sub_self, add_zero] at hlow
    exact hlow

/-- Under `N.NonnegCosts`, the INLP objective never exceeds the linearized `(M1)` objective. -/
theorem IsM1MilpFeasible.hlp1bpInlpObj_le [Fintype V] [DecidableEq V] [Nonempty V] [Fintype R]
    {N : HubNetwork V R} (hN : N.NonnegCosts) {x xBar : R → V → V → ℝ} {y : Sym2 V → ℝ}
    {z : V → ℝ} {P : R → V → V → ℝ} (h : IsM1MilpFeasible N x xBar y z P) :
    hlp1bpInlpObj N x xBar y z ≤ m1MilpObj N x y z P := by
  rw [← m1MilpObj_canonicalBackupProb N x xBar y z, m1MilpObj_def, m1MilpObj_def]
  refine add_le_add le_rfl (sum_le_sum fun r _ ↦ sum_le_sum fun k _ ↦ sum_le_sum fun l _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (h.canonicalBackupProb_le r k l) _) (arcRoutingCost_nonneg hN r k l)

/-- Existence of an optimal solution to the linearized MILP `(M1)` whenever `(M1)` is feasible,
obtained by minimizing `hlp1bpInlpObj` over the finite set of binary `(x, xBar, y, z)`. -/
theorem exists_optimal_m1_of_feasible [Fintype V] [DecidableEq V] [Nonempty V] [Fintype R]
    {N : HubNetwork V R} (hN : N.NonnegCosts) (hp : N.ValidProbs)
    (hex : ∃ x xBar y z P, IsM1MilpFeasible N x xBar y z P) :
    ∃ x xBar y z P, IsM1MilpFeasible N x xBar y z P ∧
      ∀ x' xBar' y' z' P', IsM1MilpFeasible N x' xBar' y' z' P' →
        m1MilpObj N x y z P ≤ m1MilpObj N x' y' z' P' := by
  classical
  let b2r : Bool → ℝ := fun b ↦ if b then 1 else 0
  let B := (R → V → V → Bool) × (R → V → V → Bool) × (Sym2 V → Bool) × (V → Bool)
  let dx : B → R → V → V → ℝ := fun b r k l ↦ b2r (b.1 r k l)
  let dxb : B → R → V → V → ℝ := fun b r k l ↦ b2r (b.2.1 r k l)
  let dy : B → Sym2 V → ℝ := fun b e ↦ b2r (b.2.2.1 e)
  let dz : B → V → ℝ := fun b k ↦ b2r (b.2.2.2 k)
  let S : Finset B := univ.filter fun b ↦ IsHlp1bpInlpFeasible (dx b) (dxb b) (dy b) (dz b)
  have hmem : ∀ {x xBar y z}, IsHlp1bpInlpFeasible x xBar y z →
      ∃ b ∈ S, dx b = x ∧ dxb b = xBar ∧ dy b = y ∧ dz b = z := by
    intro x xBar y z hfeas
    let b : B := (fun r k l ↦ decide (x r k l = 1), fun r k l ↦ decide (xBar r k l = 1),
      fun e ↦ decide (y e = 1), fun k ↦ decide (z k = 1))
    have hdx : dx b = x := funext fun r ↦ funext fun k ↦ funext fun l ↦ by
      rcases hfeas.x_binary r k l with h0 | h1 <;> [simp [dx, b, b2r, h0]; simp [dx, b, b2r, h1]]
    have hdxb : dxb b = xBar := funext fun r ↦ funext fun k ↦ funext fun l ↦ by
      rcases hfeas.xBar_binary r k l with h0 | h1 <;>
        [simp [dxb, b, b2r, h0]; simp [dxb, b, b2r, h1]]
    have hdy : dy b = y := funext fun e ↦ by
      rcases hfeas.y_binary e with h0 | h1 <;> [simp [dy, b, b2r, h0]; simp [dy, b, b2r, h1]]
    have hdz : dz b = z := funext fun k ↦ by
      rcases hfeas.z_binary k with h0 | h1 <;> [simp [dz, b, b2r, h0]; simp [dz, b, b2r, h1]]
    exact ⟨b, mem_filter.mpr ⟨mem_univ b, by rwa [hdx, hdxb, hdy, hdz]⟩, hdx, hdxb, hdy, hdz⟩
  rcases hex with ⟨x₀, xBar₀, y₀, z₀, P₀, h₀⟩
  obtain ⟨b₀, hb₀, -⟩ := hmem h₀.toInlp
  obtain ⟨bMin, hbMin, hmin⟩ :=
    S.exists_min_image (fun b ↦ hlp1bpInlpObj N (dx b) (dxb b) (dy b) (dz b)) ⟨b₀, hb₀⟩
  have hfeasMin : IsHlp1bpInlpFeasible (dx bMin) (dxb bMin) (dy bMin) (dz bMin) :=
    (mem_filter.mp hbMin).2
  refine ⟨dx bMin, dxb bMin, dy bMin, dz bMin, canonicalBackupProb N (dx bMin) (dxb bMin),
    hfeasMin.canonicalBackupProb_m1Feasible hp, fun x' xBar' y' z' P' h' ↦ ?_⟩
  obtain ⟨b', hb', rfl, rfl, rfl, rfl⟩ := hmem h'.toInlp
  rw [m1MilpObj_canonicalBackupProb]
  exact (hmin b' hb').trans (h'.hlp1bpInlpObj_le hN)

end LinearizedMilp

end Papers.arxiv_2204_03707
