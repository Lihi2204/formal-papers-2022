module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comfortability and Quantum Total Variance

This module formalizes the comfortability `\mathcal{E}_\mu` and quantum total variance
`‖\mu - \nu‖_{QTV}` from Section 2.3 and Appendix A of Ishikawa, Kubota, and
Segawa (`arXiv:2210.08420v1`):
1. The comfortability `\mathcal{E}_\mu = \sum_{u \in V} \mu(u)` of a real-valued vertex weight
   function `\mu : V \to \mathbb{R}` on a finite vertex set `V`.
2. The quantum total variance `‖\mu - \nu‖_{QTV} = \max_{V' \subseteq V} |\mu(V') - \nu(V')|`.
3. The exact identity (`\label{eq:TVE}`, Appendix A):
   `‖\mu - \nu‖_{QTV} = \frac{1}{2}(\sum_{u \in V} |\mu(u) - \nu(u)|
   + |\mathcal{E}_\mu - \mathcal{E}_\nu|)`.

## Main declarations

- `Papers.arxiv_2210_08420.comfortability`: total vertex weight `\mathcal{E}_\mu`.
- `Papers.arxiv_2210_08420.quantumTotalVar`: quantum total variance `‖\mu - \nu‖_{QTV}`.
- `Papers.arxiv_2210_08420.quantumTotalVar_eq`: Appendix A identity expressing
  `‖\mu - \nu‖_{QTV}` in terms of `\sum_{u \in V} |\mu(u) - \nu(u)|` and
  `|\mathcal{E}_\mu - \mathcal{E}_\nu|`.
- `Papers.arxiv_2210_08420.quantumTotalVar_eq_of_le`: simplified formula when `μ ≤ ν`
  pointwise.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

section

variable {V : Type*} [Fintype V]

/-- Comfortability `\mathcal{E}_\mu = \sum_{u \in V} \mu(u)` of a vertex weight function
`\mu : V → ℝ`. -/
def comfortability (μ : V → ℝ) : ℝ :=
  ∑ u : V, μ u

theorem comfortability_def (μ : V → ℝ) : comfortability μ = ∑ u : V, μ u :=
  rfl

@[simp]
theorem comfortability_zero : comfortability (fun _ : V ↦ (0 : ℝ)) = 0 := by
  simp [comfortability]

/-- Quantum total variance `‖μ - ν‖_{QTV} = max_{V' ⊆ V} |μ(V') - ν(V')|` between two
vertex weight functions on a finite vertex set `V`. -/
def quantumTotalVar (μ ν : V → ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun S : Finset V ↦ |∑ u ∈ S, μ u - ∑ u ∈ S, ν u|)

/-- Every subset discrepancy `|μ(S) - ν(S)|` is bounded above by `‖μ - ν‖_{QTV}`. -/
theorem abs_sum_sub_sum_le_quantumTotalVar (μ ν : V → ℝ) (S : Finset V) :
    |∑ u ∈ S, μ u - ∑ u ∈ S, ν u| ≤ quantumTotalVar μ ν := by
  classical
  exact Finset.le_sup' (fun S : Finset V ↦ |∑ u ∈ S, μ u - ∑ u ∈ S, ν u|) (Finset.mem_univ S)

@[simp]
theorem quantumTotalVar_self (μ : V → ℝ) : quantumTotalVar μ μ = 0 := by
  classical
  simp only [quantumTotalVar]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun S _ ↦ by simp
  · exact Finset.le_sup'_of_le
      (fun S : Finset V ↦ |∑ u ∈ S, μ u - ∑ u ∈ S, μ u|) (Finset.mem_univ ∅) (by simp)

theorem quantumTotalVar_nonneg (μ ν : V → ℝ) : 0 ≤ quantumTotalVar μ ν := by
  simpa using abs_sum_sub_sum_le_quantumTotalVar μ ν ∅

theorem quantumTotalVar_comm (μ ν : V → ℝ) :
    quantumTotalVar μ ν = quantumTotalVar ν μ := by
  simp only [quantumTotalVar, abs_sub_comm]

/-- Exact Appendix A identity:
`‖μ - ν‖_{QTV} = (1 / 2) * (∑ u, |μ u - ν u| + |comfortability μ - comfortability ν|)`. -/
theorem quantumTotalVar_eq (μ ν : V → ℝ) :
    quantumTotalVar μ ν =
      (1 / 2 : ℝ) * (∑ u : V, |μ u - ν u| + |comfortability μ - comfortability ν|) := by
  classical
  let B : Finset V := Finset.univ.filter (fun u ↦ ν u < μ u)
  let Bc : Finset V := Finset.univ.filter (fun u ↦ ¬(ν u < μ u))
  have hdisj : Disjoint B Bc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : B ∪ Bc = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hB_nonneg : ∀ u ∈ B, 0 ≤ μ u - ν u := fun u hu ↦ by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    linarith
  have hBc_nonpos : ∀ u ∈ Bc, μ u - ν u ≤ 0 := fun u hu ↦ by
    simp only [Bc, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
    linarith
  have hsplit_sum (f : V → ℝ) : ∑ u : V, f u = ∑ u ∈ B, f u + ∑ u ∈ Bc, f u := by
    rw [← Finset.sum_union hdisj, hunion]
  have habs_total :
      ∑ u : V, |μ u - ν u| =
        (∑ u ∈ B, μ u - ∑ u ∈ B, ν u) + (∑ u ∈ Bc, ν u - ∑ u ∈ Bc, μ u) := by
    rw [hsplit_sum (fun u ↦ |μ u - ν u|)]
    have h1 : ∑ u ∈ B, |μ u - ν u| = ∑ u ∈ B, μ u - ∑ u ∈ B, ν u := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u hu ↦ abs_of_nonneg (hB_nonneg u hu)
    have h2 : ∑ u ∈ Bc, |μ u - ν u| = ∑ u ∈ Bc, ν u - ∑ u ∈ Bc, μ u := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [abs_of_nonpos (hBc_nonpos u hu), neg_sub]
    rw [h1, h2]
  have hcomf_diff :
      comfortability μ - comfortability ν =
        (∑ u ∈ B, μ u - ∑ u ∈ B, ν u) - (∑ u ∈ Bc, ν u - ∑ u ∈ Bc, μ u) := by
    simp only [comfortability_def, hsplit_sum μ, hsplit_sum ν]
    ring
  set p : ℝ := ∑ u ∈ B, μ u - ∑ u ∈ B, ν u
  set q : ℝ := ∑ u ∈ Bc, ν u - ∑ u ∈ Bc, μ u
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg hB_nonneg
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun u hu ↦ sub_nonneg.mpr (sub_nonpos.mp (hBc_nonpos u hu))
  have hrhs :
      (1 / 2 : ℝ) * (∑ u : V, |μ u - ν u| + |comfortability μ - comfortability ν|) =
        max p q := by
    rw [habs_total, hcomf_diff]
    rcases le_total p q with hpq | hqp
    · rw [abs_of_nonpos (sub_nonpos.mpr hpq), max_eq_right hpq]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hqp), max_eq_left hqp]
      ring
  rw [hrhs]
  apply le_antisymm
  · simp only [quantumTotalVar]
    refine Finset.sup'_le _ _ fun S _ ↦ ?_
    have hS_split :
        ∑ u ∈ S, (μ u - ν u) =
          ∑ u ∈ S ∩ B, (μ u - ν u) + ∑ u ∈ S ∩ Bc, (μ u - ν u) := by
      rw [← Finset.sum_union (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj))]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      have hu : u ∈ B ∨ u ∈ Bc := by
        simp [← Finset.mem_union, hunion]
      aesop
    have hupper : ∑ u ∈ S, μ u - ∑ u ∈ S, ν u ≤ p := by
      rw [← Finset.sum_sub_distrib, hS_split]
      have hSB : ∑ u ∈ S ∩ B, (μ u - ν u) ≤ ∑ u ∈ B, (μ u - ν u) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun u hu _ ↦ hB_nonneg u hu
      have hSBc : ∑ u ∈ S ∩ Bc, (μ u - ν u) ≤ 0 :=
        Finset.sum_nonpos fun u hu ↦ hBc_nonpos u (Finset.inter_subset_right hu)
      dsimp [p]
      rw [← Finset.sum_sub_distrib]
      linarith
    have hlower : -(∑ u ∈ S, μ u - ∑ u ∈ S, ν u) ≤ q := by
      rw [← Finset.sum_sub_distrib, hS_split, neg_add]
      have hSB : -(∑ u ∈ S ∩ B, (μ u - ν u)) ≤ 0 :=
        neg_nonpos.mpr (Finset.sum_nonneg fun u hu ↦ hB_nonneg u (Finset.inter_subset_right hu))
      have hSBc : ∑ u ∈ S ∩ Bc, (ν u - μ u) ≤ ∑ u ∈ Bc, (ν u - μ u) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun u hu _ ↦ sub_nonneg.mpr (sub_nonpos.mp (hBc_nonpos u hu))
      have hrewrite : -(∑ u ∈ S ∩ Bc, (μ u - ν u)) = ∑ u ∈ S ∩ Bc, (ν u - μ u) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ neg_sub (μ u) (ν u)
      dsimp [q]
      rw [hrewrite, ← Finset.sum_sub_distrib]
      linarith
    exact abs_le.mpr ⟨by linarith [le_max_right p q], hupper.trans (le_max_left p q)⟩
  · refine max_le ?_ ?_
    · calc p = |p| := (abs_of_nonneg hp_nonneg).symm
        _ ≤ quantumTotalVar μ ν := abs_sum_sub_sum_le_quantumTotalVar μ ν B
    · have hqabs : q = |-q| := by rw [abs_neg, abs_of_nonneg hq_nonneg]
      calc q = |-q| := hqabs
        _ = |∑ u ∈ Bc, μ u - ∑ u ∈ Bc, ν u| := by simp [q]
        _ ≤ quantumTotalVar μ ν := abs_sum_sub_sum_le_quantumTotalVar μ ν Bc

/-- When `μ u ≤ ν u` for every `u ∈ V`, `‖μ - ν‖_{QTV} = ∑ u, (ν u - μ u)`. -/
theorem quantumTotalVar_eq_of_le {μ ν : V → ℝ} (h : ∀ u : V, μ u ≤ ν u) :
    quantumTotalVar μ ν = ∑ u : V, (ν u - μ u) := by
  rw [quantumTotalVar_eq]
  have h1 : ∑ u : V, |μ u - ν u| = ∑ u : V, (ν u - μ u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h u))]
  have h2 : |comfortability μ - comfortability ν| = ∑ u : V, (ν u - μ u) := by
    rw [abs_sub_comm, comfortability_def, comfortability_def, ← Finset.sum_sub_distrib,
      abs_of_nonneg (Finset.sum_nonneg fun u _ ↦ sub_nonneg.mpr (h u))]
  rw [h1, h2]
  ring

end

end Papers.arxiv_2210_08420
