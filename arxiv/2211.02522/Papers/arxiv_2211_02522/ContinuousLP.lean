module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02522.ContinuousLPOps

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Linear Programming Optimal Solutions and Counterexamples

This module formalizes `Theorem 5.2` of `arXiv:2211.02522v1` under standard Lean axioms, together
with genuine-carrier counterexamples documenting the statement discrepancies in Section 5 and a
nontrivial witness.

## Main declarations

- `Papers.arxiv_2211_02522.continuousLP_eq_of_interior_dual_i`,
  `Papers.arxiv_2211_02522.continuousLP_eq_of_interior_primal_ii`: strict-recession linear system
  solvability in $L^\infty([0, T])$ under minimum attainment and $L^\infty$-norm interior
  feasibility.
- `Papers.arxiv_2211_02522.continuousLP_repaired_strong_duality_i`,
  `Papers.arxiv_2211_02522.continuousLP_repaired_strong_duality_ii`,
  `Papers.arxiv_2211_02522.continuousLP_repaired_strong_duality`: strong duality and linear
  operator equation attainment under branch `(i)`, branch `(ii)`, and joint `(i) ∧ (ii)`.
- `Papers.arxiv_2211_02522.continuousLP_errata_untransposed_adjoint`,
  `Papers.arxiv_2211_02522.continuousLP_errata_branch_i_not_dual_eq`,
  `Papers.arxiv_2211_02522.continuousLP_errata_branch_ii_not_primal_eq`,
  `Papers.arxiv_2211_02522.continuousLP_repaired_strong_duality_i_witness`: counterexamples to
  the untransposed Volterra dual kernel and one-sided simultaneous equality claims, plus a
  nontrivial witness (`B ≠ 0`).

## Source correspondence

- Repaired `Theorem 5.2` and Fubini adjoint note (`arXiv:2211.02522v1`, `main.tex` lines 496–515):
  `continuousLP_eq_of_interior_dual_i`, `continuousLP_eq_of_interior_primal_ii`,
  `continuousLP_repaired_strong_duality_i`, `continuousLP_repaired_strong_duality_ii`,
  `continuousLP_repaired_strong_duality`, `continuousLP_errata_untransposed_adjoint`,
  `continuousLP_errata_branch_i_not_dual_eq`, `continuousLP_errata_branch_ii_not_primal_eq`,
  `continuousLP_repaired_strong_duality_i_witness`.

## Formalization Notes

- Using the untransposed kernel $K(s, t)$ in `(D^*)`, the kernel support convention
  "$K(s, t) = 0$ for $s > t$", and the displayed adjoint formula (`main.tex` lines 468, 474, 496,
  500, 510) violates $\langle A x, y \rangle = \langle x, A^T y \rangle$ even for bounded
  measurable nonnegative $B = 0$, $K(s, t) = \mathbf{1}_{s \le t}$ (satisfying $K(s, t) = 0$ for
  $s > t$), and $x = y = 1$ on $[0, 1]$ (`continuousLP_errata_untransposed_adjoint`).
- In `Theorem 5.2` (`main.tex` lines 506–514), branch `(i)` ($B \le 0, K \ge 0, b \in T^*$) yields
  strong duality and an optimal solution to $A x^* = b$ (`continuousLP_repaired_strong_duality_i`),
  but does not imply solvability of $A^T y^* = c$ (`continuousLP_errata_branch_i_not_dual_eq`);
  dually, branch `(ii)` ($B \ge 0, K \le 0, -c \in S^*$) yields strong duality and an optimal
  solution to $A^T y^* = c$ (`continuousLP_repaired_strong_duality_ii`), but does not imply
  solvability of $A x^* = b$ (`continuousLP_errata_branch_ii_not_primal_eq`). Both operator
  equations hold jointly when `(i)` and `(ii)` both hold (`continuousLP_repaired_strong_duality`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2211_02522

section RepairedTheorem52

private lemma continuousLPPrimalOp_nonpos_of_cone {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (hB_le : ∀ t ∈ Set.Icc 0 T, ∀ i j, B t i j ≤ 0)
    (hK_ge : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    {x : LInfVec m T} (hx : x ∈ nonnegLInfCone m T) :
    -continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x ∈ nonnegLInfCone n T := by
  intro j
  have hx_all : ∀ᵐ t ∂(intervalMeasure T), ∀ i, 0 ≤ (x i : ℝ → ℝ) t := ae_all_iff.mpr hx
  have hint_nn : ∀ᵐ t ∂(intervalMeasure T),
      0 ≤ ∫ s, (if t ≤ s then
        ∑ i : Fin m, (x i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hx_all] with s hs hxs
    simp only [Pi.zero_apply]
    split_ifs
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxs i) (hK_ge s hs t ht i j)
    · exact le_rfl
  filter_upwards [Lp.coeFn_neg (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x j),
    continuousLPPrimalOp_ae B K hB_meas hB_bdd hK_meas hK_bdd x j,
    ae_restrict_mem measurableSet_Icc, hx_all, hint_nn] with t hneg hop ht hxt hint
  simp only [Pi.neg_apply, Pi.zero_apply] at hneg ⊢
  rw [hneg, hop]
  have hsum_le : ∑ i : Fin m, (x i : ℝ → ℝ) t * B t i j ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hxt i) (hB_le t ht i j)
  linarith

private lemma continuousLPDualOp_nonneg_of_cone {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (hB_ge : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_le : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, K s t i j ≤ 0)
    {y : LInfVec n T} (hy : y ∈ nonnegLInfCone n T) :
    continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y ∈ nonnegLInfCone m T := by
  intro i
  have hy_all : ∀ᵐ t ∂(intervalMeasure T), ∀ j, 0 ≤ (y j : ℝ → ℝ) t := ae_all_iff.mpr hy
  have hint_np : ∀ᵐ t ∂(intervalMeasure T),
      (∫ s, (if s ≤ t then
        ∑ j : Fin n, K t s i j * (y j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)) ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hy_all] with s hs hys
    simp only [Pi.zero_apply]
    split_ifs
    · exact Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hK_le t ht s hs i j) (hys j)
    · exact le_rfl
  filter_upwards [continuousLPDualOp_ae B K hB_meas hB_bdd hK_meas hK_bdd y i,
    ae_restrict_mem measurableSet_Icc, hy_all, hint_np] with t hop ht hyt hint
  simp only [Pi.zero_apply]
  rw [hop]
  have hsum_ge : 0 ≤ ∑ j : Fin n, B t i j * (y j : ℝ → ℝ) t :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_ge t ht i j) (hyt j)
  linarith

private lemma eq_zero_of_mem_and_neg_mem_nonnegLInfCone {m : ℕ} {T : ℝ} {z : LInfVec m T}
    (hz1 : z ∈ nonnegLInfCone m T) (hz2 : -z ∈ nonnegLInfCone m T) : z = 0 := by
  funext i
  refine Lp.ext ?_
  filter_upwards [hz1 i, hz2 i, Lp.coeFn_neg (z i), Lp.coeFn_zero ℝ ⊤ (intervalMeasure T)] with
      t h1 h2 hneg h0
  change (z i : ℝ → ℝ) t = ((0 : LInfSpace T) : ℝ → ℝ) t
  simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 hneg h0
  linarith

/-- Under `B ≤ 0`, `K ≥ 0`, `b ∈ posDualCone (continuousBilin n T) (nonnegLInfCone n T)`, minimum
attainment of `continuousBilin n T` on the primal shifted cone image, $L^\infty$-interior dual
feasibility, and `dualVal < ⊤`, there exists a primal feasible `x_star` solving
`continuousLPPrimalOp B K ... x_star = b`. -/
theorem continuousLP_eq_of_interior_dual_i {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (b : LInfVec n T) (c : LInfVec m T)
    (hB_le : ∀ t ∈ Set.Icc 0 T, ∀ i j, B t i j ≤ 0)
    (hK_ge : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hb : b ∈ posDualCone (continuousBilin n T) (nonnegLInfCone n T : Set (LInfVec n T)))
    (hF3 : AttainsMinBilinOn (continuousBilin n T)
      (coneImageShift (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd)
        (nonnegLInfCone m T : Set (LInfVec m T)) b))
    (hy_int : (dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin m T)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c ∩
      interior (nonnegLInfCone n T : Set (LInfVec n T))).Nonempty)
    (hfin : dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c < ⊤) :
    ∃ x_star ∈ primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin n T) (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b,
      continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x_star = b := by
  obtain ⟨y_hat, hy_feas, hy_i⟩ := hy_int
  have hnegA : -continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y_hat ∈
      posDualCone (continuousBilin m T) (nonnegLInfCone m T : Set (LInfVec m T)) := by
    rw [mem_posDualCone_nonnegLInfCone_iff]
    intro i
    have hy_all : ∀ᵐ t ∂(intervalMeasure T), ∀ j, 0 ≤ (y_hat j : ℝ → ℝ) t :=
      ae_all_iff.mpr hy_feas.1
    have hint_nn : ∀ᵐ t ∂(intervalMeasure T),
        0 ≤ ∫ s, (if s ≤ t then
          ∑ j : Fin n, K t s i j * (y_hat j : ℝ → ℝ) s else 0) ∂(intervalMeasure T) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hy_all] with s hs hys
      simp only [Pi.zero_apply]
      split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK_ge t ht s hs i j) (hys j)
      · exact le_rfl
    filter_upwards [Lp.coeFn_neg (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y_hat i),
      continuousLPDualOp_ae B K hB_meas hB_bdd hK_meas hK_bdd y_hat i,
      ae_restrict_mem measurableSet_Icc, hy_all, hint_nn] with t hneg hop ht hyt hint
    simp only [Pi.neg_apply, Pi.zero_apply] at hneg ⊢
    rw [hneg, hop]
    have hsum_le : ∑ j : Fin n, B t i j * (y_hat j : ℝ → ℝ) t ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hB_le t ht i j) (hyt j)
    linarith
  have hy_rec : y_hat ∈ strictRecessionDualSet (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c :=
    mem_strictRecessionDualSet_iff.mpr ⟨hy_i, hy_feas.2, hnegA⟩
  exact exists_primal_eq_of_strictRecessionDual_of_mem_posDualCone
    (continuousBilin_isSymm m T) (continuousBilin_isSymm n T)
    (continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd) hb
    (continuousLP_F2 n T _) hF3 ⟨y_hat, hy_rec⟩ hfin

/-- Under `B ≥ 0`, `K ≤ 0`, `-c ∈ posDualCone (continuousBilin m T) (nonnegLInfCone m T)`, minimum
attainment of `continuousBilin m T` on the dual shifted cone image, $L^\infty$-interior primal
feasibility, and `⊥ < primalVal`, there exists a dual feasible `y_star` solving
`continuousLPDualOp B K ... y_star = c`. -/
theorem continuousLP_eq_of_interior_primal_ii {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (b : LInfVec n T) (c : LInfVec m T)
    (hB_ge : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_le : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, K s t i j ≤ 0)
    (hc : -c ∈ posDualCone (continuousBilin m T) (nonnegLInfCone m T : Set (LInfVec m T)))
    (hF3 : AttainsMinBilinOn (continuousBilin m T)
      (coneImageShift (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd)
        (nonnegLInfCone n T : Set (LInfVec n T)) c))
    (hx_int : (primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b ∩
      interior (nonnegLInfCone m T : Set (LInfVec m T))).Nonempty)
    (hfin : (⊥ : EReal) < primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c) :
    ∃ y_star ∈ dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c,
      continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y_star = c := by
  obtain ⟨x_hat, hx_feas, hx_i⟩ := hx_int
  have hposA : continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x_hat ∈
      posDualCone (continuousBilin n T) (nonnegLInfCone n T : Set (LInfVec n T)) := by
    rw [mem_posDualCone_nonnegLInfCone_iff]
    intro j
    have hx_all : ∀ᵐ t ∂(intervalMeasure T), ∀ i, 0 ≤ (x_hat i : ℝ → ℝ) t :=
      ae_all_iff.mpr hx_feas.1
    have hint_np : ∀ᵐ t ∂(intervalMeasure T),
        (∫ s, (if t ≤ s then
          ∑ i : Fin m, (x_hat i : ℝ → ℝ) s * K s t i j else 0) ∂(intervalMeasure T)) ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine integral_nonpos_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hx_all] with s hs hxs
      simp only [Pi.zero_apply]
      split_ifs
      · exact Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hxs i) (hK_le s hs t ht i j)
      · exact le_rfl
    filter_upwards [continuousLPPrimalOp_ae B K hB_meas hB_bdd hK_meas hK_bdd x_hat j,
      ae_restrict_mem measurableSet_Icc, hx_all, hint_np] with t hop ht hxt hint
    simp only [Pi.zero_apply]
    rw [hop]
    have hsum_ge : 0 ≤ ∑ i : Fin m, (x_hat i : ℝ → ℝ) t * B t i j :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxt i) (hB_ge t ht i j)
    linarith
  have hx_rec : x_hat ∈ strictRecessionPrimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c :=
    mem_strictRecessionPrimalSet_iff.mpr ⟨hx_i, hx_feas.2, hposA⟩
  exact exists_dual_eq_of_strictRecessionPrimal_of_neg_mem_posDualCone
    (continuousBilin_isSymm m T) (continuousBilin_isSymm n T)
    (continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd) hc
    (continuousLP_F2 m T _) hF3 ⟨x_hat, hx_rec⟩ hfin

/-- Strong duality and primal equation attainment for continuous linear programs when `B ≤ 0`,
`K ≥ 0`, `b ∈ posDualCone (continuousBilin n T) (nonnegLInfCone n T)`, and both the primal and dual
problems are feasible: `primalVal = dualVal`, there exists a primal optimal `x_star` with
`continuousLPPrimalOp B K ... x_star = b`, and `dualOptimalSet` is nonempty. -/
theorem continuousLP_repaired_strong_duality_i {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (b : LInfVec n T) (c : LInfVec m T)
    (hB_le : ∀ t ∈ Set.Icc 0 T, ∀ i j, B t i j ≤ 0)
    (hK_ge : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hb : b ∈ posDualCone (continuousBilin n T) (nonnegLInfCone n T : Set (LInfVec n T)))
    (hP_feas : (primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b).Nonempty)
    (hD_feas : (dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin m T)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c).Nonempty) :
    primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c ∧
      (∃ x_star ∈ primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c,
        continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x_star = b) ∧
      (dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c).Nonempty := by
  let A := continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd
  let A_adj := continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd
  obtain ⟨x₀, hx₀⟩ := hP_feas
  obtain ⟨y₀, hy₀⟩ := hD_feas
  have hb_cone : b ∈ nonnegLInfCone n T :=
    mem_nonnegLInfCone_iff.mpr (mem_posDualCone_nonnegLInfCone_iff.mp hb)
  have hAx0_np : -A x₀ ∈ nonnegLInfCone n T :=
    continuousLPPrimalOp_nonpos_of_cone B K hB_meas hB_bdd hK_meas hK_bdd hB_le hK_ge hx₀.1
  have hAx0_sub : A x₀ - b ∈ nonnegLInfCone n T :=
    mem_nonnegLInfCone_iff.mpr (mem_posDualCone_nonnegLInfCone_iff.mp hx₀.2)
  have hnegb_cone : -b ∈ nonnegLInfCone n T := by
    have heq : -b = (A x₀ - b) + (-A x₀) := by abel
    rw [heq]
    exact (nonnegLInfCone n T).add_mem hAx0_sub hAx0_np
  have hb0 : b = 0 := eq_zero_of_mem_and_neg_mem_nonnegLInfCone hb_cone hnegb_cone
  have h0_feas : (0 : LInfVec m T) ∈ primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin n T) A b := ⟨(nonnegLInfCone m T).zero_mem, by simp [hb0]⟩
  have hAx_zero : ∀ x ∈ primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin n T) A b, A x = 0 := fun x hx ↦ by
    have h1 : A x ∈ nonnegLInfCone n T := by
      simpa [hb0] using mem_nonnegLInfCone_iff.mpr (mem_posDualCone_nonnegLInfCone_iff.mp hx.2)
    have h2 : -A x ∈ nonnegLInfCone n T :=
      continuousLPPrimalOp_nonpos_of_cone B K hB_meas hB_bdd hK_meas hK_bdd hB_le hK_ge hx.1
    exact eq_zero_of_mem_and_neg_mem_nonnegLInfCone h1 h2
  have hx_opt : (0 : LInfVec m T) ∈ primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A b c := by
    refine ⟨h0_feas, fun x' hx' ↦ ?_⟩
    rw [LinearMap.BilinForm.zero_right]
    have h1 : 0 ≤ continuousBilin m T (-A_adj y₀ + c) x' := hy₀.2 x' hx'.1
    have hadj : continuousBilin m T (A_adj y₀) x' = 0 := by
      rw [(continuousBilin_isSymm m T).eq,
        ← continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd, hAx_zero x' hx',
        LinearMap.BilinForm.zero_left]
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.neg_left, hadj, neg_zero, zero_add] at h1
    exact h1
  have hy_opt : y₀ ∈ dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A_adj b c :=
    ⟨hy₀, fun y' _ ↦ by rw [hb0, LinearMap.BilinForm.zero_right, LinearMap.BilinForm.zero_right]⟩
  have hval : primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A b c =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A_adj b c := by
    rw [primalVal_eq_of_mem_primalOptimalSet (continuousBilin_isSymm m T)
        (continuousBilin_isSymm n T) hx_opt,
      dualVal_eq_of_mem_dualOptimalSet (continuousBilin_isSymm m T)
        (continuousBilin_isSymm n T) hy_opt,
      hb0, LinearMap.BilinForm.zero_right, LinearMap.BilinForm.zero_right]
  exact ⟨hval, ⟨0, hx_opt, by rw [map_zero, hb0]⟩, ⟨y₀, hy_opt⟩⟩

/-- Strong duality and dual equation attainment for continuous linear programs when `B ≥ 0`,
`K ≤ 0`, `-c ∈ posDualCone (continuousBilin m T) (nonnegLInfCone m T)`, and both the primal and
dual problems are feasible: `primalVal = dualVal`, `primalOptimalSet` is nonempty, and there exists
a dual optimal `y_star` with `continuousLPDualOp B K ... y_star = c`. -/
theorem continuousLP_repaired_strong_duality_ii {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (b : LInfVec n T) (c : LInfVec m T)
    (hB_ge : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_le : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, K s t i j ≤ 0)
    (hc : -c ∈ posDualCone (continuousBilin m T) (nonnegLInfCone m T : Set (LInfVec m T)))
    (hP_feas : (primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b).Nonempty)
    (hD_feas : (dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin m T)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c).Nonempty) :
    primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c ∧
      (primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c).Nonempty ∧
      (∃ y_star ∈ dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c,
        continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y_star = c) := by
  let A := continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd
  let A_adj := continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd
  obtain ⟨x₀, hx₀⟩ := hP_feas
  obtain ⟨y₀, hy₀⟩ := hD_feas
  have hnegc_cone : -c ∈ nonnegLInfCone m T :=
    mem_nonnegLInfCone_iff.mpr (mem_posDualCone_nonnegLInfCone_iff.mp hc)
  have hAy0_nn : A_adj y₀ ∈ nonnegLInfCone m T :=
    continuousLPDualOp_nonneg_of_cone B K hB_meas hB_bdd hK_meas hK_bdd hB_ge hK_le hy₀.1
  have hAy0_sub : -A_adj y₀ + c ∈ nonnegLInfCone m T :=
    mem_nonnegLInfCone_iff.mpr (mem_posDualCone_nonnegLInfCone_iff.mp hy₀.2)
  have hc_cone : c ∈ nonnegLInfCone m T := by
    have heq : c = (-A_adj y₀ + c) + A_adj y₀ := by abel
    rw [heq]
    exact (nonnegLInfCone m T).add_mem hAy0_sub hAy0_nn
  have hc0 : c = 0 := by
    have hnc : -(-c) ∈ nonnegLInfCone m T := by simpa using hc_cone
    exact neg_eq_zero.mp (eq_zero_of_mem_and_neg_mem_nonnegLInfCone hnegc_cone hnc)
  have h0_feas : (0 : LInfVec n T) ∈ dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) A_adj c := ⟨(nonnegLInfCone n T).zero_mem, by simp [hc0]⟩
  have hAy_zero : ∀ y ∈ dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) A_adj c, A_adj y = 0 := fun y hy ↦ by
    have h1 : A_adj y ∈ nonnegLInfCone m T :=
      continuousLPDualOp_nonneg_of_cone B K hB_meas hB_bdd hK_meas hK_bdd hB_ge hK_le hy.1
    have h2 : -A_adj y ∈ nonnegLInfCone m T := by
      simpa [hc0] using mem_nonnegLInfCone_iff.mpr (mem_posDualCone_nonnegLInfCone_iff.mp hy.2)
    exact eq_zero_of_mem_and_neg_mem_nonnegLInfCone h1 h2
  have hy_opt : (0 : LInfVec n T) ∈ dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A_adj b c := by
    refine ⟨h0_feas, fun y' hy' ↦ ?_⟩
    rw [LinearMap.BilinForm.zero_left]
    have h1 : 0 ≤ continuousBilin n T (A x₀ - b) y' := hx₀.2 y' hy'.1
    have hadj : continuousBilin n T (A x₀) y' = 0 := by
      rw [continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd, hAy_zero y' hy',
        LinearMap.BilinForm.zero_right]
    rw [LinearMap.BilinForm.sub_left, hadj, zero_sub, (continuousBilin_isSymm n T).eq b y'] at h1
    linarith
  have hx_opt : x₀ ∈ primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A b c :=
    ⟨hx₀, fun x' _ ↦ by rw [hc0, LinearMap.BilinForm.zero_left, LinearMap.BilinForm.zero_left]⟩
  have hval : primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A b c =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A_adj b c := by
    rw [primalVal_eq_of_mem_primalOptimalSet (continuousBilin_isSymm m T)
        (continuousBilin_isSymm n T) hx_opt,
      dualVal_eq_of_mem_dualOptimalSet (continuousBilin_isSymm m T)
        (continuousBilin_isSymm n T) hy_opt,
      hc0, LinearMap.BilinForm.zero_left, LinearMap.BilinForm.zero_left]
  exact ⟨hval, ⟨x₀, hx_opt⟩, ⟨0, hy_opt, by rw [map_zero, hc0]⟩⟩

/-- Strong duality and simultaneous primal and dual operator equation attainment when both sets of
sign hypotheses hold (`B ≤ 0`, `B ≥ 0`, `K ≥ 0`, `K ≤ 0`, `b ∈ T^*`, `-c ∈ S^*`) and both problems
are feasible. -/
theorem continuousLP_repaired_strong_duality {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (b : LInfVec n T) (c : LInfVec m T)
    (hB_le : ∀ t ∈ Set.Icc 0 T, ∀ i j, B t i j ≤ 0)
    (hK_ge : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hb : b ∈ posDualCone (continuousBilin n T) (nonnegLInfCone n T : Set (LInfVec n T)))
    (hB_ge : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_le : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, K s t i j ≤ 0)
    (hc : -c ∈ posDualCone (continuousBilin m T) (nonnegLInfCone m T : Set (LInfVec m T)))
    (hP_feas : (primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b).Nonempty)
    (hD_feas : (dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin m T)
      (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c).Nonempty) :
    primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c ∧
      ∃ x_star ∈ primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b c,
      ∃ y_star ∈ dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) b c,
        continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x_star = b ∧
        continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y_star = c := by
  obtain ⟨hval, ⟨x_star, hx_opt, hAx⟩, _⟩ :=
    continuousLP_repaired_strong_duality_i B K hB_meas hB_bdd hK_meas hK_bdd b c
      hB_le hK_ge hb hP_feas hD_feas
  obtain ⟨_, _, y_star, hy_opt, hAy⟩ :=
    continuousLP_repaired_strong_duality_ii B K hB_meas hB_bdd hK_meas hK_bdd b c
      hB_ge hK_le hc hP_feas hD_feas
  exact ⟨hval, x_star, hx_opt, y_star, hy_opt, hAx, hAy⟩

end RepairedTheorem52

section Section5ErrataAndWitnesses

private lemma integral_Icc_0_1_id :
    (∫ t in Set.Icc (0 : ℝ) 1, t) = 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 * (1 / 2)) t t :=
    fun t _ ↦ by convert (hasDerivAt_pow 2 t).mul_const (1 / 2 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- Counterexample showing that using the untransposed kernel `K s t` instead of `K t s` in the
Volterra dual integral and kernel support convention (`main.tex` lines 468, 474, 496, 500, 510)
violates the Fubini adjoint identity even for bounded measurable `B = 0`,
`K s t = if s ≤ t then 1 else 0` (satisfying `K s t = 0` for `s > t` and `0 ≤ K s t ≤ 1`), and
`x = y = 1` in `nonnegLInfCone 1 1` on `[0, 1]`, giving `0 ≠ -(1 / 2)`. -/
theorem continuousLP_errata_untransposed_adjoint :
    ∃ (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1))
      (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B)
      (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
        ((intervalMeasure 1).prod (intervalMeasure 1)))
      (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K)
      (x y : LInfVec 1 1),
      (∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ B t i j) ∧
      (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ K s t i j) ∧
      (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, t < s → K s t = 0) ∧
      x ∈ nonnegLInfCone 1 1 ∧
      y ∈ nonnegLInfCone 1 1 ∧
      continuousBilin 1 1 (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x) y ≠
        ∑ i : Fin 1, ∫ t, (x i : ℝ → ℝ) t *
          ((∑ j : Fin 1, B t i j * (y j : ℝ → ℝ) t) -
            ∫ s, (if s ≤ t then ∑ j : Fin 1, K s t i j * (y j : ℝ → ℝ) s else 0)
              ∂(intervalMeasure 1)) ∂(intervalMeasure 1) := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s t _ _ ↦ if s ≤ t then 1 else 0
  have hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B :=
    ⟨0, fun _ _ _ _ ↦ by norm_num [B]⟩
  have hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure 1).prod (intervalMeasure 1)) := by
    intro i j
    have heq : (fun p : ℝ × ℝ ↦ K p.1 p.2 i j) =
        {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hp : p.1 ≤ p.2 <;> simp [K, hp]
    rw [heq]
    exact (measurable_const.indicator
      (measurableSet_le measurable_fst measurable_snd)).aestronglyMeasurable
  have hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K :=
    ⟨1, fun s _ t _ _ _ ↦ by dsimp [K]; split_ifs <;> norm_num⟩
  let x : LInfVec 1 1 := lpVecOfBound (fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
    ⟨1, fun _ _ _ ↦ by norm_num⟩
  have hx_ae : (x 0 : ℝ → ℝ) =ᵐ[intervalMeasure 1] fun _ ↦ 1 :=
    lpVecOfBound_ae _ _ _ 0
  have hx_cone : x ∈ nonnegLInfCone 1 1 := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    filter_upwards [hx_ae] with t ht
    simp only [Pi.zero_apply]; linarith
  refine ⟨B, K, hB_meas, hB_bdd, hK_meas, hK_bdd, x, x, fun _ _ _ _ ↦ le_rfl,
    fun s _ t _ _ _ ↦ by dsimp [K]; split_ifs <;> norm_num,
    fun s _ t _ hts ↦ by ext i j; simp [K, not_le.mpr hts], hx_cone, hx_cone, ?_⟩
  have hAx_ae : ∀ᵐ t ∂(intervalMeasure 1),
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x 0 : ℝ → ℝ) t *
        (x 0 : ℝ → ℝ) t = 0 := by
    filter_upwards [continuousLPPrimalOp_ae B K hB_meas hB_bdd hK_meas hK_bdd x 0,
      hx_ae] with t hop hxt
    rw [hop, hxt, mul_one]
    simp only [Fin.sum_univ_one, B, mul_zero, zero_sub, neg_eq_zero]
    have hae : (fun s ↦ if t ≤ s then (x 0 : ℝ → ℝ) s * K s t 0 0 else 0) =ᵐ[
        intervalMeasure 1] fun _ ↦ (0 : ℝ) := by
      have hne_ae : ∀ᵐ s ∂(intervalMeasure 1), s ≠ t :=
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
      filter_upwards [hx_ae, hne_ae] with s hs hne
      by_cases hts : t ≤ s
      · have hlt : t < s := lt_of_le_of_ne hts hne.symm
        simp [hts, hs, K, not_le.mpr hlt]
      · simp [hts]
    rw [integral_congr_ae hae, integral_zero]
  have hLHS : continuousBilin 1 1 (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x) x =
      0 := by
    rw [continuousBilin_apply, Fin.sum_univ_one, integral_congr_ae hAx_ae, integral_zero]
  have hRHS_ae : ∀ᵐ t ∂(intervalMeasure 1), (x 0 : ℝ → ℝ) t *
      ((∑ j : Fin 1, B t 0 j * (x j : ℝ → ℝ) t) -
        ∫ s, (if s ≤ t then ∑ j : Fin 1, K s t 0 j * (x j : ℝ → ℝ) s else 0)
          ∂(intervalMeasure 1)) = -t := by
    filter_upwards [hx_ae, ae_restrict_mem measurableSet_Icc] with t hxt ht
    rw [hxt, one_mul]
    simp only [Fin.sum_univ_one, B, zero_mul, zero_sub]
    have hint : (∫ s, (if s ≤ t then K s t 0 0 * (x 0 : ℝ → ℝ) s else 0)
        ∂(intervalMeasure 1)) = t := by
      have hae : (fun s ↦ if s ≤ t then K s t 0 0 * (x 0 : ℝ → ℝ) s else 0) =ᵐ[
          intervalMeasure 1] (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hx_ae] with s hs
        by_cases hst : s ≤ t
        · simp [hst, hs, K, Set.indicator_of_mem]
        · simp [hst, Set.indicator_of_notMem]
      rw [integral_congr_ae hae, intervalMeasure_def, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 t := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩
      rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        sub_zero, ENNReal.toReal_ofReal ht.1, mul_one]
    rw [hint]
  have hRHS : (∑ i : Fin 1, ∫ t, (x i : ℝ → ℝ) t *
      ((∑ j : Fin 1, B t i j * (x j : ℝ → ℝ) t) -
        ∫ s, (if s ≤ t then ∑ j : Fin 1, K s t i j * (x j : ℝ → ℝ) s else 0)
          ∂(intervalMeasure 1)) ∂(intervalMeasure 1)) = -(1 / 2) := by
    rw [Fin.sum_univ_one, integral_congr_ae hRHS_ae, integral_neg]
    change -(∫ t in Set.Icc (0 : ℝ) 1, t) = -(1 / 2)
    rw [integral_Icc_0_1_id]
  rw [hLHS, hRHS]
  norm_num

private noncomputable def unitLInfVec1 : LInfVec 1 1 :=
  lpVecOfBound (fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
    ⟨1, fun _ _ _ ↦ by norm_num⟩

private lemma unitLInfVec1_ae : (unitLInfVec1 0 : ℝ → ℝ) =ᵐ[intervalMeasure 1] fun _ ↦ 1 :=
  lpVecOfBound_ae _ _ _ 0

private lemma unitLInfVec1_pos (i : Fin 1) :
    ∀ᵐ t ∂(intervalMeasure 1), 0 < (unitLInfVec1 i : ℝ → ℝ) t := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  filter_upwards [unitLInfVec1_ae] with t ht
  linarith

private lemma unitLInfVec1_mem_cone : unitLInfVec1 ∈ nonnegLInfCone 1 1 := fun i ↦ by
  filter_upwards [unitLInfVec1_pos i] with t ht
  exact ht.le

private lemma zeroMatrix1_meas :
    ∀ (_ _ : Fin 1), AEStronglyMeasurable (fun _ : ℝ ↦ (0 : ℝ)) (intervalMeasure 1) :=
  fun _ _ ↦ aestronglyMeasurable_const

private lemma zeroMatrix1_bdd :
    ∃ M_B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (_ _ : Fin 1), |(0 : ℝ)| ≤ M_B :=
  ⟨0, fun _ _ _ _ ↦ by norm_num⟩

private lemma zeroMatrix2_meas :
    ∀ (_ _ : Fin 1), AEStronglyMeasurable (fun _ : ℝ × ℝ ↦ (0 : ℝ))
      ((intervalMeasure 1).prod (intervalMeasure 1)) :=
  fun _ _ ↦ aestronglyMeasurable_const

private lemma zeroMatrix2_bdd :
    ∃ M_K : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (_ _ : Fin 1), |(0 : ℝ)| ≤ M_K :=
  ⟨0, fun _ _ _ _ _ _ ↦ by norm_num⟩

private lemma zeroMatrixPrimalOp_eq_zero (x : LInfVec 1 1) :
    continuousLPPrimalOp (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
      zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd x = 0 := by
  funext j
  refine Lp.ext ?_
  filter_upwards [continuousLPPrimalOp_ae _ _ zeroMatrix1_meas zeroMatrix1_bdd
    zeroMatrix2_meas zeroMatrix2_bdd x j, Lp.coeFn_zero ℝ ⊤ (intervalMeasure 1)] with t hop h0
  change _ = ((0 : LInfSpace 1) : ℝ → ℝ) t
  rw [hop, h0]
  simp

private lemma zeroMatrixDualOp_eq_zero (y : LInfVec 1 1) :
    continuousLPDualOp (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
      zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd y = 0 := by
  funext i
  refine Lp.ext ?_
  filter_upwards [continuousLPDualOp_ae _ _ zeroMatrix1_meas zeroMatrix1_bdd
    zeroMatrix2_meas zeroMatrix2_bdd y i, Lp.coeFn_zero ℝ ⊤ (intervalMeasure 1)] with t hop h0
  change _ = ((0 : LInfSpace 1) : ℝ → ℝ) t
  rw [hop, h0]
  simp

/-- Counterexample showing that `B ≤ 0`, `K ≥ 0`, `b ∈ posDualCone`, strict almost-everywhere
positivity `0 < x_hat` and `0 < y_hat` of primal and dual feasible solutions, and minimum
attainment on both shifted cone images do not imply solvability of `continuousLPDualOp ... y_star =
c` in `nonnegLInfCone 1 1` (`B = 0`, `K = 0`, `b = 0`, `c = 1` on `[0, 1]`). -/
theorem continuousLP_errata_branch_i_not_dual_eq :
    ∃ (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1))
      (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B)
      (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
        ((intervalMeasure 1).prod (intervalMeasure 1)))
      (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K)
      (b c x_hat y_hat : LInfVec 1 1),
      (∀ t ∈ Set.Icc 0 1, ∀ i j, B t i j ≤ 0) ∧
      (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ K s t i j) ∧
      b ∈ posDualCone (continuousBilin 1 1) (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) ∧
      x_hat ∈ primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b ∧
      y_hat ∈ dualFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c ∧
      (∀ i, ∀ᵐ t ∂(intervalMeasure 1), 0 < (x_hat i : ℝ → ℝ) t) ∧
      (∀ i, ∀ᵐ t ∂(intervalMeasure 1), 0 < (y_hat i : ℝ → ℝ) t) ∧
      AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd)
        (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) b) ∧
      AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd)
        (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) c) ∧
      ¬ ∃ y_star ∈ nonnegLInfCone 1 1,
        continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd y_star = c := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ _ ↦ 0
  have hA0 := zeroMatrixPrimalOp_eq_zero
  have hAT0 := zeroMatrixDualOp_eq_zero
  have hu1_P : unitLInfVec1 ∈ primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1)
      (continuousLPPrimalOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      0 := by
    rw [mem_primalFeasible_iff]
    refine ⟨unitLInfVec1_mem_cone, ?_⟩
    rw [hA0, sub_zero]
    exact (posDualCone _ _).zero_mem
  have hu1_D : unitLInfVec1 ∈ dualFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1)
      (continuousLPDualOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      unitLInfVec1 := by
    rw [mem_dualFeasible_iff]
    refine ⟨unitLInfVec1_mem_cone, ?_⟩
    rw [hAT0, neg_zero, zero_add]
    exact mem_posDualCone_nonnegLInfCone_iff.mpr (mem_nonnegLInfCone_iff.mp unitLInfVec1_mem_cone)
  have hF3_P : AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
      (continuousLPPrimalOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) 0) := by
    rw [coneImageShift_def]
    refine ⟨0, ⟨0, (nonnegLInfCone 1 1).zero_mem, ?_⟩, ?_⟩
    · dsimp only; rw [hA0, sub_zero]
    · rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hA0, sub_zero]
  have hF3_D : AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
      (continuousLPDualOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) unitLInfVec1) := by
    rw [coneImageShift_def]
    refine ⟨-unitLInfVec1, ⟨0, (nonnegLInfCone 1 1).zero_mem, ?_⟩, ?_⟩
    · dsimp only; rw [hAT0, zero_sub]
    · rintro _ ⟨y, _, rfl⟩; dsimp only; rw [hAT0, zero_sub]
  refine ⟨B, K, zeroMatrix1_meas, zeroMatrix1_bdd, zeroMatrix2_meas, zeroMatrix2_bdd,
    0, unitLInfVec1, unitLInfVec1, unitLInfVec1,
    fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl,
    (posDualCone (continuousBilin 1 1) _).zero_mem,
    hu1_P, hu1_D, unitLInfVec1_pos, unitLInfVec1_pos, hF3_P, hF3_D, ?_⟩
  rintro ⟨y_star, _, hy⟩
  rw [hAT0] at hy
  have hae : ∀ᵐ t ∂(intervalMeasure 1), False := by
    filter_upwards [unitLInfVec1_ae, Lp.coeFn_zero ℝ ⊤ (intervalMeasure 1)] with t h1 h0
    have h0' : ((0 : LInfSpace 1) : ℝ → ℝ) t = 0 := h0
    have h01 : ((0 : LInfSpace 1) : ℝ → ℝ) t = (unitLInfVec1 0 : ℝ → ℝ) t := by
      have hy0 : (0 : LInfVec 1 1) 0 = unitLInfVec1 0 := congrFun hy 0
      exact congrArg (fun f : LInfSpace 1 ↦ (f : ℝ → ℝ) t) hy0
    linarith
  have hμ0 : intervalMeasure 1 = 0 := by simpa using ae_iff.mp hae
  have hm1 : intervalMeasure 1 (Set.Icc 0 1) = 0 := by rw [hμ0]; rfl
  rw [intervalMeasure_Icc 1] at hm1
  norm_num at hm1

/-- Counterexample showing that `B ≥ 0`, `K ≤ 0`, `-c ∈ posDualCone`, strict almost-everywhere
positivity `0 < x_hat` and `0 < y_hat` of primal and dual feasible solutions, and minimum
attainment on both shifted cone images do not imply solvability of
`continuousLPPrimalOp ... x_star = b` in `nonnegLInfCone 1 1` (`B = 0`, `K = 0`, `b = -1`, `c = 0`
on `[0, 1]`). -/
theorem continuousLP_errata_branch_ii_not_primal_eq :
    ∃ (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1))
      (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B)
      (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
        ((intervalMeasure 1).prod (intervalMeasure 1)))
      (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K)
      (b c x_hat y_hat : LInfVec 1 1),
      (∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ B t i j) ∧
      (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, K s t i j ≤ 0) ∧
      -c ∈ posDualCone (continuousBilin 1 1) (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) ∧
      x_hat ∈ primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b ∧
      y_hat ∈ dualFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c ∧
      (∀ i, ∀ᵐ t ∂(intervalMeasure 1), 0 < (x_hat i : ℝ → ℝ) t) ∧
      (∀ i, ∀ᵐ t ∂(intervalMeasure 1), 0 < (y_hat i : ℝ → ℝ) t) ∧
      AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd)
        (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) b) ∧
      AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd)
        (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) c) ∧
      ¬ ∃ x_star ∈ nonnegLInfCone 1 1,
        continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd x_star = b := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ _ ↦ 0
  have hA0 := zeroMatrixPrimalOp_eq_zero
  have hAT0 := zeroMatrixDualOp_eq_zero
  have hu1_P : unitLInfVec1 ∈ primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1)
      (continuousLPPrimalOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      (-unitLInfVec1) := by
    rw [mem_primalFeasible_iff]
    refine ⟨unitLInfVec1_mem_cone, ?_⟩
    rw [hA0, zero_sub, neg_neg]
    exact mem_posDualCone_nonnegLInfCone_iff.mpr (mem_nonnegLInfCone_iff.mp unitLInfVec1_mem_cone)
  have hu1_D : unitLInfVec1 ∈ dualFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1)
      (continuousBilin 1 1)
      (continuousLPDualOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      0 := by
    rw [mem_dualFeasible_iff]
    refine ⟨unitLInfVec1_mem_cone, ?_⟩
    rw [hAT0, neg_zero, zero_add]
    exact (posDualCone _ _).zero_mem
  have hF3_P : AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
      (continuousLPPrimalOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) (-unitLInfVec1)) := by
    rw [coneImageShift_def]
    refine ⟨unitLInfVec1, ⟨0, (nonnegLInfCone 1 1).zero_mem, ?_⟩, ?_⟩
    · dsimp only; rw [hA0, zero_sub, neg_neg]
    · rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hA0, zero_sub, neg_neg]
  have hF3_D : AttainsMinBilinOn (continuousBilin 1 1) (coneImageShift
      (continuousLPDualOp B K zeroMatrix1_meas zeroMatrix1_bdd zeroMatrix2_meas zeroMatrix2_bdd)
      (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) 0) := by
    rw [coneImageShift_def]
    refine ⟨0, ⟨0, (nonnegLInfCone 1 1).zero_mem, ?_⟩, ?_⟩
    · dsimp only; rw [hAT0, sub_zero]
    · rintro _ ⟨y, _, rfl⟩; dsimp only; rw [hAT0, sub_zero]
  refine ⟨B, K, zeroMatrix1_meas, zeroMatrix1_bdd, zeroMatrix2_meas, zeroMatrix2_bdd,
    -unitLInfVec1, 0, unitLInfVec1, unitLInfVec1,
    fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl,
    by rw [neg_zero]; exact (posDualCone (continuousBilin 1 1) _).zero_mem,
    hu1_P, hu1_D, unitLInfVec1_pos, unitLInfVec1_pos, hF3_P, hF3_D, ?_⟩
  rintro ⟨x_star, _, hx⟩
  rw [hA0] at hx
  have hae : ∀ᵐ t ∂(intervalMeasure 1), False := by
    filter_upwards [unitLInfVec1_ae, Lp.coeFn_neg (unitLInfVec1 0),
      Lp.coeFn_zero ℝ ⊤ (intervalMeasure 1)] with t h1 hneg h0
    have h0' : ((0 : LInfSpace 1) : ℝ → ℝ) t = 0 := h0
    have hneg' : ((-unitLInfVec1 0 : LInfSpace 1) : ℝ → ℝ) t = -(unitLInfVec1 0 : ℝ → ℝ) t := hneg
    have h0n : ((0 : LInfSpace 1) : ℝ → ℝ) t = ((-unitLInfVec1 0 : LInfSpace 1) : ℝ → ℝ) t := by
      have hx0 : (0 : LInfVec 1 1) 0 = (-unitLInfVec1) 0 := congrFun hx 0
      exact congrArg (fun f : LInfSpace 1 ↦ (f : ℝ → ℝ) t) hx0
    linarith
  have hμ0 : intervalMeasure 1 = 0 := by simpa using ae_iff.mp hae
  have hm1 : intervalMeasure 1 (Set.Icc 0 1) = 0 := by rw [hμ0]; rfl
  rw [intervalMeasure_Icc 1] at hm1
  norm_num at hm1

/-- Nontrivial `B ≠ 0` witness satisfying all hypotheses of `continuousLP_repaired_strong_duality_i`
(`B = -1`, `K = 0`, `b = 0`, `c = 1` on `[0, 1]`). -/
theorem continuousLP_repaired_strong_duality_i_witness :
    ∃ (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1))
      (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B)
      (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
        ((intervalMeasure 1).prod (intervalMeasure 1)))
      (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K)
      (b c : LInfVec 1 1),
      B 0 ≠ 0 ∧
      (∀ t ∈ Set.Icc 0 1, ∀ i j, B t i j ≤ 0) ∧
      (∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, 0 ≤ K s t i j) ∧
      b ∈ posDualCone (continuousBilin 1 1) (nonnegLInfCone 1 1 : Set (LInfVec 1 1)) ∧
      (primalFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) b).Nonempty ∧
      (dualFeasible (nonnegLInfCone 1 1) (nonnegLInfCone 1 1) (continuousBilin 1 1)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) c).Nonempty := by
  let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ -1
  let K : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ _ ↦ 0
  have hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure 1) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 1, ∀ i j, |B t i j| ≤ M_B :=
    ⟨1, fun _ _ _ _ ↦ by norm_num [B]⟩
  have hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure 1).prod (intervalMeasure 1)) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1, ∀ i j, |K s t i j| ≤ M_K :=
    ⟨0, fun _ _ _ _ _ _ ↦ by norm_num [K]⟩
  let u1 : LInfVec 1 1 := lpVecOfBound (fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
    ⟨1, fun _ _ _ ↦ by norm_num⟩
  have hu1_ae : (u1 0 : ℝ → ℝ) =ᵐ[intervalMeasure 1] fun _ ↦ 1 := lpVecOfBound_ae _ _ _ 0
  have hu1_cone : u1 ∈ nonnegLInfCone 1 1 := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    filter_upwards [hu1_ae] with t ht
    simp only [Pi.zero_apply]; linarith
  refine ⟨B, K, hB_meas, hB_bdd, hK_meas, hK_bdd, 0, u1, ?_, fun _ _ _ _ ↦ by norm_num [B],
    fun _ _ _ _ _ _ ↦ le_rfl, (posDualCone _ _).zero_mem,
    ⟨0, (nonnegLInfCone 1 1).zero_mem, by simp⟩,
    ⟨u1, hu1_cone, mem_posDualCone_nonnegLInfCone_iff.mpr fun i ↦ ?_⟩⟩
  · intro h0
    have hval := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
    norm_num [B] at hval
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    filter_upwards [
      Lp.coeFn_add (-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd u1 0) (u1 0),
      Lp.coeFn_neg (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd u1 0),
      continuousLPDualOp_ae B K hB_meas hB_bdd hK_meas hK_bdd u1 0, hu1_ae] with
        t hadd hneg hop h1
    change 0 ≤ ((-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd u1 0 + u1 0 :
      LInfSpace 1) : ℝ → ℝ) t
    change ((-continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd u1 0 : LInfSpace 1) :
      ℝ → ℝ) t = _ at hneg
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hop]
    simp only [Fin.sum_univ_one, B, K, neg_one_mul, zero_mul, ite_self, integral_zero, sub_zero]
    linarith

end Section5ErrataAndWitnesses

end Papers.arxiv_2211_02522
