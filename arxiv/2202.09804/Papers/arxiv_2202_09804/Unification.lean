/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Gradient
   Tracking: A Unified Approach to Smooth Distributed Optimization", arXiv:2202.09804v1,
   https://arxiv.org/abs/2202.09804v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09804.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linter.Style

/-!
# Unified Gradient Tracking Framework and Specializations

This module formalizes Section II of Li and Su (`arXiv:2202.09804`):
1. Equivalence between the centralized distributed optimization problem `(P1)` (`globalObj`) and
   the consensus-constrained aggregate problem `(P2)` (`Optimization.networkCost`).
2. Algebraic properties of the Kronecker weight-matrix action $W \otimes I_m$ (`kroneckerAction`).
3. The communication-round reformulation of CTA-UGT (Remark 1).
4. Explicit gradient-tracking reformulations of EXTRA and Exact Diffusion (`extraSeq` and
   `exactDiffusionSeq`).
5. Specializations of CTA-UGT and ATC-UGT recovering all eight distributed algorithms in
   Table 1 (`digingStep`, `extraStep`, `dlmStep`, `alghunaimStep`, `atcTrackingStep`,
   `augDGMStep`, `exactDiffusionStep`, `nidsStep`).

## Main declarations

* `Papers.arxiv_2202_09804.globalObj_eq_inv_mul_networkCost`,
  `Papers.arxiv_2202_09804.hasGradientAt_globalObj`,
  `Papers.arxiv_2202_09804.isMinOn_globalObj_iff_isMinOn_consensus`.
* `Papers.arxiv_2202_09804.kroneckerAction_zero`,
  `Papers.arxiv_2202_09804.kroneckerAction_neg`,
  `Papers.arxiv_2202_09804.kroneckerAction_add`.
* `Papers.arxiv_2202_09804.ctaUGTStep_g_rewrite`,
  `Papers.arxiv_2202_09804.ctaUGTStep_snd_eq_comm_form`.
* `Papers.arxiv_2202_09804.extraSeq`,
  `Papers.arxiv_2202_09804.ctaUGTSeq_fst_eq_extraSeq`.
* `Papers.arxiv_2202_09804.exactDiffusionSeq`,
  `Papers.arxiv_2202_09804.atcUGTSeq_fst_eq_exactDiffusionSeq`.
* `Papers.arxiv_2202_09804.digingStep`, `Papers.arxiv_2202_09804.extraStep`,
  `Papers.arxiv_2202_09804.dlmStep`, `Papers.arxiv_2202_09804.alghunaimStep`,
  `Papers.arxiv_2202_09804.atcTrackingStep`, `Papers.arxiv_2202_09804.augDGMStep`,
  `Papers.arxiv_2202_09804.exactDiffusionStep`, `Papers.arxiv_2202_09804.nidsStep`.

## Source correspondence

* `work8.tex` (`arXiv:2202.09804`), Section II:
  - Problems (P1) and (P2): `globalObj_eq_inv_mul_networkCost`, `hasGradientAt_globalObj`,
    `isMinOn_globalObj_iff_isMinOn_consensus`.
  - CTA-UGT update, Remark 1: `ctaUGTStep_g_rewrite`, `ctaUGTStep_snd_eq_comm_form`.
  - Section II (EXTRA and Exact Diffusion explicit tracking derivations): `extraSeq`,
    `ctaUGTSeq_fst_eq_extraSeq`, `exactDiffusionSeq`, `atcUGTSeq_fst_eq_exactDiffusionSeq`.
  - Table 1, DIGing, and ATC tracking updates: `digingStep`, `digingStep_eq`,
    `extraStep`, `dlmStep`, `alghunaimStep`, `atcTrackingStep`, `atcTrackingStep_eq`,
    `augDGMStep`, `exactDiffusionStep`, `nidsStep`.
-/

namespace Papers.arxiv_2202_09804

open PaperLib.Optimization.FirstOrder

public section

noncomputable section

section ProblemEquivalence

/-- The centralized objective $F(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ equals $\frac{1}{n}$ times
the aggregate network cost evaluated at the consensus vector $\mathbf{1}_n \otimes x$. -/
theorem globalObj_eq_inv_mul_networkCost {n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    globalObj f x = ((n : ℝ)⁻¹) * Optimization.networkCost f (consensusVec n x) :=
  rfl

/-- If each local objective $f_i$ has gradient $\nabla f_i(x)$ at $x$, then the global objective
$F(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ has gradient
$\nabla F(x) = \frac{1}{n} \sum_{i=1}^n \nabla f_i(x)$. -/
theorem hasGradientAt_globalObj {n m : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i x, HasGradientAt (f i) (grad i x) x) (x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (globalObj f) (globalGrad grad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum_raw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i x)
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, f i y)
      (∑ i : Fin n, innerSL ℝ (grad i x)) x := by
    convert hsum_raw using 1
    ext z; simp
  have hsmul := hsum.const_smul ((n : ℝ)⁻¹)
  have hlin : ((n : ℝ)⁻¹) • ∑ i : Fin n, innerSL ℝ (grad i x) =
      innerSL ℝ (globalGrad grad x) := by
    ext w
    simp [globalGrad_def]
  rw [hlin] at hsmul
  convert hsmul using 1
  ext y
  simp [globalObj_def]

/-- Equivalence between `(P1)` and `(P2)`: for $n > 0$, a vector $x^* \in \mathbb{R}^m$ minimizes
$F(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$ over $\mathbb{R}^m$ if and only if
$\mathbf{1}_n \otimes x^*$ minimizes $\sum_{i=1}^n f_i(x_i)$ on the consensus subspace
$\{\mathbf{x} \in \mathbb{R}^{mn} \mid \forall i, j,\ x_i = x_j\}$. -/
theorem isMinOn_globalObj_iff_isMinOn_consensus {n m : ℕ} [NeZero n]
    (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ) (xstar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (globalObj f) Set.univ xstar ↔
      IsMinOn (Optimization.networkCost f) {x : AgentState n m | ∀ i j, x i = x j}
        (consensusVec n xstar) := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  constructor
  · intro hmin y hy
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hy_eq : y = consensusVec n (y i₀) :=
      WithLp.ofLp_injective (p := 2) <| funext fun i ↦ hy i i₀
    have hle := hmin (y i₀)
    rw [globalObj_eq_inv_mul_networkCost, globalObj_eq_inv_mul_networkCost, ← hy_eq] at hle
    exact le_of_mul_le_mul_left hle hn_pos
  · intro hmin z
    have hle := hmin (consensusVec n z) fun _ _ ↦ rfl
    rw [globalObj_eq_inv_mul_networkCost, globalObj_eq_inv_mul_networkCost]
    exact mul_le_mul_of_nonneg_left hle hn_pos.le

end ProblemEquivalence

section KroneckerAlgebra

/-- The zero matrix acts as zero under `kroneckerAction`. -/
@[simp]
theorem kroneckerAction_zero {n m : ℕ} (x : AgentState n m) :
    kroneckerAction (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply]

private theorem kroneckerAction_one {n m : ℕ} (x : AgentState n m) :
    kroneckerAction (1 : Matrix (Fin n) (Fin n) ℝ) x = x :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply, Matrix.one_apply]

/-- Negation of matrices distributes over `kroneckerAction`. -/
@[simp]
theorem kroneckerAction_neg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m) :
    kroneckerAction (-A) x = -kroneckerAction A x :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply, Finset.sum_neg_distrib]

/-- Matrix addition distributes over `kroneckerAction`. -/
theorem kroneckerAction_add {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m) :
    kroneckerAction (A + B) x = kroneckerAction A x + kroneckerAction B x :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply, add_smul, Finset.sum_add_distrib]

private theorem kroneckerAction_sub {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : AgentState n m) :
    kroneckerAction (A - B) x = kroneckerAction A x - kroneckerAction B x :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply, sub_smul, Finset.sum_sub_distrib]

private theorem kroneckerAction_smul {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : AgentState n m) :
    kroneckerAction (c • A) x = c • kroneckerAction A x :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply, mul_smul, Finset.smul_sum]

private theorem kroneckerAction_mul {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : AgentState n m) :
    kroneckerAction (A * B) x = kroneckerAction A (kroneckerAction B x) :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp only [kroneckerAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm

private theorem kroneckerAction_sub_vec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : AgentState n m) :
    kroneckerAction A (u - v) = kroneckerAction A u - kroneckerAction A v :=
  WithLp.ofLp_injective (p := 2) <| funext fun i ↦ by
    simp [kroneckerAction_apply, smul_sub, Finset.sum_sub_distrib]

end KroneckerAlgebra

section RemarkOne

/-- Algebraic identity from Remark 1 (`work8.tex`, Section II): rewriting the tracking update of
CTA-UGT so that it uses $\mathbf{x}^{k+1} = \mathbf{W}_1 \mathbf{x}^k - \mathbf{g}^k$ directly,
showing that introducing $\beta(\mathbf{I} - \mathbf{W}_2)\mathbf{W}_1 \mathbf{x}^k$ requires no
extra communication round beyond two rounds per iteration. -/
theorem ctaUGTStep_g_rewrite {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (x g : AgentState n m) :
    kroneckerAction W₂ g + β • kroneckerAction ((1 - W₂) * W₁) x =
      (1 - β) • kroneckerAction W₂ g +
        β • (g + kroneckerAction (1 - W₂) (kroneckerAction W₁ x - g)) := by
  have hsub : kroneckerAction (1 - W₂) (kroneckerAction W₁ x - g) =
      kroneckerAction ((1 - W₂) * W₁) x - (g - kroneckerAction W₂ g) := by
    rw [kroneckerAction_sub_vec, ← kroneckerAction_mul, kroneckerAction_sub, kroneckerAction_one]
  rw [hsub, sub_smul, one_smul, smul_add, smul_sub, smul_sub]
  abel

/-- Full Remark 1 form of the second component of `ctaUGTStep`. -/
theorem ctaUGTStep_snd_eq_comm_form {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x g : AgentState n m) :
    (ctaUGTStep W₁ W₂ grad α β (x, g)).2 =
      (1 - β) • kroneckerAction W₂ g +
        β • (g + kroneckerAction (1 - W₂) (ctaUGTStep W₁ W₂ grad α β (x, g)).1) +
        α • (Optimization.networkGrad grad (ctaUGTStep W₁ W₂ grad α β (x, g)).1 -
          Optimization.networkGrad grad x) := by
  simp only [ctaUGTStep_def]
  rw [ctaUGTStep_g_rewrite]

end RemarkOne

section ExplicitTrackingReformulations

/-- Sequence generated by EXTRA with weight matrix $W$ and step-size $\alpha$, where
$\widetilde{W} = \frac{1}{2}(I + W)$, initialized at $\mathbf{x}^0 = x_0$ and
$\mathbf{x}^1 = \widetilde{\mathbf{W}}\mathbf{x}^0 - \alpha \nabla f(\mathbf{x}^0)$. -/
@[expose, nolint defsWithUnderscore]
def extraSeq {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) : ℕ → AgentState n m
  | 0 => x₀
  | 1 =>
    let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
    kroneckerAction Wtilde x₀ - α • Optimization.networkGrad grad x₀
  | k + 2 =>
    let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
    (2 : ℝ) • kroneckerAction Wtilde (extraSeq W grad α x₀ (k + 1)) -
      kroneckerAction Wtilde (extraSeq W grad α x₀ k) -
      α • (Optimization.networkGrad grad (extraSeq W grad α x₀ (k + 1)) -
        Optimization.networkGrad grad (extraSeq W grad α x₀ k))

@[simp]
theorem extraSeq_zero {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) :
    extraSeq W grad α x₀ 0 = x₀ := rfl

@[simp]
theorem extraSeq_one {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) :
    extraSeq W grad α x₀ 1 =
      kroneckerAction (((1 / 2 : ℝ)) • (1 + W)) x₀ - α • Optimization.networkGrad grad x₀ := rfl

@[simp]
theorem extraSeq_succ_succ {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    extraSeq W grad α x₀ (k + 2) =
      let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
      (2 : ℝ) • kroneckerAction Wtilde (extraSeq W grad α x₀ (k + 1)) -
        kroneckerAction Wtilde (extraSeq W grad α x₀ k) -
        α • (Optimization.networkGrad grad (extraSeq W grad α x₀ (k + 1)) -
          Optimization.networkGrad grad (extraSeq W grad α x₀ k)) := rfl

private theorem ctaUGTSeq_extra_snd_succ {n m : ℕ} (Wtilde : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).2 =
      -kroneckerAction Wtilde
          ((ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
            (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).1) +
        α • (Optimization.networkGrad grad (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
          Optimization.networkGrad grad (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).1) := by
  set xk := (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).1
  set gk := (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).2
  have hx1 : (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 =
      kroneckerAction Wtilde xk - gk := by
    simp [ctaUGTSeq_succ, ctaUGTStep_def, xk, gk]
  have hg1 : (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).2 =
      kroneckerAction Wtilde gk + (1 : ℝ) • kroneckerAction ((1 - Wtilde) * Wtilde) xk +
        α • (Optimization.networkGrad grad (kroneckerAction Wtilde xk - gk) -
          Optimization.networkGrad grad xk) := by
    simp [ctaUGTSeq_succ, ctaUGTStep_def, xk, gk]
  rw [hg1, hx1]
  congr 1
  rw [one_smul, sub_mul, one_mul, kroneckerAction_sub, kroneckerAction_mul,
    kroneckerAction_sub_vec, kroneckerAction_sub_vec]
  abel

private theorem ctaUGTSeq_extra_fst_succ_succ {n m : ℕ} (Wtilde : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 2)).1 =
      (2 : ℝ) • kroneckerAction Wtilde (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
        kroneckerAction Wtilde (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).1 -
        α • (Optimization.networkGrad grad (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
          Optimization.networkGrad grad (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).1) := by
  have hx2 : (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 2)).1 =
      kroneckerAction Wtilde (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
        (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).2 := by
    simp [ctaUGTSeq_succ, ctaUGTStep_def]
  rw [hx2, ctaUGTSeq_extra_snd_succ, kroneckerAction_sub_vec, two_smul]
  abel

/-- Explicit tracking equivalence for EXTRA (`work8.tex`, Section II): running CTA-UGT with
$\mathbf{W}_1 = \mathbf{W}_2 = \widetilde{\mathbf{W}} = \frac{1}{2}(\mathbf{I} + \mathbf{W})$ and
$\beta = 1$ from $\mathbf{g}^0 = \alpha \nabla f(\mathbf{x}^0)$ produces the exact EXTRA iterate
sequence $\mathbf{x}^k$. -/
theorem ctaUGTSeq_fst_eq_extraSeq {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
    (ctaUGTSeq Wtilde Wtilde grad α 1 x₀ k).1 = extraSeq W grad α x₀ k := by
  dsimp only
  set Wtilde := ((1 / 2 : ℝ)) • (1 + W)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · simp [ctaUGTSeq_succ, ctaUGTSeq_zero, ctaUGTStep_def, Wtilde]
    · rw [ctaUGTSeq_extra_fst_succ_succ, extraSeq_succ_succ]
      dsimp only
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-- Sequence generated by Exact Diffusion with weight matrix $W$ and step-size $\alpha$, where
$\widetilde{W} = \frac{1}{2}(I + W)$, initialized at $\mathbf{x}^0 = x_0$ and
$\mathbf{x}^1 = \widetilde{\mathbf{W}}(\mathbf{x}^0 - \alpha \nabla f(\mathbf{x}^0))$. -/
@[expose, nolint defsWithUnderscore]
def exactDiffusionSeq {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) : ℕ → AgentState n m
  | 0 => x₀
  | 1 =>
    let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
    kroneckerAction Wtilde (x₀ - α • Optimization.networkGrad grad x₀)
  | k + 2 =>
    let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
    kroneckerAction Wtilde
      ((2 : ℝ) • exactDiffusionSeq W grad α x₀ (k + 1) - exactDiffusionSeq W grad α x₀ k -
        α • (Optimization.networkGrad grad (exactDiffusionSeq W grad α x₀ (k + 1)) -
          Optimization.networkGrad grad (exactDiffusionSeq W grad α x₀ k)))

@[simp]
theorem exactDiffusionSeq_zero {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) :
    exactDiffusionSeq W grad α x₀ 0 = x₀ := rfl

@[simp]
theorem exactDiffusionSeq_one {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) :
    exactDiffusionSeq W grad α x₀ 1 =
      kroneckerAction (((1 / 2 : ℝ)) • (1 + W)) (x₀ - α • Optimization.networkGrad grad x₀) :=
  rfl

@[simp]
theorem exactDiffusionSeq_succ_succ {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    exactDiffusionSeq W grad α x₀ (k + 2) =
      let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
      kroneckerAction Wtilde
        ((2 : ℝ) • exactDiffusionSeq W grad α x₀ (k + 1) - exactDiffusionSeq W grad α x₀ k -
          α • (Optimization.networkGrad grad (exactDiffusionSeq W grad α x₀ (k + 1)) -
            Optimization.networkGrad grad (exactDiffusionSeq W grad α x₀ k))) := rfl

private theorem atcUGTSeq_exactDiffusion_snd_succ {n m : ℕ} (Wtilde : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).2 =
      (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).1 -
        (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 +
        α • (Optimization.networkGrad grad (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
          Optimization.networkGrad grad (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).1) := by
  set xk := (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).1
  set gk := (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).2
  have hx1 : (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 =
      kroneckerAction Wtilde (xk - gk) := by
    simp [atcUGTSeq_succ, atcUGTStep_def, xk, gk]
  have hg1 : (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).2 =
      kroneckerAction Wtilde gk + (1 : ℝ) • kroneckerAction (1 - Wtilde) xk +
        α • (Optimization.networkGrad grad (kroneckerAction Wtilde (xk - gk)) -
          Optimization.networkGrad grad xk) := by
    simp [atcUGTSeq_succ, atcUGTStep_def, xk, gk]
  rw [hg1, hx1]
  congr 1
  rw [one_smul, kroneckerAction_sub, kroneckerAction_one, kroneckerAction_sub_vec]
  abel

private theorem atcUGTSeq_exactDiffusion_fst_succ_succ {n m : ℕ}
    (Wtilde : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 2)).1 =
      kroneckerAction Wtilde
        ((2 : ℝ) • (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
          (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).1 -
          α • (Optimization.networkGrad grad (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
            Optimization.networkGrad grad (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).1)) := by
  have hx2 : (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 2)).1 =
      kroneckerAction Wtilde
        ((atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).1 -
          (atcUGTSeq Wtilde Wtilde grad α 1 x₀ (k + 1)).2) := by
    simp [atcUGTSeq_succ, atcUGTStep_def]
  rw [hx2, atcUGTSeq_exactDiffusion_snd_succ]
  congr 1
  rw [two_smul]
  abel

/-- Explicit tracking equivalence for Exact Diffusion (`work8.tex`, Section II): running ATC-UGT
with $\mathbf{W}_1 = \mathbf{W}_2 = \widetilde{\mathbf{W}} = \frac{1}{2}(\mathbf{I} + \mathbf{W})$
and $\beta = 1$ from $\mathbf{g}^0 = \alpha \nabla f(\mathbf{x}^0)$ produces the exact Exact
Diffusion iterate sequence $\mathbf{x}^k$. -/
theorem atcUGTSeq_fst_eq_exactDiffusionSeq {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
    (atcUGTSeq Wtilde Wtilde grad α 1 x₀ k).1 = exactDiffusionSeq W grad α x₀ k := by
  dsimp only
  set Wtilde := ((1 / 2 : ℝ)) • (1 + W)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · simp [atcUGTSeq_succ, atcUGTSeq_zero, atcUGTStep_def, Wtilde]
    · rw [atcUGTSeq_exactDiffusion_fst_succ_succ, exactDiffusionSeq_succ_succ]
      dsimp only
      rw [ih (k + 1) (by omega), ih k (by omega)]

end ExplicitTrackingReformulations

section TableOneSpecializations

/-- DIGing iteration as CTA-UGT with $\mathbf{W}_1 = \mathbf{W}$, $\mathbf{W}_2 = \mathbf{W}$, and
$\beta = 0$ (Table 1). -/
@[expose, nolint defsWithUnderscore]
def digingStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  ctaUGTStep W W grad α 0 st

@[simp]
theorem digingStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    digingStep W grad α st = ctaUGTStep W W grad α 0 st := rfl

/-- Expanded DIGing update equations (Section II). -/
theorem digingStep_eq {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    digingStep W grad α st =
      (kroneckerAction W st.1 - st.2,
       kroneckerAction W st.2 +
         α • (Optimization.networkGrad grad (kroneckerAction W st.1 - st.2) -
           Optimization.networkGrad grad st.1)) := by
  simp [digingStep_def, ctaUGTStep_def]

/-- EXTRA iteration as CTA-UGT with
$\mathbf{W}_1 = \mathbf{W}_2 = \frac{1}{2}(\mathbf{I} + \mathbf{W})$ and $\beta = 1$
(Table 1). -/
@[expose, nolint defsWithUnderscore]
def extraStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
  ctaUGTStep Wtilde Wtilde grad α 1 st

@[simp]
theorem extraStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    extraStep W grad α st =
      ctaUGTStep (((1 / 2 : ℝ)) • (1 + W)) (((1 / 2 : ℝ)) • (1 + W)) grad α 1 st := rfl

/-- DLM iteration as CTA-UGT with $\mathbf{W}_1 = \mathbf{W}_2 = \mathbf{I} - c\mathbf{L}$ and
$\beta = 1$ (Table 1). -/
@[expose, nolint defsWithUnderscore]
def dlmStep {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  ctaUGTStep (1 - c • L) (1 - c • L) grad α 1 st

@[simp]
theorem dlmStep_def {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    dlmStep L c grad α st = ctaUGTStep (1 - c • L) (1 - c • L) grad α 1 st := rfl

/-- Alghunaim et al. iteration as CTA-UGT with $\mathbf{W}_1 = \mathbf{W}$,
$\mathbf{W}_2 = \mathbf{I} - c(\mathbf{I} - \mathbf{W})$, and $\beta = 1$ (Table 1). -/
@[expose, nolint defsWithUnderscore]
def alghunaimStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  ctaUGTStep W (1 - c • (1 - W)) grad α 1 st

@[simp]
theorem alghunaimStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    alghunaimStep W c grad α st = ctaUGTStep W (1 - c • (1 - W)) grad α 1 st := rfl

/-- ATC tracking iteration as ATC-UGT with $\mathbf{W}_1 = \mathbf{W}$, $\mathbf{W}_2 = \mathbf{W}$,
and $\beta = 0$ (Table 1). -/
@[expose, nolint defsWithUnderscore]
def atcTrackingStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  atcUGTStep W W grad α 0 st

@[simp]
theorem atcTrackingStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    atcTrackingStep W grad α st = atcUGTStep W W grad α 0 st := rfl

/-- Expanded ATC tracking update equations (Section II). -/
theorem atcTrackingStep_eq {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    atcTrackingStep W grad α st =
      (kroneckerAction W (st.1 - st.2),
       kroneckerAction W st.2 +
         α • (Optimization.networkGrad grad (kroneckerAction W (st.1 - st.2)) -
           Optimization.networkGrad grad st.1)) := by
  simp [atcTrackingStep_def, atcUGTStep_def]

/-- Aug-DGM iteration as ATC-UGT with $\mathbf{W}_1 = \mathbf{W}^2$,
$\mathbf{W}_2 = \mathbf{I} - (\mathbf{I} - \mathbf{W})^2$, and $\beta = 1$ (Table 1). -/
@[expose, nolint defsWithUnderscore]
def augDGMStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  atcUGTStep (W ^ 2) (1 - (1 - W) ^ 2) grad α 1 st

@[simp]
theorem augDGMStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    augDGMStep W grad α st = atcUGTStep (W ^ 2) (1 - (1 - W) ^ 2) grad α 1 st := rfl

/-- Exact Diffusion iteration as ATC-UGT with
$\mathbf{W}_1 = \mathbf{W}_2 = \frac{1}{2}(\mathbf{I} + \mathbf{W})$ and $\beta = 1$
(Table 1). -/
@[expose, nolint defsWithUnderscore]
def exactDiffusionStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  let Wtilde := ((1 / 2 : ℝ)) • (1 + W)
  atcUGTStep Wtilde Wtilde grad α 1 st

@[simp]
theorem exactDiffusionStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    exactDiffusionStep W grad α st =
      atcUGTStep (((1 / 2 : ℝ)) • (1 + W)) (((1 / 2 : ℝ)) • (1 + W)) grad α 1 st := rfl

/-- NIDS iteration as ATC-UGT with
$\mathbf{W}_1 = \mathbf{W}_2 = \mathbf{I} - c(\mathbf{I} - \mathbf{W})$ and $\beta = 1$
(Table 1). -/
@[expose, nolint defsWithUnderscore]
def nidsStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  atcUGTStep (1 - c • (1 - W)) (1 - c • (1 - W)) grad α 1 st

@[simp]
theorem nidsStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α : ℝ) (st : AgentState n m × AgentState n m) :
    nidsStep W c grad α st =
      atcUGTStep (1 - c • (1 - W)) (1 - c • (1 - W)) grad α 1 st := rfl

end TableOneSpecializations

end

end

end Papers.arxiv_2202_09804
