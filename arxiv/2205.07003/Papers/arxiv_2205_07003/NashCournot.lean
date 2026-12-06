/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07003.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Strong

/-!
# Nash–Cournot Oligopoly Simulation Model and Structural Verification

Formalization of the Section 5 Nash–Cournot oligopoly model, verification of
the expected-payoff, Lipschitz, strong-monotonicity, and doubly stochastic graph conditions, and
concrete $N = 2, m = 2$ intended-domain non-vacuity witnesses (deterministic and full stochastic
pipeline) under standard Lean axioms.

## Main declarations

- Model definitions: `cournotCost`, `cournotBox`, `cournotReg`, `lazyCompleteGraph`.
- Bregman divergence identities: `bregmanDiv_cournotReg`, `jointBregmanDiv_cournotReg`.
- Operator & hypothesis verification: `cournot_localAggOperator_eq`,
  `cournot_pseudoGradComponent_eq`, `cournot_isValidPayoffGame`, `cournot_isLipschitzGame`,
  `cournot_pseudoGrad_isStronglyMonotoneOperatorOn`, `cournot_isStronglyMonotoneGame`,
  `lazyCompleteGraph_isValidGraphSequence`, `lazyCompleteGraph_selfLoop_ge`.
- Concrete intended-domain witnesses: `cournot_joint_intended_domain_witness`,
  `cournot_stochastic_intended_domain_witness`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`), Section 5:
  - Expected production-minus-revenue cost
    $f_i(x_i, \sigma) = c_i^\top x_i - (d - B\sigma)^\top x_i$,
    capacity box $X_i = [a_{\min}, a_{\max}]^m$, and quadratic potential
    $h(x) = \frac{1}{2}\|x\|_2^2$: `cournotCost`, `cournotBox`, `cournotReg`.
  - Pseudo-gradient formula $F_i(x_i, z) = c_i - d + B(z + x_i)$ and
    $\phi_i(\mathbf{x}) = c_i - d + B(\sigma(\mathbf{x}) + x_i)$:
    `cournot_localAggOperator_eq`, `cournot_pseudoGradComponent_eq`.
  - Verification of Assumptions 1, 2, 3, 4, and 5, equilibrium existence/uniqueness, and
    the end-to-end Theorem 1 / Corollary 1 bounds on a concrete $N = 2, m = 2$ instance:
    `cournot_isValidPayoffGame`, `cournot_isLipschitzGame`,
    `cournot_isStronglyMonotoneGame`, `lazyCompleteGraph_isValidGraphSequence`,
    `lazyCompleteGraph_selfLoop_ge`, `cournot_joint_intended_domain_witness`,
    `cournot_stochastic_intended_domain_witness`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2205_07003

/-! ### 1. Nash–Cournot Model Definitions -/

section CournotDefinitions

/-- Expected cost function $f_i(x_i, \sigma) = c_i^\top x_i - (d - B \sigma)^\top x_i$ for the
Nash–Cournot oligopoly game. -/
noncomputable def cournotCost {m : ℕ} (c d b : StrategySpace m)
    (xi σ : StrategySpace m) : ℝ :=
  inner ℝ c xi - inner ℝ (d - WithLp.toLp 2 (fun l ↦ b l * σ l)) xi

/-- Definitional unfolding of `cournotCost`. -/
theorem cournotCost_def {m : ℕ} (c d b : StrategySpace m) (xi σ : StrategySpace m) :
    cournotCost c d b xi σ = inner ℝ c xi - inner ℝ (d - WithLp.toLp 2 (fun l ↦ b l * σ l)) xi := by
  unfold cournotCost; rfl

/-- Box capacity constraint set $X_i = [a_{\min}, a_{\max}]^m \subseteq \mathbb{R}^m$. -/
def cournotBox {m : ℕ} (aMin aMax : ℝ) : Set (StrategySpace m) :=
  {x | ∀ l, x l ∈ Set.Icc aMin aMax}

/-- Definitional unfolding of `cournotBox`. -/
theorem cournotBox_def {m : ℕ} (aMin aMax : ℝ) :
    cournotBox (m := m) aMin aMax = {x | ∀ l, x l ∈ Set.Icc aMin aMax} := by
  unfold cournotBox; rfl

@[simp, grind =]
theorem mem_cournotBox {m : ℕ} {aMin aMax : ℝ} {x : StrategySpace m} :
    x ∈ cournotBox aMin aMax ↔ ∀ l, x l ∈ Set.Icc aMin aMax := by
  unfold cournotBox; rfl

/-- Euclidean distance-generating potential $h(x) = \frac{1}{2} \|x\|_2^2$. -/
noncomputable def cournotReg {m : ℕ} (x : StrategySpace m) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `cournotReg`. -/
theorem cournotReg_def {m : ℕ} (x : StrategySpace m) :
    cournotReg x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  unfold cournotReg; rfl

private theorem cournotReg_eq {m : ℕ} :
    (cournotReg : StrategySpace m → ℝ) = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  ext z; exact cournotReg_def z

/-- For $h(x) = \frac{1}{2}\|x\|_2^2$, the local Bregman divergence is
$D(x, y) = \frac{1}{2}\|x - y\|_2^2$. -/
theorem bregmanDiv_cournotReg {m : ℕ} (x y : StrategySpace m) :
    bregmanDiv cournotReg x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [bregmanDiv_def, cournotReg_eq, bregmanDivergence_half_norm_sq, norm_sub_rev]

/-- For $h(x) = \frac{1}{2}\|x\|_2^2$, the joint Bregman divergence is
$\widehat{D}(\mathbf{x}, \mathbf{y}) = \frac{1}{2}\|\mathbf{x} - \mathbf{y}\|_2^2$. -/
theorem jointBregmanDiv_cournotReg {N m : ℕ} (x y : JointStrategy N m) :
    jointBregmanDiv cournotReg x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [jointBregmanDiv_def]
  simp only [bregmanDiv_cournotReg, ← Finset.mul_sum]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp

/-- Time-invariant complete-graph doubly stochastic weight sequence
$W_k = \frac{1}{N} \mathbf{1}\mathbf{1}^\top$ with uniform weights $w_{ij,k} = 1 / N$. -/
noncomputable def lazyCompleteGraph (N : ℕ) : ℕ → Matrix (Fin N) (Fin N) ℝ :=
  fun _ _ _ ↦ 1 / (N : ℝ)

/-- Definitional unfolding of `lazyCompleteGraph`. -/
theorem lazyCompleteGraph_def (N : ℕ) :
    lazyCompleteGraph N = fun _ _ _ ↦ 1 / (N : ℝ) := by
  unfold lazyCompleteGraph; rfl

@[simp, grind =]
theorem lazyCompleteGraph_apply (N k : ℕ) (i j : Fin N) :
    lazyCompleteGraph N k i j = 1 / (N : ℝ) := by
  unfold lazyCompleteGraph; rfl

end CournotDefinitions

/-! ### 2. Local Operator and Structural Assumption Verification -/

section CournotVerification

private def diagScale {m : ℕ} (b x : StrategySpace m) : StrategySpace m :=
  WithLp.toLp 2 (fun l ↦ b l * x l)

private lemma diagScale_apply {m : ℕ} (b x : StrategySpace m) (l : Fin m) :
    diagScale b x l = b l * x l :=
  rfl

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  nlinarith

private lemma norm_diagScale_le {m : ℕ} {b : StrategySpace m} {bMax : ℝ}
    (hbMax : 0 ≤ bMax) (hb : ∀ l, 0 ≤ b l ∧ b l ≤ bMax) (x : StrategySpace m) :
    ‖diagScale b x‖ ≤ bMax * ‖x‖ := by
  refine le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity) ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, diagScale_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hb l).1 (hb l).2 2) (sq_nonneg _)

private lemma sq_sum_fin_le {N : ℕ} (a : Fin N → ℝ) :
    (∑ j : Fin N, a j) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, a j ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : ∑ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2 =
      2 * ((N : ℝ) * ∑ j : Fin N, a j ^ 2) - 2 * (∑ j : Fin N, a j) ^ 2 := by
    have hstep : ∀ i : Fin N, ∑ j : Fin N, (a i - a j) ^ 2 =
        (N : ℝ) * a i ^ 2 - (2 * ∑ j : Fin N, a j) * a i + ∑ j : Fin N, a j ^ 2 := by
      intro i
      have hexp : ∀ j : Fin N, (a i - a j) ^ 2 = a i ^ 2 - 2 * a j * a i + a j ^ 2 :=
        fun j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma gradient_inner_left {m : ℕ} (v x : StrategySpace m) :
    gradient (fun u ↦ inner ℝ v u) x = v := by
  have hf : HasFDerivAt (fun u : StrategySpace m ↦ inner ℝ v u) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt
  have htoDual : InnerProductSpace.toDual ℝ (StrategySpace m) v = innerSL ℝ v := by
    ext w
    simp
  have hg : HasGradientAt (fun u : StrategySpace m ↦ inner ℝ v u) v x :=
    hasGradientAt_iff_hasFDerivAt.mpr (htoDual ▸ hf)
  exact hg.gradient

private lemma gradient_const_add_inner_left {m : ℕ} (a : ℝ) (v x : StrategySpace m) :
    gradient (fun u ↦ a + inner ℝ v u) x = v := by
  have hf : HasFDerivAt (fun u : StrategySpace m ↦ a + inner ℝ v u) (innerSL ℝ v) x := by
    simpa using (innerSL ℝ v).hasFDerivAt.const_add a
  have htoDual : InnerProductSpace.toDual ℝ (StrategySpace m) v = innerSL ℝ v := by
    ext w
    simp
  have hg : HasGradientAt (fun u : StrategySpace m ↦ a + inner ℝ v u) v x :=
    hasGradientAt_iff_hasFDerivAt.mpr (htoDual ▸ hf)
  exact hg.gradient

/-- Closed-form local aggregative operator $F_i(x_i, z) = c_i - d + B(z + x_i)$ for the
Nash–Cournot cost function. -/
theorem cournot_localAggOperator_eq {m : ℕ} (c d b : StrategySpace m)
    (xi z : StrategySpace m) :
    localAggOperator (cournotCost c d b) xi z =
      c - d + WithLp.toLp 2 (fun l ↦ b l * (z l + xi l)) := by
  have h1 : (fun u ↦ cournotCost c d b u z) =
      fun u ↦ inner ℝ (c - (d - diagScale b z)) u := by
    ext u
    simp only [cournotCost_def, diagScale, inner_sub_left]
  have h2 : (fun σ ↦ cournotCost c d b xi σ) =
      fun σ ↦ (inner ℝ c xi - inner ℝ d xi) + inner ℝ (diagScale b xi) σ := by
    ext σ
    simp only [cournotCost_def, diagScale, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    have hsum : ∑ l : Fin m, xi l * (b l * σ l) = ∑ l : Fin m, σ l * (b l * xi l) :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  rw [localAggOperator_def, h1, h2, gradient_inner_left, gradient_const_add_inner_left]
  ext l
  simp only [PiLp.add_apply, PiLp.sub_apply, diagScale_apply]
  ring

/-- Closed-form pseudo-gradient component
$\phi_i(\mathbf{x}) = c_i - d + B(\sigma(\mathbf{x}) + x_i)$. -/
theorem cournot_pseudoGradComponent_eq {N m : ℕ} (c : Fin N → StrategySpace m)
    (d b : StrategySpace m) (x : JointStrategy N m) (i : Fin N) :
    pseudoGradComponent (fun j ↦ cournotCost (c j) d b) x i =
      c i - d + WithLp.toLp 2 (fun l ↦ b l * (strategyAggregate x l + x i l)) := by
  rw [pseudoGradComponent_def, cournot_localAggOperator_eq]

/-- The Nash–Cournot oligopoly game satisfies Assumption 2 (`IsValidPayoffGame`) whenever
$a_{\min} \le a_{\max}$ and $b_l \ge 0$ for all markets $l$. -/
theorem cournot_isValidPayoffGame {N m : ℕ} (c : Fin N → StrategySpace m)
    (d b : StrategySpace m) {aMin aMax : ℝ} (ha : aMin ≤ aMax) (hb : ∀ l, 0 ≤ b l) :
    IsValidPayoffGame (fun _ ↦ cournotBox aMin aMax) (fun i ↦ cournotCost (c i) d b) where
  nonempty _ := ⟨WithLp.toLp 2 (fun _ : Fin m ↦ aMin), fun _ ↦ ⟨le_rfl, ha⟩⟩
  compact _ := by
    have hpi : IsCompact (Set.univ.pi (fun _ : Fin m ↦ Set.Icc aMin aMax)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have heq : cournotBox aMin aMax =
        (WithLp.equiv 2 (Fin m → ℝ)).symm ''
          (Set.univ.pi (fun _ : Fin m ↦ Set.Icc aMin aMax)) := by
      ext x
      simp only [mem_cournotBox, mem_image, mem_univ_pi]
      constructor
      · intro hx
        exact ⟨x.ofLp, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [heq]
    exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))
  convex_set _ x hx y hy u v hu hv huv l := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc aMin aMax (hx l) (hy l) hu hv huv
  convex_cost i xMinus _ := by
    refine ⟨fun x hx y hy u v hu hv huv l ↦ ?_, fun x _ y _ u v hu hv huv ↦ ?_⟩
    · simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        convex_Icc aMin aMax (hx l) (hy l) hu hv huv
    · set r : StrategySpace m := ∑ j ∈ Finset.univ.erase i, xMinus j
      have hquadForm : ∀ w : StrategySpace m,
          cournotCost (c i) d b w (w + r) =
            ∑ l : Fin m, (b l * (w l) ^ 2 + (c i l - d l + b l * r l) * w l) := by
        intro w
        simp only [cournotCost_def, PiLp.inner_apply, PiLp.sub_apply, PiLp.add_apply,
          RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, hquadForm, hquadForm, hquadForm, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : u * (x l) ^ 2 + v * (y l) ^ 2 - (u * x l + v * y l) ^ 2 =
          u * v * (x l - y l) ^ 2 := by
        linear_combination -(x l ^ 2 * u + y l ^ 2 * v) * huv
      have hquad : 0 ≤ b l * (u * v * (x l - y l) ^ 2) := by
        have hbl := hb l
        have hx2 : 0 ≤ (x l - y l) ^ 2 := sq_nonneg _
        positivity
      have hid :
          b l * (u * x l + v * y l) ^ 2 + (c i l - d l + b l * r l) * (u * x l + v * y l) =
          u * (b l * (x l) ^ 2 + (c i l - d l + b l * r l) * x l) +
            v * (b l * (y l) ^ 2 + (c i l - d l + b l * r l) * y l) -
            b l * (u * (x l) ^ 2 + v * (y l) ^ 2 - (u * x l + v * y l) ^ 2) := by
        ring
      rw [hid, hsq]
      linarith
  contDiff_cost i _ _ := by
    have hcoord1 : ∀ l : Fin m,
        ContDiff ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ p.1 l) := fun l ↦
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) l).comp
        (ContinuousLinearMap.fst ℝ (StrategySpace m) (StrategySpace m))).contDiff
    have hcoord2 : ∀ l : Fin m,
        ContDiff ℝ 1 (fun p : StrategySpace m × StrategySpace m ↦ p.2 l) := fun l ↦
      ((PiLp.proj 2 (fun _ : Fin m ↦ ℝ) l).comp
        (ContinuousLinearMap.snd ℝ (StrategySpace m) (StrategySpace m))).contDiff
    have hsum : (fun p : StrategySpace m × StrategySpace m ↦ cournotCost (c i) d b p.1 p.2) =
        fun p ↦ ∑ l : Fin m,
          (c i l * p.1 l - (d l - b l * p.2 l) * p.1 l) := by
      ext p
      simp only [cournotCost_def, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial, Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    refine (ContDiff.sum fun l _ ↦ ?_).contDiffAt
    exact (contDiff_const.mul (hcoord1 l)).sub
      ((contDiff_const.sub (contDiff_const.mul (hcoord2 l))).mul (hcoord1 l))

/-- The Nash–Cournot oligopoly game satisfies Assumption 3 (`IsLipschitzGame`) with
$L = (N + 1) b_{\max}$ and $L_{f_i} = b_{\max}$ when $0 \le b_l \le b_{\max}$ for all $l$. -/
theorem cournot_isLipschitzGame {N m : ℕ} (c : Fin N → StrategySpace m)
    (d b : StrategySpace m) {aMin aMax bMax R : ℝ}
    (hbMax : 0 ≤ bMax) (hb : ∀ l, 0 ≤ b l ∧ b l ≤ bMax) (_hR : 0 ≤ R) :
    IsLipschitzGame (fun _ ↦ cournotBox aMin aMax) (fun i ↦ cournotCost (c i) d b)
      ((N + 1 : ℝ) * bMax) (fun _ ↦ bMax) R where
  L_nonneg := by positivity
  Lf_nonneg _ := hbMax
  pseudoGrad_lipschitz x _ y _ := by
    let f := fun i ↦ cournotCost (c i) d b
    let uAgg : JointStrategy N m :=
      WithLp.toLp 2 (fun _ : Fin N ↦ diagScale b (strategyAggregate (x - y)))
    let uDiag : JointStrategy N m :=
      WithLp.toLp 2 (fun i : Fin N ↦ diagScale b (x i - y i))
    have hdiff : pseudoGrad f x - pseudoGrad f y = uAgg + uDiag := by
      ext i l
      simp only [f, uAgg, uDiag, PiLp.sub_apply, PiLp.add_apply, pseudoGrad_apply,
        cournot_pseudoGradComponent_eq, diagScale_apply, strategyAggregate_def,
        WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_sub_distrib]
      ring
    have hagg_sq : ‖strategyAggregate (x - y)‖ ^ 2 ≤ (N : ℝ) * ‖x - y‖ ^ 2 := by
      calc ‖strategyAggregate (x - y)‖ ^ 2
          ≤ (∑ j : Fin N, ‖(x - y) j‖) ^ 2 := by
            rw [strategyAggregate_def]
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (N : ℝ) * ∑ j : Fin N, ‖(x - y) j‖ ^ 2 := sq_sum_fin_le _
        _ = (N : ℝ) * ‖x - y‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    have huAgg : ‖uAgg‖ ≤ (N : ℝ) * bMax * ‖x - y‖ := by
      refine le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity) ?_
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [uAgg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (N : ℝ) * ‖diagScale b (strategyAggregate (x - y))‖ ^ 2
          ≤ (N : ℝ) * (bMax * ‖strategyAggregate (x - y)‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_diagScale_le hbMax hb _) 2
        _ = (N : ℝ) * bMax ^ 2 * ‖strategyAggregate (x - y)‖ ^ 2 := by ring
        _ ≤ (N : ℝ) * bMax ^ 2 * ((N : ℝ) * ‖x - y‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left hagg_sq (by positivity)
        _ = ((N : ℝ) * bMax * ‖x - y‖) ^ 2 := by ring
    have huDiag : ‖uDiag‖ ≤ bMax * ‖x - y‖ := by
      refine le_of_sq_le_sq_nonneg (norm_nonneg _) (by positivity) ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_diagScale_le hbMax hb (x i - y i)) 2
    calc ‖pseudoGrad f x - pseudoGrad f y‖
        = ‖uAgg + uDiag‖ := by rw [hdiff]
      _ ≤ ‖uAgg‖ + ‖uDiag‖ := norm_add_le uAgg uDiag
      _ ≤ (N : ℝ) * bMax * ‖x - y‖ + bMax * ‖x - y‖ := add_le_add huAgg huDiag
      _ = ((N + 1 : ℝ) * bMax) * ‖x - y‖ := by ring
  localAgg_lipschitz i xi _ z₁ z₂ _ _ := by
    have hdiff : localAggOperator (cournotCost (c i) d b) xi z₁ -
        localAggOperator (cournotCost (c i) d b) xi z₂ = diagScale b (z₁ - z₂) := by
      ext l
      simp only [cournot_localAggOperator_eq, PiLp.sub_apply, PiLp.add_apply, diagScale_apply]
      ring
    rw [hdiff]
    exact norm_diagScale_le hbMax hb (z₁ - z₂)

/-- The Nash–Cournot pseudo-gradient operator is $b_{\min}$-strongly monotone on any joint
strategy set whenever $b_l \ge b_{\min} > 0$ for all markets $l$. -/
theorem cournot_pseudoGrad_isStronglyMonotoneOperatorOn {N m : ℕ}
    (c : Fin N → StrategySpace m) (d b : StrategySpace m) (X : Fin N → Set (StrategySpace m))
    {bMin : ℝ} (hbMin : 0 < bMin) (hb : ∀ l, bMin ≤ b l) :
    GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) bMin
      (pseudoGrad (fun i ↦ cournotCost (c i) d b)) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  let f := fun i ↦ cournotCost (c i) d b
  have hinner : inner ℝ (pseudoGrad f x - pseudoGrad f y) (x - y) =
      (∑ l : Fin m, b l * (strategyAggregate x l - strategyAggregate y l) ^ 2) +
        ∑ i : Fin N, ∑ l : Fin m, b l * (x i l - y i l) ^ 2 := by
    simp only [f, PiLp.inner_apply, PiLp.sub_apply, PiLp.add_apply, pseudoGrad_apply,
      cournot_pseudoGradComponent_eq, RCLike.inner_apply, conj_trivial]
    have hterm : ∀ i : Fin N, ∀ l : Fin m,
        (x i l - y i l) *
          ((c i l - d l + b l * (strategyAggregate x l + x i l)) -
            (c i l - d l + b l * (strategyAggregate y l + y i l))) =
        b l * ((strategyAggregate x l - strategyAggregate y l) * (x i l - y i l)) +
          b l * (x i l - y i l) ^ 2 := fun i l ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, sq]
    congr 1
    simp only [strategyAggregate_def, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_sub_distrib]
  have hfirst_nonneg :
      0 ≤ ∑ l : Fin m, b l * (strategyAggregate x l - strategyAggregate y l) ^ 2 := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    exact mul_nonneg (hbMin.le.trans (hb l)) (sq_nonneg _)
  have hsecond_ge : bMin * ‖x - y‖ ^ 2 ≤
      ∑ i : Fin N, ∑ l : Fin m, b l * (x i l - y i l) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    exact mul_le_mul_of_nonneg_right (hb l) (sq_nonneg _)
  linarith

/-- At a Nash equilibrium $\mathbf{x}^*$, the Nash–Cournot game satisfies Assumption 5
(`IsStronglyMonotoneGame`) with $h(x) = \frac{1}{2}\|x\|_2^2$ and modulus $\mu = b_{\min}$. -/
theorem cournot_isStronglyMonotoneGame {N m : ℕ} (c : Fin N → StrategySpace m)
    (d b : StrategySpace m) {aMin aMax bMin : ℝ} (hbMin : 0 < bMin) (hb : ∀ l, bMin ≤ b l)
    {xStar : JointStrategy N m}
    (hxStar : IsAggregativeNashEquilibrium (fun _ ↦ cournotBox aMin aMax)
      (fun i ↦ cournotCost (c i) d b) xStar) :
    IsStronglyMonotoneGame (fun _ ↦ cournotBox aMin aMax) (fun i ↦ cournotCost (c i) d b)
      cournotReg xStar bMin where
  mu_pos := hbMin
  monotone_ineq x hx := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hxx : x = xStar := by
        ext ⟨i, hi⟩
        omega
      rw [hxx]
      simp only [jointBregmanDiv_self, mul_zero, sub_self, inner_zero_right, le_rfl]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hxx : x = xStar := by
          ext i ⟨l, hl⟩
          omega
        rw [hxx]
        simp only [jointBregmanDiv_self, mul_zero, sub_self, inner_zero_right, le_rfl]
      · let i0 : Fin N := ⟨0, hN⟩
        let l0 : Fin m := ⟨0, hm⟩
        have hx' := mem_jointStrategySet.mp hx
        have ha : aMin ≤ aMax := (hx' i0 l0).1.trans (hx' i0 l0).2
        have hgame := cournot_isValidPayoffGame c d b ha (fun l ↦ hbMin.le.trans (hb l))
        have hvi := (isAggregativeNashEquilibrium_iff_isVariationalInequalitySol hgame).mp hxStar
        have hvi_le : 0 ≤ inner ℝ (pseudoGrad (fun i ↦ cournotCost (c i) d b) xStar) (x - xStar) :=
          hvi.inner_nonneg hx
        have hsm := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp
          (cournot_pseudoGrad_isStronglyMonotoneOperatorOn c d b
            (fun _ ↦ cournotBox aMin aMax) hbMin hb)) x hx xStar hvi.mem
        rw [inner_sub_left] at hsm
        rw [jointBregmanDiv_cournotReg]
        linarith

/-- For every $N \ge 1$, the uniform complete-graph weight sequence `lazyCompleteGraph N`
satisfies Assumption 1 (`IsValidGraphSequence`) with $\eta = 1 / (N + 1)$ and $B = 1$. -/
theorem lazyCompleteGraph_isValidGraphSequence {N : ℕ} (hN : 1 ≤ N) :
    IsValidGraphSequence (lazyCompleteGraph N) (1 / (N + 1 : ℝ)) 1 where
  one_le_N := hN
  eta_pos := by positivity
  eta_lt_one := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_lt_one (by linarith)]
    linarith
  one_le_B := le_rfl
  doublyStochastic k := by
    rw [mem_doublyStochastic_iff_sum]
    simp only [lazyCompleteGraph_apply]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun _ _ ↦ by positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [mul_inv_cancel₀ hN0]
  pos_weight_ge k i j _ := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    exact one_div_le_one_div_of_le hNpos (by linarith)
  union_stronglyConnected k := (isStronglyConnectedUnion_iff _ 1 k).mpr fun i j ↦ by
    refine ⟨1, fun r ↦ if r = 0 then i else j, rfl, rfl, fun r ↦ ?_⟩
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [lazyCompleteGraph_apply]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    exact one_div_pos.mpr hNpos

/-- Self-loop lower bound $\frac{1}{N + 1} \le \frac{1}{N}$ for `lazyCompleteGraph N`. -/
theorem lazyCompleteGraph_selfLoop_ge {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (i : Fin N) :
    1 / (N + 1 : ℝ) ≤ lazyCompleteGraph N k i i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  exact one_div_le_one_div_of_le hNpos (by linarith)

end CournotVerification

/-! ### 3. Concrete Joint Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitness

/-- Concrete $N = 2, m = 2$ intended-domain non-vacuity witness for the Nash–Cournot oligopoly
game with $a_{\min} = 2$, $a_{\max} = 10$, $b = (1, 1)$, $d = (10, 10)$, $c_0 = (3, 3)$,
$c_1 = (4, 4)$, and `lazyCompleteGraph 2`: all structural assumptions (`IsValidGraphSequence`,
`IsValidPayoffGame`, `IsLipschitzGame`, `IsStronglyMonotoneGame`) hold simultaneously and there
exists a unique aggregative Nash equilibrium (explicitly given by $x_0^* = (5/2, 5/2)$ and
$x_1^* = (2, 2)$). -/
theorem cournot_joint_intended_domain_witness :
    let X : Fin 2 → Set (StrategySpace 2) := fun _ ↦ cournotBox 2 10
    let c : Fin 2 → StrategySpace 2 :=
      fun i ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ if i = 0 then (3 : ℝ) else 4)
    let d : StrategySpace 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (10 : ℝ))
    let b : StrategySpace 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let f : Fin 2 → StrategySpace 2 → StrategySpace 2 → ℝ := fun i ↦ cournotCost (c i) d b
    let xStar : JointStrategy 2 2 :=
      WithLp.toLp 2 (fun i : Fin 2 ↦
        WithLp.toLp 2 (fun _ : Fin 2 ↦ if i = 0 then (5 / 2 : ℝ) else 2))
    IsValidGraphSequence (lazyCompleteGraph 2) (1 / (2 + 1 : ℝ)) 1 ∧
      IsValidPayoffGame X f ∧
      IsLipschitzGame X f ((2 + 1 : ℝ) * 1) (fun _ ↦ 1) 30 ∧
      IsStronglyMonotoneGame X f cournotReg xStar 1 ∧
      GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) 1 (pseudoGrad f) ∧
      ∃! x, IsAggregativeNashEquilibrium X f x := by
  intro X c d b f xStar
  have hgraph : IsValidGraphSequence (lazyCompleteGraph 2) (1 / (2 + 1 : ℝ)) 1 :=
    lazyCompleteGraph_isValidGraphSequence (by decide)
  have hpayoff : IsValidPayoffGame X f :=
    cournot_isValidPayoffGame c d b (by norm_num) (fun _ ↦ by norm_num)
  have hlip : IsLipschitzGame X f ((2 + 1 : ℝ) * 1) (fun _ ↦ 1) 30 :=
    cournot_isLipschitzGame c d b (by norm_num) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num)
  have hop : GameTheory.IsStronglyMonotoneOperatorOn (jointStrategySet X) 1 (pseudoGrad f) :=
    cournot_pseudoGrad_isStronglyMonotoneOperatorOn c d b X (by norm_num) (fun _ ↦ by norm_num)
  have hxStarMem : xStar ∈ jointStrategySet X := by
    rw [mem_jointStrategySet]
    intro i l
    fin_cases i <;> fin_cases l <;> norm_num [X, xStar]
  have hxStarVi :
      GameTheory.IsVariationalInequalitySol (jointStrategySet X) (pseudoGrad f) xStar := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨hxStarMem, fun y hy ↦ ?_⟩
    have hy' := mem_jointStrategySet.mp hy
    have hy00 : (2 : ℝ) ≤ y 0 0 := (hy' 0 0).1
    have hy01 : (2 : ℝ) ≤ y 0 1 := (hy' 0 1).1
    have hy10 : (2 : ℝ) ≤ y 1 0 := (hy' 1 0).1
    have hy11 : (2 : ℝ) ≤ y 1 1 := (hy' 1 1).1
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, pseudoGrad_apply,
      cournot_pseudoGradComponent_eq, strategyAggregate_def, PiLp.add_apply, RCLike.inner_apply,
      conj_trivial, f, c, d, b, xStar]
    norm_num
    linarith
  have hxStarNe : IsAggregativeNashEquilibrium X f xStar :=
    (isAggregativeNashEquilibrium_iff_isVariationalInequalitySol hpayoff).mpr hxStarVi
  have hsmGame : IsStronglyMonotoneGame X f cournotReg xStar 1 :=
    cournot_isStronglyMonotoneGame c d b (by norm_num) (fun _ ↦ by norm_num) hxStarNe
  have huniq : ∃! x, IsAggregativeNashEquilibrium X f x :=
    existsUnique_aggregativeNashEquilibrium_of_stronglyMonotone hpayoff (by norm_num) hop
  exact ⟨hgraph, hpayoff, hlip, hsmGame, hop, huniq⟩

private lemma cournotReg_strongConvexOn {m : ℕ} :
    StrongConvexOn (Set.univ : Set (StrategySpace m)) 1 cournotReg := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : StrategySpace m ↦ cournotReg x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x
    rw [cournotReg_def]
    ring
  rw [heq]
  exact convexOn_const 0 convex_univ

private lemma cournotReg_contDiff {m : ℕ} :
    ContDiff ℝ 1 (cournotReg : StrategySpace m → ℝ) := by
  have heq : (cournotReg : StrategySpace m → ℝ) = fun x ↦ (1 / 2 : ℝ) * inner ℝ x x := by
    ext x
    rw [cournotReg_def, real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

private noncomputable def rademacherVec : StrategySpace 2 :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

private noncomputable def rademacherLaw : MeasureTheory.Measure (StrategySpace 2) :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac rademacherVec +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-rademacherVec)

private lemma rademacherLaw_isProbabilityMeasure :
    MeasureTheory.IsProbabilityMeasure rademacherLaw := by
  refine ⟨?_⟩
  simp [rademacherLaw, ENNReal.inv_two_add_inv_two]

private lemma integrable_rademacherLaw {E : Type*} [NormedAddCommGroup E]
    (g : StrategySpace 2 → E) : MeasureTheory.Integrable g rademacherLaw := by
  have h1 : MeasureTheory.Integrable g
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac rademacherVec) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : MeasureTheory.Integrable g
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-rademacherVec)) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
  exact h1.add_measure h2

private lemma integral_rademacherLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : StrategySpace 2 → E) :
    ∫ ξ, g ξ ∂rademacherLaw = (1 / 2 : ℝ) • g rademacherVec + (1 / 2 : ℝ) • g (-rademacherVec) := by
  have h1 : MeasureTheory.Integrable g
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac rademacherVec) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : MeasureTheory.Integrable g
      ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-rademacherVec)) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [rademacherLaw, MeasureTheory.integral_add_measure h1 h2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp [one_div]

private lemma sampleLocalGrad_cournot_add_inner {m : ℕ} (c d b xi z ξ : StrategySpace m) :
    sampleLocalGrad (fun u σ ξ' ↦ cournotCost c d b u σ + inner ℝ ξ' u) xi z ξ =
      localAggOperator (cournotCost c d b) xi z + ξ := by
  have h1 : (fun u ↦ cournotCost c d b u z + inner ℝ ξ u) =
      fun u ↦ inner ℝ (c - (d - diagScale b z) + ξ) u := by
    ext u
    simp only [cournotCost_def, diagScale, inner_add_left, inner_sub_left]
  have h2 : (fun σ ↦ cournotCost c d b xi σ + inner ℝ ξ xi) =
      fun σ ↦ (inner ℝ c xi - inner ℝ d xi + inner ℝ ξ xi) + inner ℝ (diagScale b xi) σ := by
    ext σ
    simp only [cournotCost_def, diagScale, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    have hsum : ∑ l : Fin m, xi l * (b l * σ l) = ∑ l : Fin m, σ l * (b l * xi l) :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    linarith
  rw [sampleLocalGrad_def, localAggOperator_def, h1, h2, gradient_inner_left,
    gradient_const_add_inner_left, cournot_localAggOperator_eq]
  ext l
  simp only [PiLp.add_apply, PiLp.sub_apply, diagScale_apply]
  ring

private noncomputable def cournotStochStep
    (X : Fin 2 → Set (StrategySpace 2))
    (ψ : Fin 2 → StrategySpace 2 → StrategySpace 2 → StrategySpace 2 → ℝ)
    (W : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (α lam : ℕ → ℝ)
    (ξ : ℕ → Fin 2 → (ℕ × Fin 2 → StrategySpace 2) → StrategySpace 2)
    (xInit : JointStrategy 2 2) (ω : ℕ × Fin 2 → StrategySpace 2) :
    ℕ → JointStrategy 2 2 × (Fin 2 → StrategySpace 2) ×
      (Fin 2 → StrategySpace 2) × (Fin 2 → StrategySpace 2)
  | 0 =>
      let v1 : Fin 2 → StrategySpace 2 := xInit.ofLp
      let vHat2 : Fin 2 → StrategySpace 2 := algConsensus (W 1) v1
      let q1 : Fin 2 → StrategySpace 2 := fun i ↦
        sampleLocalGrad (ψ i) (xInit i) ((2 : ℝ) • vHat2 i) (ξ 1 i ω)
      (xInit, v1, q1, q1)
  | n + 1 =>
      let prev := cournotStochStep X ψ W α lam ξ xInit ω n
      let xk := prev.1
      let vk := prev.2.1
      let qk := prev.2.2.1
      let qkm1 := prev.2.2.2
      let vHatkp1 := algConsensus (W (n + 1)) vk
      let xkp1 := algStrategyUpdate X cournotReg (α (n + 1)) (lam (n + 1)) qk qkm1 xk
      let vkp1 := algAverageUpdate vHatkp1 xkp1.ofLp xk.ofLp
      let vHatkp2 := algConsensus (W (n + 2)) vkp1
      let qkp1 : Fin 2 → StrategySpace 2 := fun i ↦
        sampleLocalGrad (ψ i) (xkp1 i) ((2 : ℝ) • vHatkp2 i) (ξ (n + 2) i ω)
      (xkp1, vkp1, qkp1, qk)

private lemma continuous_cournotCost {m : ℕ} (c d b : StrategySpace m) :
    Continuous (fun p : StrategySpace m × StrategySpace m ↦ cournotCost c d b p.1 p.2) := by
  have hdiag : Continuous (fun y : StrategySpace m ↦ diagScale b y) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp (continuous_pi fun l ↦ ?_)
    exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) l)
  have heq : (fun p : StrategySpace m × StrategySpace m ↦ cournotCost c d b p.1 p.2) =
      fun p ↦ inner ℝ c p.1 - inner ℝ (d - diagScale b p.2) p.1 := by
    ext p
    exact cournotCost_def c d b p.1 p.2
  rw [heq]
  exact (continuous_const.inner continuous_fst).sub
    ((continuous_const.sub (hdiag.comp continuous_snd)).inner continuous_fst)

private lemma measurable_cournotStrategyUpdate {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (X : Fin 2 → Set (StrategySpace 2)) (hcomp : ∀ i, IsCompact (X i))
    (hconv : ∀ i, Convex ℝ (X i))
    (hne : ∀ i, (X i).Nonempty) {α lam : ℝ} (hα : 0 < α)
    {qCurr qPrev : Ω → Fin 2 → StrategySpace 2} {xCurr : Ω → JointStrategy 2 2}
    (hqCurr : @Measurable Ω (Fin 2 → StrategySpace 2) mΩ inferInstance qCurr)
    (hqPrev : @Measurable Ω (Fin 2 → StrategySpace 2) mΩ inferInstance qPrev)
    (hxCurr : @Measurable Ω (JointStrategy 2 2) mΩ inferInstance xCurr)
    (hx_mem : ∀ ω, xCurr ω ∈ jointStrategySet X) :
    @Measurable Ω (JointStrategy 2 2) mΩ inferInstance
      (fun ω ↦ algStrategyUpdate X cournotReg α lam (qCurr ω) (qPrev ω) (xCurr ω)) := by
  let _m : MeasurableSpace Ω := mΩ
  let _mDual : MeasurableSpace (StrongDual ℝ (StrategySpace 2)) := borel _
  have _hBorel : BorelSpace (StrongDual ℝ (StrategySpace 2)) := ⟨rfl⟩
  have h_eq : (fun ω ↦ algStrategyUpdate X cournotReg α lam (qCurr ω) (qPrev ω) (xCurr ω)) =
      WithLp.toLp 2 ∘ (fun ω i ↦ Optimization.bregmanProx (X i) cournotReg
        (innerSL ℝ ((1 + lam) • qCurr ω i - lam • qPrev ω i)) α⁻¹ (xCurr ω i)) := by
    funext ω
    apply PiLp.ext
    intro i
    exact algStrategyUpdate_apply X cournotReg α lam (qCurr ω) (qPrev ω) (xCurr ω) i
  rw [h_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ StrategySpace 2)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  have hsc : StrongConvexOn (X i) 1 (cournotReg : StrategySpace 2 → ℝ) :=
    ⟨hconv i, fun x _ y _ a b ha hb hab ↦
      cournotReg_strongConvexOn.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  have hv : Measurable (fun ω ↦ innerSL ℝ ((1 + lam) • qCurr ω i - lam • qPrev ω i)) := by
    have hvec : Measurable (fun ω ↦ (1 + lam) • qCurr ω i - lam • qPrev ω i) :=
      (((measurable_pi_apply i).comp hqCurr).const_smul (1 + lam)).sub
        (((measurable_pi_apply i).comp hqPrev).const_smul lam)
    exact (innerSL ℝ : StrategySpace 2 →L[ℝ]
      StrongDual ℝ (StrategySpace 2)).continuous.measurable.comp hvec
  have hy : Measurable (fun ω ↦ xCurr ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ StrategySpace 2) i).measurable.comp hxCurr
  exact Optimization.measurable_bregmanProx_comp (hcomp i) (hne i)
    cournotReg_contDiff.continuous.continuousOn hsc one_pos (inv_pos.mpr hα)
    (fun z _ ↦ cournotReg_contDiff.differentiable one_ne_zero z)
    (cournotReg_contDiff.continuous_fderiv one_ne_zero).continuousOn
    hv hy (fun ω ↦ (mem_jointStrategySet.mp (hx_mem ω)) i)

private lemma measurable_cournotSampleQ {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (c : Fin 2 → StrategySpace 2) (d b : StrategySpace 2)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    {xk : Ω → JointStrategy 2 2} {vk : Ω → Fin 2 → StrategySpace 2}
    {ξk : ∀ _ : Fin 2, Ω → StrategySpace 2}
    (hxk : @Measurable Ω (JointStrategy 2 2) mΩ inferInstance xk)
    (hvk : @Measurable Ω (Fin 2 → StrategySpace 2) mΩ inferInstance vk)
    (hξk : ∀ i, @Measurable Ω (StrategySpace 2) mΩ inferInstance (ξk i)) :
    @Measurable Ω (Fin 2 → StrategySpace 2) mΩ inferInstance (fun ω i ↦
      sampleLocalGrad (fun u σ ξ' ↦ cournotCost (c i) d b u σ + inner ℝ ξ' u)
        (xk ω i) ((2 : ℝ) • algConsensus W (vk ω) i) (ξk i ω)) := by
  let _m : MeasurableSpace Ω := mΩ
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun ω ↦ sampleLocalGrad
      (fun u σ ξ' ↦ cournotCost (c i) d b u σ + inner ℝ ξ' u)
      (xk ω i) ((2 : ℝ) • algConsensus W (vk ω) i) (ξk i ω)) =
      fun ω ↦ (c i - d + WithLp.toLp 2 (fun l ↦
        b l * (((2 : ℝ) • algConsensus W (vk ω) i) l + (xk ω i) l))) + ξk i ω := by
    funext ω
    rw [sampleLocalGrad_cournot_add_inner, cournot_localAggOperator_eq]
  rw [heq]
  have hcons : Measurable (fun ω ↦ (2 : ℝ) • algConsensus W (vk ω) i) := by
    refine Measurable.const_smul ?_ (2 : ℝ)
    simp only [algConsensus_def]
    exact Finset.measurable_sum _ fun j _ ↦ ((measurable_pi_apply j).comp hvk).const_smul (W i j)
  have hxi : Measurable (fun ω ↦ xk ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ StrategySpace 2) i).measurable.comp hxk
  have hterm : Measurable (fun ω ↦ WithLp.toLp 2 (fun l ↦
      b l * (((2 : ℝ) • algConsensus W (vk ω) i) l + (xk ω i) l))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun l ↦ ?_)
    exact (((PiLp.continuous_apply 2 _ l).measurable.comp hcons).add
      ((PiLp.continuous_apply 2 _ l).measurable.comp hxi)).const_mul (b l)
  exact ((measurable_const.add hterm).add (hξk i))

private lemma measurable_cournotAverageUpdate {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    {vk : Ω → Fin 2 → StrategySpace 2} {xNext xCurr : Ω → JointStrategy 2 2}
    (hvk : @Measurable Ω (Fin 2 → StrategySpace 2) mΩ inferInstance vk)
    (hxNext : @Measurable Ω (JointStrategy 2 2) mΩ inferInstance xNext)
    (hxCurr : @Measurable Ω (JointStrategy 2 2) mΩ inferInstance xCurr) :
    @Measurable Ω (Fin 2 → StrategySpace 2) mΩ inferInstance (fun ω ↦
      algAverageUpdate (algConsensus W (vk ω)) (xNext ω).ofLp (xCurr ω).ofLp) := by
  let _m : MeasurableSpace Ω := mΩ
  refine Measurable.of_eval fun i ↦ ?_
  have hcons : Measurable (fun ω ↦ algConsensus W (vk ω) i) := by
    simp only [algConsensus_def]
    exact Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp hvk).const_smul (W i j)
  have hxn : Measurable (fun ω ↦ xNext ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ StrategySpace 2) i).measurable.comp hxNext
  have hxc : Measurable (fun ω ↦ xCurr ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ StrategySpace 2) i).measurable.comp hxCurr
  have hres : @Measurable Ω (StrategySpace 2) _m inferInstance
      (fun ω ↦ algConsensus W (vk ω) i + (xNext ω).ofLp i - (xCurr ω).ofLp i) :=
    (hcons.add hxn).sub hxc
  have h_eq : (fun ω ↦ algAverageUpdate (algConsensus W (vk ω)) (xNext ω).ofLp (xCurr ω).ofLp i) =
      fun ω ↦ algConsensus W (vk ω) i + (xNext ω).ofLp i - (xCurr ω).ofLp i := by
    funext ω
    exact algAverageUpdate_def (algConsensus W (vk ω)) (xNext ω).ofLp (xCurr ω).ofLp i
  rw [h_eq]
  exact hres

/-- End-to-end concrete $N = 2, m = 2$ stochastic Nash–Cournot intended-domain witness
instantiating Eq. (1), Assumption 4 (`IsStochasticSampleGame`), `StochasticAlgModel`,
Theorem 1 (`theorem1_optimal_convergence_rate`), and Corollary 1
(`corollary1_iteration_complexity`) under standard Lean axioms. -/
theorem cournot_stochastic_intended_domain_witness :
    let X : Fin 2 → Set (StrategySpace 2) := fun _ ↦ cournotBox 2 10
    let c : Fin 2 → StrategySpace 2 :=
      fun i ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ if i = 0 then (3 : ℝ) else 4)
    let d : StrategySpace 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (10 : ℝ))
    let b : StrategySpace 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let f : Fin 2 → StrategySpace 2 → StrategySpace 2 → ℝ := fun i ↦ cournotCost (c i) d b
    let xStar : JointStrategy 2 2 :=
      WithLp.toLp 2 (fun i : Fin 2 ↦
        WithLp.toLp 2 (fun _ : Fin 2 ↦ if i = 0 then (5 / 2 : ℝ) else 2))
    let W := lazyCompleteGraph 2
    let η : ℝ := 1 / (2 + 1 : ℝ)
    let B : ℕ := 1
    let L : ℝ := (2 + 1 : ℝ) * 1
    let Lf : Fin 2 → ℝ := fun _ ↦ 1
    let μ : ℝ := 1
    let c₀ : ℝ := 4 * L / μ
    let α : ℕ → ℝ := fun k ↦ 1 / (μ * ((k : ℝ) + c₀ - 1))
    let lam : ℕ → ℝ :=
      fun k ↦ ((k : ℝ) + c₀ - 1) ^ 2 / (((k : ℝ) + c₀ + 1) * ((k : ℝ) + c₀ - 2))
    let ν : Fin 2 → ℝ := fun _ ↦ 2
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (ℱ : MeasureTheory.Filtration ℕ mΩ)
      (ψ : Fin 2 → StrategySpace 2 → StrategySpace 2 → StrategySpace 2 → ℝ)
      (law : Fin 2 → MeasureTheory.Measure (StrategySpace 2))
      (ξ : ℕ → Fin 2 → Ω → StrategySpace 2)
      (qSample : ℕ → Ω → Fin 2 → StrategySpace 2)
      (x : ℕ → Ω → JointStrategy 2 2)
      (v vHat : ℕ → Ω → Fin 2 → StrategySpace 2),
      StochasticAlgModel P ℱ X f cournotReg W α lam (fun _ ↦ 2) ψ law ξ qSample x v vHat ν ∧
        IsValidGraphSequence W η B ∧
        (∀ k i, η ≤ W k i i) ∧
        IsValidPayoffGame X f ∧
        IsLipschitzGame X f L Lf
          ((2 : ℝ) * consensusConstant 2 η B (totalStrategyBound X) + totalStrategyBound X) ∧
        StrongConvexOn Set.univ 1 (cournotReg : StrategySpace 2 → ℝ) ∧
        ContDiff ℝ 1 (cournotReg : StrategySpace 2 → ℝ) ∧
        IsStronglyMonotoneGame X f cournotReg xStar μ ∧
        (∀ t : ℕ, 1 ≤ t →
          ∫ ω, jointBregmanDiv cournotReg (x (t + 1) ω) xStar ∂P ≤
            2 * (c₀ + 2) * (c₀ + 1) * (∫ ω, jointBregmanDiv cournotReg (x 1 ω) xStar ∂P) /
              (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
            8 * ((∑ i : Fin 2, (ν i) ^ 2) + thmC1 X Lf L μ η B) /
              (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
            2 * c₀ * (c₀ + 1) * thmCe X Lf η B /
              (μ * (c₀ - 1) * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
            8 * (thmC2 X f Lf η B ν + 4 * ∑ i : Fin 2, (ν i) ^ 2) * (t : ℝ) /
              (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 1 ≤ t →
          max (32 * (L * Real.sqrt (∫ ω, jointBregmanDiv cournotReg (x 1 ω) xStar ∂P) /
              (μ * Real.sqrt ε)))
            (max (32 * (Real.sqrt ((∑ i : Fin 2, (ν i) ^ 2) + thmC1 X Lf L μ η B) /
                (μ * Real.sqrt ε)))
              (max (8 * Real.sqrt (thmCe X Lf η B) * (Real.sqrt L / (μ * Real.sqrt ε)))
                (32 * ((thmC2 X f Lf η B ν + 4 * ∑ i : Fin 2, (ν i) ^ 2) / (μ ^ 2 * ε))))) ≤
            (t : ℝ) →
          ∫ ω, jointBregmanDiv cournotReg (x (t + 1) ω) xStar ∂P ≤ ε) := by
  intro X c d b f xStar W η B L Lf μ c₀ α lam ν
  have hdet := cournot_joint_intended_domain_witness
  rcases hdet with ⟨hgraph, hgame, _, hsmGame, _, _⟩
  have hC_nn : 0 ≤ consensusConstant 2 η B (totalStrategyBound X) :=
    consensusConstant_nonneg hgraph (totalStrategyBound_nonneg hgame)
  have hMH_nn : 0 ≤ totalStrategyBound X := totalStrategyBound_nonneg hgame
  have hR_nn : 0 ≤ (2 : ℝ) * consensusConstant 2 η B (totalStrategyBound X) +
      totalStrategyBound X := by
    positivity
  have hlip := cournot_isLipschitzGame c d b (aMin := 2) (aMax := 10) (bMax := 1)
    (by norm_num) (fun _ ↦ ⟨by norm_num, by norm_num⟩) hR_nn
  have hself : ∀ k i, η ≤ W k i i := fun k i ↦ lazyCompleteGraph_selfLoop_ge (by decide) k i
  have hh_sc : StrongConvexOn Set.univ 1 (cournotReg : StrategySpace 2 → ℝ) :=
    cournotReg_strongConvexOn
  have hh_diff : ContDiff ℝ 1 (cournotReg : StrategySpace 2 → ℝ) := cournotReg_contDiff
  have hxStarMem : xStar ∈ jointStrategySet X := by
    rw [mem_jointStrategySet]
    intro i l
    fin_cases i <;> fin_cases l <;> norm_num [X, xStar]
  let Ω := ℕ × Fin 2 → StrategySpace 2
  let mΩ : MeasurableSpace Ω := inferInstance
  have : ∀ _ : ℕ × Fin 2, MeasureTheory.IsProbabilityMeasure rademacherLaw :=
    fun _ ↦ rademacherLaw_isProbabilityMeasure
  let P : MeasureTheory.Measure Ω := MeasureTheory.Measure.infinitePi (fun _ ↦ rademacherLaw)
  have hP : MeasureTheory.IsProbabilityMeasure P := inferInstance
  let res : ∀ k : ℕ, Ω → ({p : ℕ × Fin 2 // p.1 < k} → StrategySpace 2) :=
    fun k ω p ↦ ω p.1
  let ℱ : MeasureTheory.Filtration ℕ mΩ :=
    { seq := fun k ↦ MeasurableSpace.comap (res k) inferInstance
      mono' := by
        intro i j hij
        have hcomp : res i = (fun g : {p : ℕ × Fin 2 // p.1 < j} → StrategySpace 2 ↦
            fun p : {p : ℕ × Fin 2 // p.1 < i} ↦ g ⟨p.1, lt_of_lt_of_le p.2 hij⟩) ∘ res j := rfl
        have hm : @Measurable Ω ({p : ℕ × Fin 2 // p.1 < i} → StrategySpace 2)
            (MeasurableSpace.comap (res j) inferInstance) inferInstance (res i) := by
          rw [hcomp]
          exact (Measurable.of_eval fun p ↦ measurable_pi_apply _).comp
            (@comap_measurable Ω ({p : ℕ × Fin 2 // p.1 < j} → StrategySpace 2)
              inferInstance (res j))
        exact hm.comap_le
      le' := fun k ↦ (Measurable.of_eval fun p ↦ measurable_pi_apply p.1).comap_le }
  let ψ : ∀ i : Fin 2, StrategySpace 2 → StrategySpace 2 → StrategySpace 2 → ℝ :=
    fun i xi σ ξ' ↦ f i xi σ + inner ℝ ξ' xi
  let law : ∀ _ : Fin 2, MeasureTheory.Measure (StrategySpace 2) := fun _ ↦ rademacherLaw
  let ξ : ℕ → ∀ _ : Fin 2, Ω → StrategySpace 2 := fun k i ω ↦ ω (k, i)
  let xInit : JointStrategy 2 2 := xStar
  let st := cournotStochStep X ψ W α lam ξ xInit
  let x : ℕ → Ω → JointStrategy 2 2 := fun k ω ↦
    match k with
    | 0 => xInit
    | n + 1 => (st ω n).1
  let v : ℕ → Ω → Fin 2 → StrategySpace 2 := fun k ω ↦
    match k with
    | 0 => xInit.ofLp
    | n + 1 => (st ω n).2.1
  let qSample : ℕ → Ω → Fin 2 → StrategySpace 2 := fun k ω ↦
    match k with
    | 0 => (st ω 0).2.2.1
    | n + 1 => (st ω n).2.2.1
  let vHat : ℕ → Ω → Fin 2 → StrategySpace 2 := fun k ω ↦
    match k with
    | 0 => algConsensus (W 1) xInit.ofLp
    | 1 => algConsensus (W 1) xInit.ofLp
    | n + 2 => algConsensus (W (n + 1)) (v (n + 1) ω)
  have : MeasureTheory.IsProbabilityMeasure rademacherLaw := rademacherLaw_isProbabilityMeasure
  have hsample_game : IsStochasticSampleGame X f (fun _ ↦ 2) ψ law ν := by
    refine
      { law_prob := fun _ ↦ rademacherLaw_isProbabilityMeasure
        nu_pos := fun _ ↦ by norm_num [ν]
        psi_measurable := fun i ↦ ?_
        psi_diff_x := fun i xi _ σ ξ' ↦ ?_
        psi_diff_sigma := fun i xi _ σ ξ' ↦ ?_
        cost_eq_integral := fun i xi _ σ ↦ ?_
        sampleGrad_memLp := fun i xi _ z ↦ ?_
        sampleGrad_unbiased := fun i xi _ z ↦ ?_
        sampleGrad_var_le := fun i xi _ z ↦ ?_ }
    · have hcont : Continuous (fun q : (StrategySpace 2 × StrategySpace 2) × StrategySpace 2 ↦
          ψ i q.1.1 q.1.2 q.2) :=
        ((continuous_cournotCost (c i) d b).comp continuous_fst).add
          (continuous_snd.inner continuous_fst.fst)
      exact hcont.measurable
    · have hfn : (fun u ↦ ψ i u σ ξ') =
          fun u ↦ inner ℝ (c i - (d - diagScale b σ) + ξ') u := by
        ext u
        simp only [ψ, f, cournotCost_def, diagScale, inner_add_left, inner_sub_left]
      rw [hfn]
      exact (innerSL ℝ _).differentiableAt
    · have hfn : (fun s ↦ ψ i xi s ξ') =
          fun s ↦ (inner ℝ (c i) xi - inner ℝ d xi + inner ℝ ξ' xi) +
            inner ℝ (diagScale b xi) s := by
        ext s
        simp only [ψ, f, cournotCost_def, diagScale, inner_sub_left, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        have hsum : ∑ l : Fin 2, xi l * (b l * s l) = ∑ l : Fin 2, s l * (b l * xi l) :=
          Finset.sum_congr rfl fun l _ ↦ by ring
        linarith
      rw [hfn]
      exact (innerSL ℝ _).differentiableAt.const_add _
    · rw [integral_rademacherLaw]
      simp only [ψ, inner_neg_left, smul_eq_mul]
      ring
    · have hfn : (fun ξ' ↦ sampleLocalGrad (ψ i) xi z ξ') =
          fun ξ' ↦ localAggOperator (f i) xi z + ξ' := by
        funext ξ'
        exact sampleLocalGrad_cournot_add_inner (c i) d b xi z ξ'
      rw [hfn]
      have hae : ∀ᵐ ξ' ∂rademacherLaw, ξ' = rademacherVec ∨ ξ' = -rademacherVec := by
        rw [MeasureTheory.ae_iff]
        simp [rademacherLaw]
      refine MeasureTheory.MemLp.of_bound
        ((continuous_const.add continuous_id).measurable.aestronglyMeasurable)
        (‖localAggOperator (f i) xi z‖ + ‖rademacherVec‖) (hae.mono fun ξ' hξ' ↦ ?_)
      rcases hξ' with rfl | rfl
      · exact norm_add_le _ _
      · simpa [norm_neg] using norm_add_le (localAggOperator (f i) xi z) (-rademacherVec)
    · have hfn : (fun ξ' ↦ sampleLocalGrad (ψ i) xi z ξ') =
          fun ξ' ↦ localAggOperator (f i) xi z + ξ' := by
        funext ξ'
        exact sampleLocalGrad_cournot_add_inner (c i) d b xi z ξ'
      rw [hfn, integral_rademacherLaw]
      simp only [smul_add, smul_neg]
      module
    · have hfn : (fun ξ' ↦ ‖sampleLocalGrad (ψ i) xi z ξ' - localAggOperator (f i) xi z‖ ^ 2) =
          fun ξ' ↦ ‖ξ'‖ ^ 2 := by
        funext ξ'
        rw [sampleLocalGrad_cournot_add_inner, add_sub_cancel_left]
      rw [hfn, integral_rademacherLaw, smul_eq_mul, smul_eq_mul, norm_neg]
      have hnorm : ‖rademacherVec‖ ^ 2 = (2 : ℝ) := by
        rw [PiLp.norm_sq_eq_of_L2]
        norm_num [rademacherVec, Fin.sum_univ_two]
      rw [hnorm]
      norm_num [ν]
  have htraj : ∀ ω, AlgTrajectory X cournotReg W α lam (fun k i ↦ qSample k ω i)
      (fun k ↦ x k ω) (fun k i ↦ v k ω i) (fun k i ↦ vHat k ω i) := by
    intro ω
    refine
      { init_mem := hxStarMem
        init_x := rfl
        init_vHat := rfl
        init_v := fun _ ↦ rfl
        init_q := rfl
        consensus_step := fun k hk ↦ ?_
        strategy_step := fun k hk ↦ ?_
        average_step := fun k hk ↦ ?_ }
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rcases n with _ | m <;> rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rfl
  have hx_mem : ∀ k ω, x k ω ∈ jointStrategySet X :=
    fun k ω ↦ algTrajectory_mem_jointStrategySet (htraj ω) hgame hh_diff k
  have hα_pos : ∀ k ≥ 1, 0 < α k := by
    intro k hk
    have hc0_eq : c₀ = 12 := by norm_num [c₀, L, μ]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [α]
    rw [hc0_eq]
    have hden : (0 : ℝ) < μ * ((k : ℝ) + 12 - 1) := by
      have : (0 : ℝ) < (k : ℝ) + 12 - 1 := by linarith
      norm_num [μ]
      linarith
    exact div_pos one_pos hden
  have hξ_meas_lt : ∀ r s : ℕ, r < s → ∀ i : Fin 2,
      @Measurable Ω (StrategySpace 2) (ℱ s) inferInstance (ξ r i) := by
    intro r s hrs i
    have hcomp : ξ r i =
        (fun g : {p : ℕ × Fin 2 // p.1 < s} → StrategySpace 2 ↦ g ⟨(r, i), hrs⟩) ∘ res s := rfl
    rw [hcomp]
    exact (measurable_pi_apply ⟨(r, i), hrs⟩).comp
      (@comap_measurable Ω ({p : ℕ × Fin 2 // p.1 < s} → StrategySpace 2) inferInstance (res s))
  have hstep_meas : ∀ n : ℕ,
      @Measurable Ω (JointStrategy 2 2) (ℱ (n + 1)) inferInstance (fun ω ↦ (st ω n).1) ∧
      @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 1)) inferInstance
        (fun ω ↦ (st ω n).2.1) ∧
      @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 2)) inferInstance
        (fun ω ↦ (st ω n).2.2.1) ∧
      @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 2)) inferInstance
        (fun ω ↦ (st ω n).2.2.2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨measurable_const, measurable_const, ?_, ?_⟩
      · exact measurable_cournotSampleQ (ℱ 2) c d b (W 1)
          measurable_const measurable_const (fun i ↦ hξ_meas_lt 1 2 (by decide) i)
      · exact measurable_cournotSampleQ (ℱ 2) c d b (W 1)
          measurable_const measurable_const (fun i ↦ hξ_meas_lt 1 2 (by decide) i)
    | succ n ih =>
      rcases ih with ⟨hxk_m, hvk_m, hqk_m, hqkm1_m⟩
      have hxk_m' : @Measurable Ω (JointStrategy 2 2) (ℱ (n + 2)) inferInstance
          (fun ω ↦ (st ω n).1) :=
        hxk_m.mono (ℱ.mono (by omega)) le_rfl
      have hvk_m' : @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 2)) inferInstance
          (fun ω ↦ (st ω n).2.1) :=
        hvk_m.mono (ℱ.mono (by omega)) le_rfl
      have hxkp1_m : @Measurable Ω (JointStrategy 2 2) (ℱ (n + 2)) inferInstance
          (fun ω ↦ (st ω (n + 1)).1) := by
        simpa [st, cournotStochStep] using measurable_cournotStrategyUpdate (ℱ (n + 2)) X
          hgame.compact hgame.convex_set hgame.nonempty (hα_pos (n + 1) (by omega))
          hqk_m hqkm1_m hxk_m' (fun ω ↦ hx_mem (n + 1) ω)
      have hvkp1_m : @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 2)) inferInstance
          (fun ω ↦ (st ω (n + 1)).2.1) := by
        simpa [st, cournotStochStep] using
          measurable_cournotAverageUpdate (ℱ (n + 2)) (W (n + 1)) hvk_m' hxkp1_m hxk_m'
      have hqkp1_m : @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 3)) inferInstance
          (fun ω ↦ (st ω (n + 1)).2.2.1) := by
        have hx_m3 := hxkp1_m.mono (ℱ.mono (by omega : n + 2 ≤ n + 3)) le_rfl
        have hv_m3 := hvkp1_m.mono (ℱ.mono (by omega : n + 2 ≤ n + 3)) le_rfl
        simpa [st, cournotStochStep] using measurable_cournotSampleQ (ℱ (n + 3)) c d b (W (n + 2))
          hx_m3 hv_m3 (fun i ↦ hξ_meas_lt (n + 2) (n + 3) (by omega) i)
      have hqk_m3 : @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (n + 3)) inferInstance
          (fun ω ↦ (st ω (n + 1)).2.2.2) :=
        hqk_m.mono (ℱ.mono (by omega : n + 2 ≤ n + 3)) le_rfl
      exact ⟨hxkp1_m, hvkp1_m, hqkp1_m, hqk_m3⟩
  have hmodel : StochasticAlgModel P ℱ X f cournotReg W α lam (fun _ ↦ 2) ψ law ξ
      qSample x v vHat ν :=
    { sample_game := hsample_game
      traj := htraj
      xi_measurable := fun k _ i ↦ measurable_pi_apply (k, i)
      xi_law := fun k _ i ↦ MeasureTheory.Measure.infinitePi_map_eval _ (k, i)
      xi_indep := fun k _ i ↦ by
        have hind := ProbabilityTheory.iIndepFun_infinitePi
          (P := fun _ : ℕ × Fin 2 ↦ rademacherLaw) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
        have hdisj : Disjoint ({(k, i)} : Set (ℕ × Fin 2)) {p : ℕ × Fin 2 | p.1 < k} :=
          Set.disjoint_singleton_left.mpr (by simp)
        have hset := hind.indepFun_set {(k, i)} {p : ℕ × Fin 2 | p.1 < k} hdisj
          (fun p ↦ measurable_pi_apply p)
        have hξ_eq : ξ k i =
            (fun g : ({(k, i)} : Set (ℕ × Fin 2)) → StrategySpace 2 ↦ g ⟨(k, i), rfl⟩) ∘
              (fun ω (q : ({(k, i)} : Set (ℕ × Fin 2))) ↦ ω q.1) := rfl
        rw [hξ_eq]
        exact hset.comp (measurable_pi_apply ⟨(k, i), rfl⟩) measurable_id
      qSample_eq := fun k hk ω i ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rcases n with _ | m <;> rfl
      x_adapted := fun k hk ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact (hstep_meas n).1.stronglyMeasurable
      vHat_adapted := fun k hk i ↦ by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rcases n with _ | m
        · have hv1 : (fun ω ↦ vHat (0 + 1 + 1) ω i) =
              fun _ ↦ algConsensus (W 1) xInit.ofLp i := rfl
          rw [hv1]
          exact MeasureTheory.stronglyMeasurable_const
        · have hvm : @Measurable Ω (Fin 2 → StrategySpace 2) (ℱ (m + 2)) inferInstance
              (fun ω ↦ (st ω (m + 1)).2.1) := (hstep_meas (m + 1)).2.1
          have hveq : (fun ω ↦ vHat ((m + 1) + 1 + 1) ω i) =
              fun ω ↦ algConsensus (W (m + 2)) (st ω (m + 1)).2.1 i := rfl
          have hcons : @Measurable Ω (StrategySpace 2) (ℱ (m + 2)) inferInstance
              (fun ω ↦ algConsensus (W (m + 2)) (st ω (m + 1)).2.1 i) := by
            let _m : MeasurableSpace Ω := ℱ (m + 2)
            simp only [algConsensus_def]
            exact Finset.measurable_sum _ fun j _ ↦
              ((measurable_pi_apply j).comp hvm).const_smul (W (m + 2) i j)
          rw [hveq]
          exact hcons.stronglyMeasurable }
  have hμL : μ ≤ L := by norm_num [μ, L]
  have hν_nn : ∀ i, 0 ≤ ν i := fun _ ↦ by norm_num [ν]
  have hthm1 : ∀ t : ℕ, 1 ≤ t →
      ∫ ω, jointBregmanDiv cournotReg (x (t + 1) ω) xStar ∂P ≤
        2 * (c₀ + 2) * (c₀ + 1) * (∫ ω, jointBregmanDiv cournotReg (x 1 ω) xStar ∂P) /
          (((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
        8 * ((∑ i : Fin 2, (ν i) ^ 2) + thmC1 X Lf L μ η B) /
          (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
        2 * c₀ * (c₀ + 1) * thmCe X Lf η B /
          (μ * (c₀ - 1) * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) +
        8 * (thmC2 X f Lf η B ν + 4 * ∑ i : Fin 2, (ν i) ^ 2) * (t : ℝ) /
          (μ ^ 2 * ((t : ℝ) + c₀ + 1) * ((t : ℝ) + c₀)) :=
    fun t ht ↦ theorem1_optimal_convergence_rate hmodel hgraph hself hgame hlip hh_sc hh_diff
      hxStarMem hsmGame hμL hν_nn rfl (fun _ ↦ rfl) (fun _ ↦ rfl) ht
  have hcor1 : ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 1 ≤ t →
      max (32 * (L * Real.sqrt (∫ ω, jointBregmanDiv cournotReg (x 1 ω) xStar ∂P) /
          (μ * Real.sqrt ε)))
        (max (32 * (Real.sqrt ((∑ i : Fin 2, (ν i) ^ 2) + thmC1 X Lf L μ η B) /
            (μ * Real.sqrt ε)))
          (max (8 * Real.sqrt (thmCe X Lf η B) * (Real.sqrt L / (μ * Real.sqrt ε)))
            (32 * ((thmC2 X f Lf η B ν + 4 * ∑ i : Fin 2, (ν i) ^ 2) / (μ ^ 2 * ε))))) ≤
        (t : ℝ) →
      ∫ ω, jointBregmanDiv cournotReg (x (t + 1) ω) xStar ∂P ≤ ε :=
    fun ε hε t ht ht_ge ↦ corollary1_iteration_complexity hmodel hgraph hself hgame hlip hh_sc
      hh_diff hxStarMem hsmGame hμL hν_nn rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hε ht ht_ge
  exact ⟨Ω, mΩ, P, hP, ℱ, ψ, law, ξ, qSample, x, v, vHat, hmodel, hgraph, hself, hgame, hlip,
    hh_sc, hh_diff, hsmGame, hthm1, hcor1⟩

end IntendedDomainWitness

end Papers.arxiv_2205_07003

