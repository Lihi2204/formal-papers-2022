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

public import Papers.arxiv_2205_07003.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Strong

/-!
# Nash–Cournot Oligopoly Simulation Model and Structural Verification

Formalization of the Section 5 Nash–Cournot oligopoly model, verification of
the expected-payoff, Lipschitz, strong-monotonicity, and doubly stochastic graph conditions, and a
concrete $N = 2, m = 2$ intended-domain non-vacuity witness under standard Lean axioms.

## Main declarations

- Model definitions: `cournotCost`, `cournotBox`, `cournotReg`, `lazyCompleteGraph`.
- Bregman divergence identities: `bregmanDiv_cournotReg`, `jointBregmanDiv_cournotReg`.
- Operator & hypothesis verification: `cournot_localAggOperator_eq`,
  `cournot_pseudoGradComponent_eq`, `cournot_isValidPayoffGame`, `cournot_isLipschitzGame`,
  `cournot_pseudoGrad_isStronglyMonotoneOperatorOn`, `cournot_isStronglyMonotoneGame`,
  `lazyCompleteGraph_isValidGraphSequence`.
- Concrete intended-domain witness: `cournot_joint_intended_domain_witness`.

## Source correspondence

- `arXiv:2205.07003`, Section 5:
  - Expected production-minus-revenue cost
    $f_i(x_i, \sigma) = c_i^\top x_i - (d - B\sigma)^\top x_i$,
    capacity box $X_i = [a_{\min}, a_{\max}]^m$, and quadratic potential
    $h(x) = \frac{1}{2}\|x\|_2^2$: `cournotCost`, `cournotBox`, `cournotReg`.
  - Pseudo-gradient formula $F_i(x_i, z) = c_i - d + B(z + x_i)$ and
    $\phi_i(\mathbf{x}) = c_i - d + B(\sigma(\mathbf{x}) + x_i)$:
    `cournot_localAggOperator_eq`, `cournot_pseudoGradComponent_eq`.
  - Verification of Assumptions 1, 2, 3, and 5 and equilibrium existence/uniqueness on a
    concrete $N = 2, m = 2$ instance: `cournot_isValidPayoffGame`, `cournot_isLipschitzGame`,
    `cournot_isStronglyMonotoneGame`, `lazyCompleteGraph_isValidGraphSequence`,
    `cournot_joint_intended_domain_witness`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2205_07003

/-! ### 1. Nash–Cournot Model Definitions -/

section CournotDefinitions

/-- Expected cost function $f_i(x_i, \sigma) = c_i^\top x_i - (d - B \sigma)^\top x_i$ for the
Nash–Cournot oligopoly game. -/
@[expose] noncomputable def cournotCost {m : ℕ} (c d b : StrategySpace m)
    (xi σ : StrategySpace m) : ℝ :=
  inner ℝ c xi - inner ℝ (d - WithLp.toLp 2 (fun l ↦ b l * σ l)) xi

/-- Definitional unfolding of `cournotCost`. -/
theorem cournotCost_def {m : ℕ} (c d b : StrategySpace m) (xi σ : StrategySpace m) :
    cournotCost c d b xi σ = inner ℝ c xi - inner ℝ (d - WithLp.toLp 2 (fun l ↦ b l * σ l)) xi :=
  rfl

/-- Box capacity constraint set $X_i = [a_{\min}, a_{\max}]^m \subseteq \mathbb{R}^m$. -/
@[expose] def cournotBox {m : ℕ} (aMin aMax : ℝ) : Set (StrategySpace m) :=
  {x | ∀ l, x l ∈ Set.Icc aMin aMax}

/-- Definitional unfolding of `cournotBox`. -/
theorem cournotBox_def {m : ℕ} (aMin aMax : ℝ) :
    cournotBox (m := m) aMin aMax = {x | ∀ l, x l ∈ Set.Icc aMin aMax} :=
  rfl

@[simp, grind =]
theorem mem_cournotBox {m : ℕ} {aMin aMax : ℝ} {x : StrategySpace m} :
    x ∈ cournotBox aMin aMax ↔ ∀ l, x l ∈ Set.Icc aMin aMax :=
  Iff.rfl

/-- Euclidean distance-generating potential $h(x) = \frac{1}{2} \|x\|_2^2$. -/
@[expose] noncomputable def cournotReg {m : ℕ} (x : StrategySpace m) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `cournotReg`. -/
theorem cournotReg_def {m : ℕ} (x : StrategySpace m) :
    cournotReg x = (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

private theorem cournotReg_eq {m : ℕ} :
    (cournotReg : StrategySpace m → ℝ) = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
  rfl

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
@[expose] noncomputable def lazyCompleteGraph (N : ℕ) : ℕ → Matrix (Fin N) (Fin N) ℝ :=
  fun _ _ _ ↦ 1 / (N : ℝ)

/-- Definitional unfolding of `lazyCompleteGraph`. -/
theorem lazyCompleteGraph_def (N : ℕ) :
    lazyCompleteGraph N = fun _ _ _ ↦ 1 / (N : ℝ) :=
  rfl

@[simp, grind =]
theorem lazyCompleteGraph_apply (N k : ℕ) (i j : Fin N) :
    lazyCompleteGraph N k i j = 1 / (N : ℝ) :=
  rfl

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
  contDiff_cost i := by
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
    refine ContDiff.sum fun l _ ↦ ?_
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
        have ha : aMin ≤ aMax := (hx i0 l0).1.trans (hx i0 l0).2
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
  selfLoop_ge k i := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    exact one_div_le_one_div_of_le hNpos (by linarith)
  pos_weight_ge k i j _ := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    exact one_div_le_one_div_of_le hNpos (by linarith)
  union_stronglyConnected k i j := by
    refine ⟨1, fun r ↦ if r = 0 then i else j, rfl, rfl, fun r ↦ ?_⟩
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [lazyCompleteGraph_apply]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    exact one_div_pos.mpr hNpos

end CournotVerification

/-! ### 3. Concrete Joint Intended-Domain Non-Vacuity Witness -/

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
    intro i l
    fin_cases i <;> fin_cases l <;> norm_num [X, xStar]
  have hxStarVi :
      GameTheory.IsVariationalInequalitySol (jointStrategySet X) (pseudoGrad f) xStar := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨hxStarMem, fun y hy ↦ ?_⟩
    have hy00 : (2 : ℝ) ≤ y 0 0 := (hy 0 0).1
    have hy01 : (2 : ℝ) ≤ y 0 1 := (hy 0 1).1
    have hy10 : (2 : ℝ) ≤ y 1 0 := (hy 1 0).1
    have hy11 : (2 : ℝ) ≤ y 1 1 := (hy 1 1).1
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

end IntendedDomainWitness

end Papers.arxiv_2205_07003
