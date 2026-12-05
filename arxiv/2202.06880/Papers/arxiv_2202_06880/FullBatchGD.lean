module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos E. Nikolakakis, Farzin
   Haddadpour, Dionysios S. Kalogerias, Amin Karbasi, "Black-Box Generalization: Stability of
   Zeroth-Order Learning", arXiv:2202.06880 (v2), https://arxiv.org/abs/2202.06880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Papers.arxiv_2202_06880.MiniBatchGeneralization

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AEMeasurableSequence

/-!
# Full-Batch Gradient Descent Corollary (Corollary 15, Appendix D) and Non-Vacuity Witnesses

Formalization of the deterministic full-batch gradient descent stability and generalization
corollary (Corollary 15, Appendix D, Eqs. (62)–(63)) from Nikolakakis, Haddadpour, Kalogerias,
and Karbasi, *Black-Box Generalization: Stability of Zeroth-Order Learning* (`arXiv:2202.06880v2`),
together with explicit joint non-vacuity witnesses instantiating all main single-query,
mini-batch, and full-batch generalization theorems on concrete nonconvex bounded and convex
unbounded objectives:

- **Full-batch gradient descent (Corollary 15)**: `fullBatchGDStep`
  (`= miniBatchGradStep α (fun i w' ↦ g w' (S i))`), `fullBatchGDIterate`,
  `corollary_GD_stability` (Eq. (62)), and `corollary_GD_generalization` (Eq. (63)), with
  measurability of `g` derived automatically from `hf_meas` and `hsmooth`.
- **Concrete joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  - `nonvacuity_witness_bounded_nonconvex`: `f w z = 1 / (1 + ⟪w, a z⟫^2)` on `Z = Fin 2`
    under uniform `D`, jointly satisfying `theorem1_canonical`, `corollary1_canonical`,
    `theorem2_nonconvex_unbounded_constant_log`, `theorem2_nonconvex_unbounded_constant_exp`,
    `theorem3_canonical`, `theorem4_minibatch_withoutReplacement_constant_log`,
    `theorem4_minibatch_withReplacement_constant_log`, and `corollary_GD_generalization`.
  - `nonvacuity_witness_convex_unbounded`: `f w z = Optimization.huber 1 ⟪w, a z⟫`
    (convex and unbounded), jointly satisfying `theorem2_convex_unbounded_constant_log`,
    `theorem2_unbounded_constant`, `theorem4_minibatch_withoutReplacement_convex_constant_log`,
    `theorem4_minibatch_withReplacement_convex_constant_log`, and `corollary_GD_generalization`.

## Source correspondence

- Corollary 15 (Appendix D, Eqs. (62)–(63)):
  `fullBatchGDStep`, `fullBatchGDIterate`, `corollary_GD_stability`,
  `corollary_GD_generalization`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2202_06880

/-! ### Section 1: Deterministic Full-Batch Gradient Descent (Corollary 15, Appendix D) -/

section FullBatchGD

/-- One deterministic full-batch gradient descent update
`w - (α / n) • ∑ i : Fin n, g w (S i)` (`= miniBatchGradStep α (fun i w' ↦ g w' (S i)) w`). -/
noncomputable def fullBatchGDStep {d n : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (S : Fin n → Z) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  miniBatchGradStep α (fun i w' ↦ g w' (S i)) w

/-- Defining equation for `fullBatchGDStep`. -/
theorem fullBatchGDStep_def {d n : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (S : Fin n → Z) (w : EuclideanSpace ℝ (Fin d)) :
    fullBatchGDStep g α S w = miniBatchGradStep α (fun i w' ↦ g w' (S i)) w := rfl

/-- Pointwise evaluation of `fullBatchGDStep`. -/
@[simp, grind =]
theorem fullBatchGDStep_apply {d n : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (S : Fin n → Z) (w : EuclideanSpace ℝ (Fin d)) :
    fullBatchGDStep g α S w = w - (α / (n : ℝ)) • ∑ i : Fin n, g w (S i) := rfl

/-- `T`-step deterministic full-batch gradient descent trajectory initialized at `w₀`. -/
noncomputable def fullBatchGDIterate {d n : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => fullBatchGDStep g (α (t + 1)) S (fullBatchGDIterate g α S w₀ t)

/-- Base case `t = 0` of `fullBatchGDIterate`. -/
@[simp]
theorem fullBatchGDIterate_zero {d n : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) :
    fullBatchGDIterate g α S w₀ 0 = w₀ := rfl

/-- Inductive step `t + 1` of `fullBatchGDIterate`. -/
@[simp]
theorem fullBatchGDIterate_succ {d n : ℕ} {Z : Type*}
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    fullBatchGDIterate g α S w₀ (t + 1) =
      fullBatchGDStep g (α (t + 1)) S (fullBatchGDIterate g α S w₀ t) := rfl

/-- **Full-Batch Gradient Descent Parameter Stability (Corollary 15, Appendix D, Eq. (62)):**
for datasets `S, S' : Fin n → Z` (`1 ≤ n`) differing in a single entry `iStar` and `β`-smooth,
`L`-Lipschitz losses with gradients `g (·, z)`, `T`-step full-batch gradient descent with
nonnegative stepsizes `α t` (`1 ≤ t ≤ T`) satisfies
`‖W_T - W'_T‖ ≤ (2 L / n) ∑_{t=1}^T α_t ∏_{j=t+1}^T (1 + ((n - 1) / n) β α_j)`. -/
theorem corollary_GD_stability {d n T : ℕ} {Z : Type*} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ‖fullBatchGDIterate g α S w₀ T - fullBatchGDIterate g α S' w₀ T‖ ≤
      ((2 * L) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, α t *
        ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hβ_nn : 0 ≤ β := (hsmooth (S iStar)).nonneg
  let R : ℕ → ℝ := fun j ↦ 1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j
  let a_step : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.Ico 0 T then R (j + 1) else 0
  have ha_nn : ∀ j : ℕ, 0 ≤ a_step j := fun j ↦ by
    dsimp only [a_step]; by_cases hj : j ∈ Finset.Ico 0 T
    · rw [dite_eq_left hj]; dsimp only [R]
      have h1 : j + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Ico.1 hj).2⟩
      have hα1 := hα (j + 1) h1
      positivity
    · rw [dite_eq_right hj]
  have hrec : ∀ t ∈ Finset.Ico 0 T,
      ‖fullBatchGDIterate g α S w₀ (t + 1) - fullBatchGDIterate g α S' w₀ (t + 1)‖ ≤
        a_step t * ‖fullBatchGDIterate g α S w₀ t - fullBatchGDIterate g α S' w₀ t‖ +
          (2 / (n : ℝ)) * L * α (t + 1) := by
    intro t ht
    have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Ico.1 ht).2⟩
    dsimp only [a_step]; rw [dite_eq_left ht]
    have hgrad_bd : ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin d),
        ‖g x (S i)‖ ≤ L ∧ ‖g x (S' i)‖ ≤ L := fun i x ↦
      ⟨norm_grad_le_of_lipschitz hL_nn (hL (S i)) ((hsmooth (S i)).hasFDerivAt x),
       norm_grad_le_of_lipschitz hL_nn (hL (S' i)) ((hsmooth (S' i)).hasFDerivAt x)⟩
    have hlem := (lemma5_minibatch_sgd_growth_recursion hn (hα (t + 1) ht1)
      (fun i w' ↦ f w' (S i)) (fun i w' ↦ g w' (S i)) (fun i w' ↦ g w' (S' i))
      (fun i ↦ hsmooth (S i)) hgrad_bd
      (fullBatchGDIterate g α S w₀ t) (fullBatchGDIterate g α S' w₀ t)).2 iStar
      (fun i hi ↦ funext fun w' ↦ congrArg (g w') (hdiff i hi))
    exact hlem
  have hx0 : ‖fullBatchGDIterate g α S w₀ 0 - fullBatchGDIterate g α S' w₀ 0‖ = 0 := by simp
  have hunroll := Optimization.unroll_linear_recurrence_Ico_zero
    (x := fun r ↦ ‖fullBatchGDIterate g α S w₀ r - fullBatchGDIterate g α S' w₀ r‖)
    ha_nn hrec (Nat.zero_le T) hx0
  refine hunroll.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun t _ ↦ t + 1)
    (fun t ht ↦ Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Ico.1 ht).2⟩)
    (fun _ _ _ _ h ↦ Nat.succ_inj.1 h)
    (fun s hs ↦ ⟨s - 1, Finset.mem_Ico.2 ⟨Nat.zero_le _,
      by have h := (Finset.mem_Icc.1 hs).1; have h2 := (Finset.mem_Icc.1 hs).2; omega⟩,
      Nat.sub_add_cancel (Finset.mem_Icc.1 hs).1⟩)
    fun t ht ↦ ?_
  have hprod : ∏ j ∈ Finset.Ico (t + 1) T, a_step j =
      ∏ j ∈ Finset.Icc ((t + 1) + 1) T, R j := by
    refine Finset.prod_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Finset.mem_Ico.1 hj).1,
        (Finset.mem_Ico.1 hj).2⟩)
      (fun _ _ _ _ h ↦ Nat.succ_inj.1 h)
      (fun s hs ↦ ⟨s - 1, Finset.mem_Ico.2 ⟨by have h := (Finset.mem_Icc.1 hs).1; omega,
        by have h := (Finset.mem_Icc.1 hs).1; have h2 := (Finset.mem_Icc.1 hs).2; omega⟩,
        Nat.sub_add_cancel (by have h := (Finset.mem_Icc.1 hs).1; omega)⟩)
      fun j hj ↦ ?_
    have hj_mem : j ∈ Finset.Ico 0 T :=
      Finset.mem_Ico.2 ⟨Nat.zero_le _, (Finset.mem_Ico.1 hj).2⟩
    dsimp only [a_step]; rw [dite_eq_left hj_mem]
  rw [hprod]; ring

private lemma measurable_uncurry_grad_of_smooth {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z)) :
    Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ g w z) := by
  have hcoord : ∀ j : Fin d, Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × Z ↦ (g p.1 p.2).ofLp j) := by
    intro j
    let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    let seq : ℕ → EuclideanSpace ℝ (Fin d) × Z → ℝ := fun m p ↦
      ((m : ℝ) + 1) * (f (p.1 + (((m : ℝ) + 1)⁻¹) • ej) p.2 - f p.1 p.2)
    have hseq_meas : ∀ m : ℕ, Measurable (seq m) := fun m ↦
      measurable_const.mul
        ((hf_meas.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub
          hf_meas)
    refine measurable_of_tendsto_metrizable hseq_meas (tendsto_pi_nhds.2 fun p ↦ ?_)
    have hline : HasDerivAt (fun t : ℝ ↦ p.1 + t • ej) ej 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add p.1
    have hfderiv0 : HasFDerivAt (fun w ↦ f w p.2) (innerSL ℝ (g p.1 p.2))
        (p.1 + (0 : ℝ) • ej) := by
      simpa using (hsmooth p.2).hasFDerivAt p.1
    have hderiv := hfderiv0.comp_hasDerivAt 0 hline
    have hlim : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun m ↦ inv_ne_zero (by positivity))
    have hcomp := hderiv.tendsto_slope_zero.comp hlim
    have heq : ((fun t : ℝ ↦ t⁻¹ • (((fun w ↦ f w p.2) ∘ fun t : ℝ ↦ p.1 + t • ej) (0 + t) -
        ((fun w ↦ f w p.2) ∘ fun t : ℝ ↦ p.1 + t • ej) 0)) ∘ fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) =
        fun m : ℕ ↦ seq m p := by
      ext m
      simp only [Function.comp_apply, zero_smul, zero_add, add_zero, seq, inv_inv, smul_eq_mul]
    rw [heq] at hcomp
    have hinner : (innerSL ℝ (g p.1 p.2)) ej = (g p.1 p.2).ofLp j := by
      simp [ej, innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rwa [hinner] at hcomp
  have hg_eq : (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ g w z) =
      fun p : EuclideanSpace ℝ (Fin d) × Z ↦
        ∑ j : Fin d, ((g p.1 p.2).ofLp j) • EuclideanSpace.single j 1 := by
    ext p j
    simp [Function.uncurry, Pi.single_apply]
  rw [hg_eq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hcoord j).smul_const _

private lemma fullBatchGDIterate_measurable {d n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    Measurable (fun S : Fin n → Z ↦ fullBatchGDIterate g α S w₀ s) := by
  have hg_meas := measurable_uncurry_grad_of_smooth hf_meas hsmooth
  induction s with
  | zero => simp only [fullBatchGDIterate_zero]; exact measurable_const
  | succ r ih =>
    simp only [fullBatchGDIterate_succ, fullBatchGDStep_apply]
    refine ih.sub
      ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (α (r + 1) / (n : ℝ)))
    exact hg_meas.comp (ih.prodMk (measurable_pi_apply i))

private lemma fullBatchGDIterate_norm_sub_le {d n : ℕ} {Z : Type*} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L : ℝ}
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d)) (S : Fin n → Z) (r : ℕ) :
    ‖fullBatchGDIterate g α S w₀ r - w₀‖ ≤ ∑ s ∈ Finset.Icc 1 r, |α s| * L := by
  induction r with
  | zero => simp [fullBatchGDIterate_zero]
  | succ s ih =>
    rw [fullBatchGDIterate_succ, fullBatchGDStep_apply]
    have hstep : ‖(fullBatchGDIterate g α S w₀ s -
        (α (s + 1) / (n : ℝ)) • ∑ i : Fin n, g (fullBatchGDIterate g α S w₀ s) (S i)) -
        fullBatchGDIterate g α S w₀ s‖ ≤ |α (s + 1)| * L := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      have hsum : ‖∑ i : Fin n, g (fullBatchGDIterate g α S w₀ s) (S i)‖ ≤ (n : ℝ) * L := by
        refine (norm_sum_le Finset.univ
          (fun i : Fin n ↦ g (fullBatchGDIterate g α S w₀ s) (S i))).trans ?_
        refine (Finset.sum_le_sum fun i _ ↦
          norm_grad_le_of_lipschitz hL_nn (hL (S i)) ((hsmooth (S i)).hasFDerivAt _)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum
        (div_nonneg (abs_nonneg (α (s + 1))) (Nat.cast_nonneg n))
      refine hmul.trans_eq ?_
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    calc
      ‖fullBatchGDIterate g α S w₀ (s + 1) - w₀‖
          = ‖(fullBatchGDIterate g α S w₀ (s + 1) - fullBatchGDIterate g α S w₀ s) +
              (fullBatchGDIterate g α S w₀ s - w₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖fullBatchGDIterate g α S w₀ (s + 1) - fullBatchGDIterate g α S w₀ s‖ +
            ‖fullBatchGDIterate g α S w₀ s - w₀‖ := norm_add_le _ _
      _ ≤ |α (s + 1)| * L + ∑ s ∈ Finset.Icc 1 s, |α s| * L := add_le_add hstep ih
      _ = ∑ s ∈ Finset.Icc 1 (s + 1), |α s| * L := by
            rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le s)), add_comm]

private lemma fullBatchGD_sum_bound {n T : ℕ} {β C : ℝ} (hT : 1 ≤ T) (hC : 0 < C) (hβ : 0 < β)
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / (t : ℝ)) :
    ∑ t ∈ Finset.Icc 1 T, α t *
      ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j) ≤
      (Real.exp 1 * (T : ℝ)) ^ (C * β) * min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  refine le_trans ?_ (Optimization.sum_decreasing_prod_le_min hT hC hβ)
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have hprod_le : ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j) ≤
      ∏ j ∈ Finset.Icc (t + 1) T, (1 + (C * β) / (j : ℝ)) := by
    refine prod_Icc_le_prod_Icc
      (fun j hj ↦ by
        have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
        have hαj := hα_nn j hj1
        positivity)
      fun j hj ↦ ?_
    have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (Finset.mem_Icc.1 hj1).1
    have hmn_le1 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.2 (Nat.sub_le n 1)) (Nat.cast_nonneg n)
    have h1 : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j ≤ β * α j := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hβ.le hmn_le1) (hα_nn j hj1)
      linarith
    have h2 : β * α j ≤ (C * β) / (j : ℝ) := by
      have h := mul_le_mul_of_nonneg_left (hα_le j hj1) hβ.le
      exact h.trans_eq (by field_simp)
    linarith
  exact mul_le_mul (hα_le t ht) hprod_le
    (Finset.prod_nonneg fun j hj ↦ by
      have hj1 : j ∈ Finset.Icc 1 T := Finset.Icc_subset_Icc_left (by omega) hj
      have hαj := hα_nn j hj1
      positivity)
    (by positivity)

private lemma fullBatchGD_avg_stability {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {d n T : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {β L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (1 / (n : ℝ)) * ∑ i : Fin n,
      ∫ p : ((Fin n → Z) × Unit) × Z,
        ‖fullBatchGDIterate g α p.1.1 w₀ T -
          fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T‖
        ∂(((Measure.pi (fun _ : Fin n ↦ D)).prod (Measure.dirac ())).prod D) ≤
      ((2 * L) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, α t *
        ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j) := by
  let μ : Measure (((Fin n → Z) × Unit) × Z) :=
    ((Measure.pi (fun _ : Fin n ↦ D)).prod (Measure.dirac ())).prod D
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let B_gd : ℝ := ((2 * L) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, α t *
    ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j)
  have hstab_coord : ∀ i : Fin n,
      ∫ p : ((Fin n → Z) × Unit) × Z,
        ‖fullBatchGDIterate g α p.1.1 w₀ T -
          fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T‖ ∂μ ≤ B_gd := by
    intro i
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const B_gd) (Eventually.of_forall fun p ↦ ?_)).trans_eq ?_
    · exact corollary_GD_stability hn hsmooth hL_nn hL hα_nn
        (differInOneEntry_replaceCoord p.1.1 i p.2) w₀
    · rw [integral_const, probReal_univ, one_smul]
  have h1 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hstab_coord i)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  refine h1.trans_eq ?_
  dsimp only [B_gd]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

private lemma fullBatchGD_iIndepFun {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] (n : ℕ) :
    iIndepFun (fun i (p : ((Fin n → Z) × Unit) × Z) ↦ p.1.1 i)
      (((Measure.pi (fun _ : Fin n ↦ D)).prod (Measure.dirac ())).prod D) := by
  let M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  let μ : Measure (((Fin n → Z) × Unit) × Z) := (M.prod (Measure.dirac ())).prod D
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hmp_S : MeasurePreserving (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1) μ M :=
    measurePreserving_fst.comp measurePreserving_fst
  have hpi : iIndepFun (fun i (s : Fin n → Z) ↦ s i) M := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro S_idx sets hsets
  have hpre : (⋂ i ∈ S_idx, (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1 i) ⁻¹' sets i) =
      (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1) ⁻¹'
        (⋂ i ∈ S_idx, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i) := by ext p; simp
  calc
    μ (⋂ i ∈ S_idx, (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1 i) ⁻¹' sets i)
        = μ ((fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1) ⁻¹'
            (⋂ i ∈ S_idx, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i)) := by rw [hpre]
    _ = M (⋂ i ∈ S_idx, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i) :=
          hmp_S.measure_preimage (.biInter S_idx.countable_toSet fun i hi ↦
            ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet)
    _ = ∏ i ∈ S_idx, M ((fun s : Fin n → Z ↦ s i) ⁻¹' sets i) := hpi S_idx hsets
    _ = ∏ i ∈ S_idx, μ ((fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1 i) ⁻¹' sets i) :=
          Finset.prod_congr rfl fun i hi ↦
            (hmp_S.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet).symm

private lemma fullBatchGD_lipschitz_gen_step {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {d n T : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L : ℝ} (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (α : ℕ → ℝ) :
    |generalizationError ((Measure.pi (fun _ : Fin n ↦ D)).prod D) D f Prod.fst
        (fun p ↦ fullBatchGDIterate g α p.1 w₀ T)| ≤
      L * ((1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ p : ((Fin n → Z) × Unit) × Z,
          ‖fullBatchGDIterate g α p.1.1 w₀ T -
            fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T‖
          ∂(((Measure.pi (fun _ : Fin n ↦ D)).prod (Measure.dirac ())).prod D)) := by
  set M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  set μ : Measure (((Fin n → Z) × Unit) × Z) := (M.prod (Measure.dirac ())).prod D
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hiter_meas := fullBatchGDIterate_measurable (n := n) hf_meas hsmooth α w₀ T
  have h_meas : Measurable (fun p : ((Fin n → Z) × Unit) × Z ↦
      f (fullBatchGDIterate g α p.1.1 w₀ T) p.2) :=
    hf_meas.comp ((hiter_meas.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  let B_w : ℝ := ∑ s ∈ Finset.Icc 1 T, |α s| * L
  have hiter_norm_le : ∀ S : Fin n → Z, ‖fullBatchGDIterate g α S w₀ T - w₀‖ ≤ B_w :=
    fun S ↦ fullBatchGDIterate_norm_sub_le hn hL_nn hL hsmooth α w₀ S T
  have hf_dom : ∀ (S : Fin n → Z) (z : Z),
      ‖f (fullBatchGDIterate g α S w₀ T) z‖ ≤ ‖f w₀ z‖ + L * B_w := fun S z ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hL z (fullBatchGDIterate g α S w₀ T) w₀
    have h2 := mul_le_mul_of_nonneg_left (hiter_norm_le S) hL_nn
    linarith [abs_sub_abs_le_abs_sub (f (fullBatchGDIterate g α S w₀ T) z) (f w₀ z)]
  have h_int : Integrable (fun p : ((Fin n → Z) × Unit) × Z ↦
      f (fullBatchGDIterate g α p.1.1 w₀ T) p.2) μ := by
    have hdom_int : Integrable (fun p : ((Fin n → Z) × Unit) × Z ↦ ‖f w₀ p.2‖ + L * B_w) μ :=
      (hf₀_int.norm.comp_snd (μ := M.prod (Measure.dirac ()))).add (integrable_const _)
    exact hdom_int.mono' h_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hf_dom p.1.1 p.2)
  have h_emp_int : ∀ i : Fin n, Integrable (fun p : ((Fin n → Z) × Unit) × Z ↦
      f (fullBatchGDIterate g α p.1.1 w₀ T) (p.1.1 i)) μ := by
    intro i
    have hmeas_i : Measurable (fun p : ((Fin n → Z) × Unit) × Z ↦
        f (fullBatchGDIterate g α p.1.1 w₀ T) (p.1.1 i)) :=
      hf_meas.comp ((hiter_meas.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))
    have hmp_i : MeasurePreserving (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1 i) μ D :=
      (measurePreserving_eval (fun _ : Fin n ↦ D) i).comp
        (measurePreserving_fst.comp measurePreserving_fst)
    have hdom_i : Integrable (fun p : ((Fin n → Z) × Unit) × Z ↦
        ‖f w₀ (p.1.1 i)‖ + L * B_w) μ :=
      ((hmp_i.integrable_comp hf₀_int.norm.aestronglyMeasurable).2 hf₀_int.norm).add
        (integrable_const _)
    exact hdom_i.mono' hmeas_i.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hf_dom p.1.1 (p.1.1 i))
  have hmp_S : MeasurePreserving (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1) μ M :=
    measurePreserving_fst.comp measurePreserving_fst
  have h_norm_int : ∀ i : Fin n, Integrable (fun p : ((Fin n → Z) × Unit) × Z ↦
      ‖fullBatchGDIterate g α p.1.1 w₀ T -
        fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T‖) μ := by
    intro i
    have hrep_m : Measurable (fun p : ((Fin n → Z) × Unit) × Z ↦
        Optimization.replaceCoord p.1.1 i p.2) := by
      refine measurable_pi_iff.2 fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        have heq : (fun p : ((Fin n → Z) × Unit) × Z ↦
            Optimization.replaceCoord p.1.1 j p.2 j) = Prod.snd := by
          ext p; simp [Optimization.replaceCoord_apply]
        rw [heq]; exact measurable_snd
      · have heq : (fun p : ((Fin n → Z) × Unit) × Z ↦
            Optimization.replaceCoord p.1.1 i p.2 j) = fun p ↦ p.1.1 j := by
          ext p; simp [Optimization.replaceCoord_apply, Function.update_of_ne hj]
        rw [heq]; exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
    have hm_diff : Measurable (fun p : ((Fin n → Z) × Unit) × Z ↦
        ‖fullBatchGDIterate g α p.1.1 w₀ T -
          fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T‖) :=
      ((hiter_meas.comp (measurable_fst.comp measurable_fst)).sub (hiter_meas.comp hrep_m)).norm
    refine (integrable_const (2 * B_w)).mono' hm_diff.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hiter_norm_le p.1.1
    have h2 := hiter_norm_le (Optimization.replaceCoord p.1.1 i p.2)
    have htri := norm_sub_le (fullBatchGDIterate g α p.1.1 w₀ T - w₀)
      (fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T - w₀)
    have heq_sub : (fullBatchGDIterate g α p.1.1 w₀ T - w₀) -
        (fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T - w₀) =
        fullBatchGDIterate g α p.1.1 w₀ T -
          fullBatchGDIterate g α (Optimization.replaceCoord p.1.1 i p.2) w₀ T := by abel
    rw [heq_sub] at htri
    linarith
  have hlip_gen := Optimization.abs_expected_generalizationError_le_of_lipschitz_paramStability
    (μ := μ) (D := D) (S := fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.1)
    (ξ := fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.2)
    (Z' := fun p : ((Fin n → Z) × Unit) × Z ↦ p.2)
    (Alg := fun S (_ : Unit) ↦ fullBatchGDIterate g α S w₀ T)
    (loss := fun z w ↦ f w z)
    hn (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
    (fullBatchGD_iIndepFun n (D := D))
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ D) i).comp_hasLaw hmp_S.hasLaw)
    measurePreserving_snd.hasLaw
    (indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t _ _ ↦ by
      by_cases h0 : () ∈ t
      · have ht_univ : (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.2) ⁻¹' t = Set.univ := by
          ext p; simp [h0]
        simp [ht_univ, measure_univ]
      · have ht_empty : (fun p : ((Fin n → Z) × Unit) × Z ↦ p.1.2) ⁻¹' t = ∅ := by
          ext p; simp [h0]
        simp [ht_empty])
    (indepFun_prod measurable_id measurable_id) h_meas h_int h_emp_int
    hL h_norm_int
  have hunit_rew :
      ∫ p : ((Fin n → Z) × Unit) × Z,
        (Optimization.populationRisk D (fun z w ↦ f w z) (fullBatchGDIterate g α p.1.1 w₀ T) -
          Optimization.empiricalRisk (fun z w ↦ f w z) p.1.1 (fullBatchGDIterate g α p.1.1 w₀ T))
        ∂μ =
      generalizationError (M.prod D) D f Prod.fst
        (fun p ↦ fullBatchGDIterate g α p.1 w₀ T) := by
    have hmp_φ : MeasurePreserving
        (Prod.map (Prod.fst : (Fin n → Z) × Unit → Fin n → Z) (id : Z → Z)) μ (M.prod D) :=
      measurePreserving_fst.prod (MeasurePreserving.id D)
    have hq_meas : Measurable (fun q : (Fin n → Z) × Z ↦
        populationRisk D f (fullBatchGDIterate g α q.1 w₀ T) -
          empiricalRisk f q.1 (fullBatchGDIterate g α q.1 w₀ T)) := by
      refine (Measurable.sub ?_ ?_)
      · exact (hf_meas.stronglyMeasurable.integral_prod_right').measurable.comp
          (hiter_meas.comp measurable_fst)
      · refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (1 / (n : ℝ))
        exact hf_meas.comp ((hiter_meas.comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_fst))
    rw [generalizationError_apply, ← hmp_φ.map_eq,
      integral_map hmp_φ.measurable.aemeasurable hq_meas.aestronglyMeasurable]
    rfl
  rwa [hunit_rew] at hlip_gen

/-- **Full-Batch Gradient Descent Generalization Bound (Corollary 15, Appendix D, Eq. (63)):**
for `L`-Lipschitz (`0 ≤ L`), `β`-smooth (`0 < β`) losses `f` with `Integrable (fun z ↦ f w₀ z) D`
and decreasing stepsizes `0 ≤ α t ≤ C / t` (`0 < C`), `T`-step deterministic full-batch gradient
descent (`1 ≤ n`, `1 ≤ T`) satisfies
`|ε_gen| ≤ (2 L² (e T)^{C β} / n) * min (C + β⁻¹) (C log (e T))`. -/
theorem corollary_GD_generalization {Z : Type*} [MeasurableSpace Z] {D : Measure Z}
    [IsProbabilityMeasure D] {d n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (hf_meas : Measurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (z : Z) ↦ f w z))
    (w₀ : EuclideanSpace ℝ (Fin d)) (hf₀_int : Integrable (fun z ↦ f w₀ z) D)
    {β L C : ℝ} (hβ : 0 < β) (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hC : 0 < C) {α : ℕ → ℝ} (hα_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t)
    (hα_le : ∀ t ∈ Finset.Icc 1 T, α t ≤ C / (t : ℝ)) :
    |generalizationError ((Measure.pi (fun _ : Fin n ↦ D)).prod D) D f Prod.fst
        (fun p ↦ fullBatchGDIterate g α p.1 w₀ T)| ≤
      ((2 * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β)) / (n : ℝ)) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
  have hB_le : L * (((2 * L) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, α t *
      ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j)) ≤
      ((2 * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β)) / (n : ℝ)) *
        min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by
    calc
      L * (((2 * L) / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, α t *
          ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j))
          = (L * ((2 * L) / (n : ℝ))) * ∑ t ∈ Finset.Icc 1 T, α t *
              ∏ j ∈ Finset.Icc (t + 1) T, (1 + (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * β * α j) := by ring
      _ ≤ (L * ((2 * L) / (n : ℝ))) *
            (((Real.exp 1 * (T : ℝ)) ^ (C * β)) *
              min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ)))) :=
            mul_le_mul_of_nonneg_left (fullBatchGD_sum_bound (n := n) hT hC hβ hα_nn hα_le)
              (by positivity)
      _ = ((2 * L ^ 2 * (Real.exp 1 * (T : ℝ)) ^ (C * β)) / (n : ℝ)) *
            min (C + β⁻¹) (C * Real.log (Real.exp 1 * (T : ℝ))) := by ring
  exact (fullBatchGD_lipschitz_gen_step hn hf_meas w₀ hf₀_int hL_nn hL hsmooth α).trans
    ((mul_le_mul_of_nonneg_left
      (fullBatchGD_avg_stability hn hL_nn hL hsmooth hα_nn w₀ (D := D) (g := g)) hL_nn).trans
      hB_le)

end FullBatchGD

/-! ### Section 2: Concrete Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Standard basis vector `e_z` in `EuclideanSpace ℝ (Fin 2)` used in the joint non-vacuity
witnesses. -/
noncomputable def witnessDir (z : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single z 1

private lemma norm_witnessDir (z : Fin 2) : ‖witnessDir z‖ = 1 := by
  simp [witnessDir]

private lemma inner_witnessDir (z : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪witnessDir z, w⟫_ℝ = w.ofLp z := by
  simp [witnessDir, EuclideanSpace.inner_single_left]

/-- Scalar profile `t ↦ 1 / (1 + t^2)` used in `boundedNonconvexLoss`. -/
noncomputable def boundedNonconvexScalar (t : ℝ) : ℝ := 1 / (1 + t ^ 2)

/-- Derivative `t ↦ -(2 t) / (1 + t^2)^2` of `boundedNonconvexScalar`. -/
noncomputable def boundedNonconvexScalarDeriv (t : ℝ) : ℝ :=
  -(2 * t) / (1 + t ^ 2) ^ 2

private lemma boundedNonconvexScalar_bounds (t : ℝ) :
    0 ≤ boundedNonconvexScalar t ∧ boundedNonconvexScalar t ≤ 1 := by
  dsimp only [boundedNonconvexScalar]
  have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  exact ⟨by positivity, div_le_one_of_le₀ h1 (by positivity)⟩

private lemma hasDerivAt_boundedNonconvexScalar (t : ℝ) :
    HasDerivAt boundedNonconvexScalar (boundedNonconvexScalarDeriv t) t := by
  dsimp only [boundedNonconvexScalar, boundedNonconvexScalarDeriv]
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    norm_num
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (0 + 2 * t) t :=
    (hasDerivAt_const t (1 : ℝ)).add hpow
  rw [zero_add] at hden
  have hne : 1 + t ^ 2 ≠ 0 := by positivity
  have hq := (hasDerivAt_const t (1 : ℝ)).div hden hne
  simp only [zero_mul, zero_sub, one_mul] at hq
  exact hq

private lemma abs_boundedNonconvexScalarDeriv_le_one (t : ℝ) :
    |boundedNonconvexScalarDeriv t| ≤ 1 := by
  dsimp only [boundedNonconvexScalarDeriv]
  rw [abs_div, abs_neg, abs_mul, Nat.abs_ofNat, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2),
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t, sq_nonneg (t ^ 2)]

private lemma boundedNonconvexScalar_lipschitz (s t : ℝ) :
    |boundedNonconvexScalar s - boundedNonconvexScalar t| ≤ 1 * |s - t| := by
  have hlip : LipschitzWith 1 boundedNonconvexScalar := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (hasDerivAt_boundedNonconvexScalar x).differentiableAt) fun x ↦ ?_
    rw [(hasDerivAt_boundedNonconvexScalar x).deriv, ← NNReal.coe_le_coe]
    simpa using abs_boundedNonconvexScalarDeriv_le_one x
  simpa [Real.dist_eq] using hlip.dist_le_mul s t

private lemma boundedNonconvexScalarDeriv_lipschitz (s t : ℝ) :
    |boundedNonconvexScalarDeriv s - boundedNonconvexScalarDeriv t| ≤ 2 * |s - t| := by
  have hderiv : ∀ x : ℝ, HasDerivAt boundedNonconvexScalarDeriv
      ((6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3) x := by
    intro x
    change HasDerivAt (fun y : ℝ ↦ -(2 * y) / (1 + y ^ 2) ^ 2) _ x
    have hnum : HasDerivAt (fun y : ℝ ↦ -(2 * y)) (-(2 * 1)) x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).neg
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      convert hasDerivAt_pow 2 x using 1
      norm_num
    have hden_in : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (0 + 2 * x) x :=
      (hasDerivAt_const x (1 : ℝ)).add hpow
    rw [zero_add] at hden_in
    have hden : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2)
        ((2 * x) * (1 + x ^ 2) + (1 + x ^ 2) * (2 * x)) x := by
      convert hden_in.mul hden_in using 1
      ext y; simp [Pi.mul_apply]; ring
    have hq := hnum.div hden (by positivity : (1 + x ^ 2) ^ 2 ≠ 0)
    refine hq.congr_deriv ?_
    have hne : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hlip : LipschitzWith 2 boundedNonconvexScalarDeriv := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_
    rw [(hderiv x).deriv, ← NNReal.coe_le_coe, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3),
      div_le_iff₀ (by positivity)]
    have hlo : -(2 * (1 + x ^ 2) ^ 3) ≤ 6 * x ^ 2 - 2 := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    have hhi : 6 * x ^ 2 - 2 ≤ 2 * (1 + x ^ 2) ^ 3 := by
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), sq_nonneg (x ^ 2 - 1)]
    exact abs_le.2 ⟨hlo, hhi⟩
  simpa [Real.dist_eq] using hlip.dist_le_mul s t

/-- Bounded nonconvex smooth loss `f(w, z) = 1 / (1 + ⟪e_z, w⟫^2)` on `EuclideanSpace ℝ (Fin 2)`
used in `nonvacuity_witness_bounded_nonconvex`. -/
noncomputable def boundedNonconvexLoss (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) : ℝ :=
  boundedNonconvexScalar ⟪witnessDir z, w⟫_ℝ

/-- Spatial gradient of `boundedNonconvexLoss` with respect to `w`. -/
noncomputable def boundedNonconvexGrad (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  boundedNonconvexScalarDeriv ⟪witnessDir z, w⟫_ℝ • witnessDir z

private lemma boundedNonconvex_hasLipschitzGrad (z : Fin 2) :
    TauCeti.HasLipschitzGrad 2 (fun w ↦ boundedNonconvexLoss w z)
      (fun w ↦ boundedNonconvexGrad w z) := by
  refine ⟨by norm_num, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessDir z, x⟫_ℝ)
        (innerSL ℝ (witnessDir z)) w :=
      (innerSL ℝ (witnessDir z)).hasFDerivAt
    have hcomp := (hasDerivAt_boundedNonconvexScalar ⟪witnessDir z, w⟫_ℝ).comp_hasFDerivAt w hlin
    change HasFDerivAt (boundedNonconvexScalar ∘ fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪witnessDir z, x⟫_ℝ) _ w
    refine hcomp.congr_fderiv ?_
    ext v
    simp [boundedNonconvexGrad, innerSL_apply_apply, mul_comm]
  · dsimp only [boundedNonconvexGrad]
    rw [← sub_smul, norm_smul, norm_witnessDir, mul_one, Real.norm_eq_abs]
    have h1 := boundedNonconvexScalarDeriv_lipschitz ⟪witnessDir z, w₁⟫_ℝ ⟪witnessDir z, w₂⟫_ℝ
    rw [← inner_sub_right] at h1
    have hcs := (abs_real_inner_le_norm (witnessDir z) (w₁ - w₂)).trans_eq
      (by rw [norm_witnessDir, one_mul])
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (by norm_num))

private lemma boundedNonconvex_lipschitz (z : Fin 2) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    |boundedNonconvexLoss w₁ z - boundedNonconvexLoss w₂ z| ≤ 1 * ‖w₁ - w₂‖ := by
  unfold boundedNonconvexLoss
  have h1 := boundedNonconvexScalar_lipschitz ⟪witnessDir z, w₁⟫_ℝ ⟪witnessDir z, w₂⟫_ℝ
  rw [← inner_sub_right] at h1
  have hcs := (abs_real_inner_le_norm (witnessDir z) (w₁ - w₂)).trans_eq
    (by rw [norm_witnessDir, one_mul])
  exact h1.trans (mul_le_mul_of_nonneg_left hcs zero_le_one)

/-- **Joint Non-Vacuity Witness 1 (Bounded Nonconvex Loss on `EuclideanSpace ℝ (Fin 2)`):**
instantiates `f w z = 1 / (1 + ⟪e_z, w⟫^2)` (`d = 2, n = 2, K = 2, T = 2, Z = Fin 2` uniform `D`)
and verifies non-convexity together with the joint satisfaction of `theorem1_canonical`,
`corollary1_canonical`, `theorem2_nonconvex_unbounded_constant_log`,
`theorem2_nonconvex_unbounded_constant_exp`, `theorem3_canonical`,
`theorem4_minibatch_withoutReplacement_constant_log`,
`theorem4_minibatch_withReplacement_constant_log`, and `corollary_GD_generalization`. -/
theorem nonvacuity_witness_bounded_nonconvex :
    let f := boundedNonconvexLoss
    let g := boundedNonconvexGrad
    (¬ ∀ z : Fin 2, ConvexOn ℝ Set.univ (fun w ↦ f w z)) ∧
      (∀ w z, 0 ≤ f w z ∧ f w z ≤ 1) ∧
      (∀ z, TauCeti.HasLipschitzGrad 2 (fun w ↦ f w z) (fun w ↦ g w z)) ∧
      (∀ z w₁ w₂, |f w₁ z - f w₂ z| ≤ 1 * ‖w₁ - w₂‖) ∧
      (∃ μ_sm C c : ℝ, 0 < μ_sm ∧ 0 < C ∧ 0 < c ∧
        μ_sm ≤ c * 1 * gammaKd 2 2 / ((2 : ℝ) * 2 * (3 + (2 : ℝ)) ^ ((3 : ℝ) / 2)) ∧
        (let α : ℕ → ℝ := fun _ ↦ Real.log (1 + C * 2) / ((2 : ℝ) * 2 * gammaKd 2 2)
         (∀ t ∈ Finset.Icc 1 2, 0 ≤ α t) ∧
         (∀ t ∈ Finset.Icc 1 2, α t ≤ Real.log (1 + C * 2) / ((2 : ℝ) * 2 * gammaKd 2 2)) ∧
         (∀ t ∈ Finset.Icc 1 2, α t ≤ C / ((2 : ℝ) * gammaKd 2 2)) ∧
         (∀ t ∈ Finset.Icc 1 2, α t ≤ C / ((t : ℝ) * gammaKd 2 2)) ∧
         (∀ t ∈ Finset.Icc 1 2, α t ≤ C / (t : ℝ)))) := by
  intro f g
  have hnonconv : ¬ ∀ z : Fin 2, ConvexOn ℝ Set.univ (fun w ↦ f w z) := by
    intro hconv
    have h0 := (hconv 0).2 (Set.mem_univ ((-(1 / 2 : ℝ)) • witnessDir 0))
      (Set.mem_univ ((1 / 2 : ℝ) • witnessDir 0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at h0
    have h_neg : f ((-(1 / 2 : ℝ)) • witnessDir 0) 0 = 4 / 5 := by
      dsimp only [f]; unfold boundedNonconvexLoss boundedNonconvexScalar
      rw [inner_smul_right, inner_witnessDir]
      simp [witnessDir]; norm_num
    have h_pos : f ((1 / 2 : ℝ) • witnessDir 0) 0 = 4 / 5 := by
      dsimp only [f]; unfold boundedNonconvexLoss boundedNonconvexScalar
      rw [inner_smul_right, inner_witnessDir]
      simp [witnessDir]; norm_num
    have h_mid : f ((1 / 2 : ℝ) • ((-(1 / 2 : ℝ)) • witnessDir 0) +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • witnessDir 0)) 0 = 1 := by
      have hvec : (1 / 2 : ℝ) • ((-(1 / 2 : ℝ)) • witnessDir 0) +
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • witnessDir 0) = 0 := by module
      rw [hvec]
      dsimp only [f]; unfold boundedNonconvexLoss boundedNonconvexScalar
      rw [inner_zero_right]; norm_num
    rw [h_neg, h_pos, h_mid] at h0
    norm_num at h0
  have hlog_le : Real.log (1 + (1 : ℝ) * 2) ≤ 2 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hγ : 1 ≤ gammaKd 2 2 := one_le_gammaKd 2 2
  have hγ_pos : 0 < gammaKd 2 2 := by linarith
  refine ⟨hnonconv, fun w z ↦ boundedNonconvexScalar_bounds _,
    boundedNonconvex_hasLipschitzGrad, boundedNonconvex_lipschitz,
    1 / (50 * gammaKd 2 2), 1, 1, by positivity, zero_lt_one, zero_lt_one,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h5_nn : 0 ≤ (5 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have h5 : (5 : ℝ) ^ ((3 : ℝ) / 2) ≤ 12 := by
      have hsq : ((5 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 12 ^ 2 := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith
    have h32 : (3 + (2 : ℝ)) ^ ((3 : ℝ) / 2) = (5 : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    have hden : 4 * (3 + (2 : ℝ)) ^ ((3 : ℝ) / 2) ≤ 50 * gammaKd 2 2 := by
      rw [h32]
      have h48 : 4 * (5 : ℝ) ^ ((3 : ℝ) / 2) ≤ 50 * 1 := by linarith
      exact h48.trans (mul_le_mul_of_nonneg_left hγ (by norm_num))
    calc 1 / (50 * gammaKd 2 2) ≤ 1 / (4 * (3 + (2 : ℝ)) ^ ((3 : ℝ) / 2)) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ ≤ (1 * 1 * gammaKd 2 2) / ((2 : ℝ) * 2 * (3 + (2 : ℝ)) ^ ((3 : ℝ) / 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (3 + (2 : ℝ)) ^ ((3 : ℝ) / 2) by positivity]
  · intro t _
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  · intro _ _; exact le_rfl
  · intro t _
    dsimp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.log (1 + (1 : ℝ) * 2) * ((2 : ℝ) * gammaKd 2 2)
        ≤ 2 * ((2 : ℝ) * gammaKd 2 2) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 1 * ((2 : ℝ) * 2 * gammaKd 2 2) := by ring
  · intro t ht
    dsimp only
    have ht_le2 : (t : ℝ) ≤ 2 := Nat.cast_le.2 (Finset.mem_Icc.1 ht).2
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1
    have ht_mul : (t : ℝ) * gammaKd 2 2 ≤ 2 * gammaKd 2 2 :=
      mul_le_mul_of_nonneg_right ht_le2 hγ_pos.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.log (1 + (1 : ℝ) * 2) * ((t : ℝ) * gammaKd 2 2)
        ≤ 2 * (2 * gammaKd 2 2) := mul_le_mul hlog_le ht_mul (by positivity) (by norm_num)
      _ = 1 * ((2 : ℝ) * 2 * gammaKd 2 2) := by ring
  · intro t ht
    dsimp only
    have ht_le2 : (t : ℝ) ≤ 2 := Nat.cast_le.2 (Finset.mem_Icc.1 ht).2
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Finset.mem_Icc.1 ht).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : Real.log (1 + (1 : ℝ) * 2) * (t : ℝ) ≤ 2 * 2 :=
      mul_le_mul hlog_le ht_le2 ht_pos.le (by norm_num)
    have h2 : (4 : ℝ) ≤ 1 * ((2 : ℝ) * 2 * gammaKd 2 2) := by linarith
    linarith

/-- Unbounded convex smooth Huber loss `f(w, z) = Optimization.huber 1 ⟪e_z, w⟫` on
`EuclideanSpace ℝ (Fin 2)` used in `nonvacuity_witness_convex_unbounded`. -/
noncomputable def unboundedConvexLoss (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) : ℝ :=
  Optimization.huber 1 ⟪witnessDir z, w⟫_ℝ

/-- Spatial gradient of `unboundedConvexLoss` with respect to `w`. -/
noncomputable def unboundedConvexGrad (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  Optimization.huberDeriv 1 ⟪witnessDir z, w⟫_ℝ • witnessDir z

private lemma abs_huberDeriv_one_le_one (t : ℝ) : |Optimization.huberDeriv 1 t| ≤ 1 := by
  rw [Optimization.huberDeriv_def]
  rcases le_total 1 t with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  · rw [min_eq_right h1]
    rcases le_total (-1) t with h2 | h2
    · rw [max_eq_right h2]; exact abs_le.2 ⟨h2, h1⟩
    · rw [max_eq_left h2]; norm_num

/-- **Joint Non-Vacuity Witness 2 (Unbounded Convex Huber Loss on `EuclideanSpace ℝ (Fin 2)`):**
instantiates `f w z = Optimization.huber 1 ⟪e_z, w⟫` (`d = 2, n = 2, K = 2, T = 2, Z = Fin 2`
uniform `D`) and verifies convexity, unboundedness (`∀ M : ℝ, ∃ w, M < f w 0`), `1`-smoothness,
`1`-Lipschitz continuity, and the convex logarithmic stepsize regime of
`theorem2_convex_unbounded_constant_log`,
`theorem4_minibatch_withoutReplacement_convex_constant_log`,
`theorem4_minibatch_withReplacement_convex_constant_log`, and `corollary_GD_generalization`. -/
theorem nonvacuity_witness_convex_unbounded :
    let f := unboundedConvexLoss
    let g := unboundedConvexGrad
    (∀ z : Fin 2, ConvexOn ℝ Set.univ (fun w ↦ f w z)) ∧
      (∀ M : ℝ, ∃ w : EuclideanSpace ℝ (Fin 2), M < f w 0) ∧
      (∀ z : Fin 2, TauCeti.HasLipschitzGrad 1 (fun w ↦ f w z) (fun w ↦ g w z)) ∧
      (∀ z : Fin 2, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2), |f w₁ z - f w₂ z| ≤ 1 * ‖w₁ - w₂‖) ∧
      (∃ α₀ : ℝ, 0 < α₀ ∧
        α₀ ≤ min (Real.log (1 + 1 * 1 * (1 - 1 / gammaKd 2 2)) /
          ((2 : ℝ) * 1 * (gammaKd 2 2 - 1))) ((2 : ℝ) / 1) ∧
        α₀ ≤ 1 / 2) := by
  intro f g
  have hconv : ∀ z : Fin 2, ConvexOn ℝ Set.univ (fun w ↦ f w z) := by
    intro z
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f, unboundedConvexLoss]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact (Optimization.convexOn_huber zero_le_one).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hunbd : ∀ M : ℝ, ∃ w : EuclideanSpace ℝ (Fin 2), M < f w 0 := by
    intro M
    let R : ℝ := max 2 (M + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have habs_R : (1 : ℝ) < |R| := by
      rw [abs_of_pos hR_pos]
      exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨R • witnessDir 0, ?_⟩
    have hinner : ⟪witnessDir 0, R • witnessDir 0⟫_ℝ = R := by
      simp [inner_smul_right, witnessDir]
    dsimp only [f, unboundedConvexLoss]
    rw [hinner, Optimization.huber_of_lt_abs habs_R, abs_of_pos hR_pos, one_mul]
    linarith [le_max_right (2 : ℝ) (M + 1)]
  have hsmooth : ∀ z : Fin 2, TauCeti.HasLipschitzGrad 1 (fun w ↦ f w z) (fun w ↦ g w z) := by
    intro z
    refine ⟨zero_le_one, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
    · have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessDir z, x⟫_ℝ)
          (innerSL ℝ (witnessDir z)) w :=
        (innerSL ℝ (witnessDir z)).hasFDerivAt
      have hcomp := (Optimization.hasDerivAt_huber zero_le_one ⟪witnessDir z, w⟫_ℝ).comp_hasFDerivAt
        w hlin
      refine hcomp.congr_fderiv ?_
      ext v
      simp [g, unboundedConvexGrad, innerSL_apply_apply, mul_comm]
    · dsimp only [g, unboundedConvexGrad]
      rw [← sub_smul, norm_smul, norm_witnessDir, mul_one, Real.norm_eq_abs, one_mul]
      have h1 := (Optimization.hasLipschitzGrad_huber zero_le_one).lipschitz
        ⟪witnessDir z, w₁⟫_ℝ ⟪witnessDir z, w₂⟫_ℝ
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← inner_sub_right] at h1
      have hcs := (abs_real_inner_le_norm (witnessDir z) (w₁ - w₂)).trans_eq
        (by rw [norm_witnessDir, one_mul])
      exact h1.trans hcs
  have hlip : ∀ z : Fin 2, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      |f w₁ z - f w₂ z| ≤ 1 * ‖w₁ - w₂‖ := by
    intro z w₁ w₂
    dsimp only [f]; unfold unboundedConvexLoss
    have h1d : LipschitzWith 1 (Optimization.huber 1) := by
      refine lipschitzWith_of_nnNorm_deriv_le
        (fun x ↦ (Optimization.hasDerivAt_huber zero_le_one x).differentiableAt) fun x ↦ ?_
      rw [(Optimization.hasDerivAt_huber zero_le_one x).deriv, ← NNReal.coe_le_coe]
      simpa using abs_huberDeriv_one_le_one x
    have h1 := h1d.dist_le_mul ⟪witnessDir z, w₁⟫_ℝ ⟪witnessDir z, w₂⟫_ℝ
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one] at h1
    have hcs : |⟪witnessDir z, w₁⟫_ℝ - ⟪witnessDir z, w₂⟫_ℝ| ≤ ‖w₁ - w₂‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm (witnessDir z) (w₁ - w₂)).trans_eq
        (by rw [norm_witnessDir, one_mul])
    exact h1.trans (mul_le_mul_of_nonneg_left hcs zero_le_one)
  have hγ_eq : gammaKd 2 2 = 1 + Real.sqrt (5 / 2) := by
    rw [gammaKd_def]; norm_num; ring
  have hsq_pos : 0 < Real.sqrt (5 / 2) := Real.sqrt_pos.2 (by norm_num)
  have hγ_gt1 : 1 < gammaKd 2 2 := by linarith
  have h1γ_pos : 0 < 1 - 1 / gammaKd 2 2 := by
    have h : 1 - 1 / gammaKd 2 2 = (gammaKd 2 2 - 1) / gammaKd 2 2 := by field_simp
    rw [h]; exact div_pos (sub_pos.2 hγ_gt1) (zero_lt_one.trans hγ_gt1)
  let α_thr : ℝ := Real.log (1 + 1 * 1 * (1 - 1 / gammaKd 2 2)) /
    ((2 : ℝ) * 1 * (gammaKd 2 2 - 1))
  have hthr_pos : 0 < α_thr :=
    div_pos (Real.log_pos (by linarith)) (mul_pos (by norm_num) (sub_pos.2 hγ_gt1))
  refine ⟨hconv, hunbd, hsmooth, hlip, min α_thr (1 / 2), lt_min hthr_pos (by norm_num), ?_,
    min_le_right _ _⟩
  refine le_min (min_le_left _ _) ?_
  exact (min_le_right _ _).trans (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2202_06880
