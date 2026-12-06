module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benshun Yin, Zhiyong Chen, Meixia Tao,
   "Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning",
   arXiv:2209.02428 (v1), https://arxiv.org/abs/2209.02428. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hybrid Federated Split Learning Iteration Sequences and Lemma 1

Formalizes the local, delayed-gradient, and virtual-average iterate sequences of Section 2.1,
Section 2.2, and Section 3, together with global $L$-smoothness and
**Lemma 1** (Appendix A) of *Predictive GAN-powered Multi-Objective
Optimization for Hybrid Federated Split Learning* (`arXiv:2209.02428v1`):

- **Global objective and smoothness**: `totalData`, `workerWeight`, `globalLoss`, `globalGrad`,
  and `hasLipschitzGrad_globalLoss` showing that $L$-smoothness of each local objective $F_k$
  implies $L$-smoothness of the weighted global objective $F$.
- **Worker and virtual-average trajectories**: `nonSplitLocalStep` ($\bm{w}_{k,t}^n$, eq. `(2)`),
  `delayedLocalRaw` and `delayedLocalStep` ($\hat{\bm{w}}_{k,t}^n$, eq. `(8)`), `globalRoundSeq`
  ($\bm{W}_t$, eqs. `(3)` and `(23)`), and `virtualAvg` ($\overline{\bm{w}}_t^n$, eq. `(24)`) with
  the freezing convention for $n \ge N_k$.
- **Finite-sum norm inequalities**: `norm_sum_sq_le_card_mul_sum_norm_sq` and
  `norm_weighted_sum_sq_le_sum_mul_norm_sq` (convexity of $\|\cdot\|^2$).
- **Lemma 1 (pointwise and expectation forms)**:
  `lemma1_nonSplit_pointwise`, `lemma1_delayed_pointwise`, `lemma1_nonSplit_expectation`, and
  `lemma1_delayed_expectation`, bounding
  $\mathbb{E}[\|\overline{\bm{w}}_t^n - \bm{w}_{k,t}^n\|^2] \le 4 \eta^2 n^2 G^2$ and
  $\mathbb{E}[\|\overline{\bm{w}}_t^n - \hat{\bm{w}}_{k,t}^{n-1}\|^2] \le
  2 \eta^2 (n^2 + (n - 1)^2) G^2$ even under heterogeneous local iteration counts $N_k$.

## Main declarations

- `Papers.arxiv_2209_02428.totalData`, `Papers.arxiv_2209_02428.workerWeight`,
  `Papers.arxiv_2209_02428.globalLoss`, `Papers.arxiv_2209_02428.globalGrad`.
- `Papers.arxiv_2209_02428.hasLipschitzGrad_globalLoss`.
- `Papers.arxiv_2209_02428.nonSplitLocalStep`,
  `Papers.arxiv_2209_02428.delayedLocalRaw`, `Papers.arxiv_2209_02428.delayedLocalStep`,
  `Papers.arxiv_2209_02428.delayedPrev`, `Papers.arxiv_2209_02428.globalRoundSeq`,
  `Papers.arxiv_2209_02428.virtualAvg`.
- `Papers.arxiv_2209_02428.lemma1_nonSplit_pointwise`,
  `Papers.arxiv_2209_02428.lemma1_delayed_pointwise`,
  `Papers.arxiv_2209_02428.lemma1_nonSplit_expectation`,
  `Papers.arxiv_2209_02428.lemma1_delayed_expectation`.

## Source correspondence

Formalized from `fed_split.tex` (`arXiv:2209.02428v1`),
eqs. `(1)`–`(3)`, `(8)`, `(23)`–`(26)`, Lemma 1, and Appendix A (eqs.
`(35)`–`(36)`). Assumption 3's bounded-gradient condition is scoped to the second moment of
gradients at the visited iterates rather than globally over all vectors (which is incompatible
with global $\mu$-strong convexity on any nontrivial space); Lemma 1 itself holds even when
worker step counts $N_k$ are heterogeneous.
-/

public section

namespace Papers.arxiv_2209_02428

open Finset MeasureTheory
open scoped RealInnerProductSpace

/-! ### Global objective, weights, and inheritance of smoothness -/

section GlobalObjective

variable {ι E : Type*} [Fintype ι]

/-- Total dataset weight `D = ∑ k, D k`. -/
@[expose, nolint defsWithUnderscore]
def totalData (D : ι → ℝ) : ℝ := ∑ k : ι, D k

/-- Definitional equality for `totalData`. -/
theorem totalData_def (D : ι → ℝ) : totalData D = ∑ k : ι, D k := rfl

/-- Normalized worker weight `D k / totalData D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def workerWeight (D : ι → ℝ) (k : ι) : ℝ := D k / totalData D

/-- Definitional equality for `workerWeight`. -/
theorem workerWeight_def (D : ι → ℝ) (k : ι) : workerWeight D k = D k / totalData D := rfl

/-- Nonnegativity of normalized worker weight `workerWeight D k`. -/
theorem workerWeight_nonneg {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D) (k : ι) :
    0 ≤ workerWeight D k :=
  div_nonneg (hD k) hDpos.le

/-- Sum of normalized worker weights equals `1` when total dataset size is positive. -/
theorem sum_workerWeight_eq_one {D : ι → ℝ} (hDpos : 0 < totalData D) :
    ∑ k : ι, workerWeight D k = 1 := by
  simp only [workerWeight_def, ← Finset.sum_div, totalData_def]
  exact div_self hDpos.ne'

/-- Global loss function `F(w) = ∑ k, (D k / D) * F_k(w)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def globalLoss (D : ι → ℝ) (F : ι → E → ℝ) (w : E) : ℝ :=
  ∑ k : ι, workerWeight D k * F k w

/-- Definitional equality for `globalLoss`. -/
theorem globalLoss_def (D : ι → ℝ) (F : ι → E → ℝ) (w : E) :
    globalLoss D F w = ∑ k : ι, workerWeight D k * F k w := rfl

/-- Alternative fraction representation `(∑ k, D k * F k w) / D` of `globalLoss`. -/
theorem globalLoss_eq_sum_div (D : ι → ℝ) (F : ι → E → ℝ) (w : E) :
    globalLoss D F w = (∑ k : ι, D k * F k w) / totalData D := by
  simp only [globalLoss_def, workerWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]

/-- Weighted aggregate gradient `∑ k, (D k / D) • ∇F_k(w)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def globalGrad [AddCommMonoid E] [Module ℝ E]
    (D : ι → ℝ) (gradF : ι → E → E) (w : E) : E :=
  ∑ k : ι, workerWeight D k • gradF k w

/-- Definitional equality for `globalGrad`. -/
theorem globalGrad_def [AddCommMonoid E] [Module ℝ E] (D : ι → ℝ) (gradF : ι → E → E) (w : E) :
    globalGrad D gradF w = ∑ k : ι, workerWeight D k • gradF k w := rfl

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `globalLoss` has Fréchet derivative `innerSL ℝ (globalGrad D gradF x)` whenever each local
loss `F k` has Fréchet derivative `innerSL ℝ (gradF k x)`. -/
theorem hasFDerivAt_globalLoss {D : ι → ℝ} {F : ι → E → ℝ} {gradF : ι → E → E} {x : E}
    (hF : ∀ k, HasFDerivAt (F k) (innerSL ℝ (gradF k x)) x) :
    HasFDerivAt (globalLoss D F) (innerSL ℝ (globalGrad D gradF x)) x := by
  have hderiv : innerSL ℝ (globalGrad D gradF x) =
      ∑ k : ι, workerWeight D k • innerSL ℝ (gradF k x) := by
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, globalGrad_def, sum_inner,
      real_inner_smul_left]
  have hfn : globalLoss D F = fun w ↦ ∑ k : ι, workerWeight D k • F k w := by
    ext w; simp only [globalLoss_def, smul_eq_mul]
  rw [hfn, hderiv]
  exact HasFDerivAt.fun_sum fun k _ ↦ (hF k).const_smul (workerWeight D k)

/-- Each local function having `L`-Lipschitz gradient implies the weighted global objective
`globalLoss D F` also has `L`-Lipschitz gradient `globalGrad D gradF` (Appendix B, line 1). -/
theorem hasLipschitzGrad_globalLoss {L : ℝ} {D : ι → ℝ} {F : ι → E → ℝ} {gradF : ι → E → E}
    (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hF : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) :
    TauCeti.HasLipschitzGrad L (globalLoss D F) (globalGrad D gradF) := by
  rcases isEmpty_or_nonempty ι with hE | ⟨⟨k₀⟩⟩
  · simp [totalData_def] at hDpos
  refine ⟨(hF k₀).nonneg, fun x ↦ hasFDerivAt_globalLoss fun k ↦ (hF k).hasFDerivAt x, ?_⟩
  intro x y
  have hdiff : globalGrad D gradF x - globalGrad D gradF y =
      ∑ k : ι, workerWeight D k • (gradF k x - gradF k y) := by
    simp only [globalGrad_def, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [hdiff]
  calc
    ‖∑ k : ι, workerWeight D k • (gradF k x - gradF k y)‖
      ≤ ∑ k : ι, ‖workerWeight D k • (gradF k x - gradF k y)‖ := norm_sum_le _ _
    _ = ∑ k : ι, workerWeight D k * ‖gradF k x - gradF k y‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (workerWeight_nonneg hD hDpos k)]
    _ ≤ ∑ k : ι, workerWeight D k * (L * ‖x - y‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_left ((hF k).lipschitz x y)
          (workerWeight_nonneg hD hDpos k)
    _ = L * ‖x - y‖ := by
        rw [← Finset.sum_mul, sum_workerWeight_eq_one hDpos, one_mul]

/-- Global strong convexity of `F = globalLoss D F` follows if each `F_k` is `μ`-strongly convex
(note: the paper directly assumes `StrongConvexOn univ μ (globalLoss D F)` in Assumption 2). -/
theorem strongConvexOn_globalLoss_of_local {μ : ℝ} {D : ι → ℝ} {F : ι → E → ℝ}
    (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hF : ∀ k, StrongConvexOn Set.univ μ (F k)) :
    StrongConvexOn Set.univ μ (globalLoss D F) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ k : ι, workerWeight D k * F k (a • x + b • y) ≤
      workerWeight D k * (a * F k x + b * F k y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
    fun k ↦ mul_le_mul_of_nonneg_left
      (by simpa [smul_eq_mul] using (hF k).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
      (workerWeight_nonneg hD hDpos k)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun k _ ↦ hcoord k
  simp only [globalLoss_def, smul_eq_mul]
  have hrhs : ∑ k : ι, workerWeight D k * (a * F k x + b * F k y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) =
      a * ∑ k : ι, workerWeight D k * F k x + b * ∑ k : ι, workerWeight D k * F k y -
        a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_workerWeight_eq_one hDpos, one_mul]
    have ha_sum : ∑ k : ι, workerWeight D k * (a * F k x) =
        a * ∑ k : ι, workerWeight D k * F k x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hb_sum : ∑ k : ι, workerWeight D k * (b * F k y) =
        b * ∑ k : ι, workerWeight D k * F k y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  linarith

end InnerProduct

end GlobalObjective

/-! ### Vector sum-of-squares and convex norm-squared bounds -/

section NormInequalities

/-- Cauchy–Schwarz / Jensen finite-sum norm-squared inequality:
`‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {E κ : Type*} [NormedAddCommGroup E]
    (s : Finset κ) (f : κ → E) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ i ∈ s, ‖f i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
  exact hsq.trans hcs

/-- Convex combination norm-squared inequality (Jensen's inequality for `‖·‖^2`):
if `0 ≤ p k` for `k ∈ s` and `∑ k ∈ s, p k = 1`, then
`‖∑ k ∈ s, p k • v k‖^2 ≤ ∑ k ∈ s, p k * ‖v k‖^2`. -/
theorem norm_weighted_sum_sq_le_sum_mul_norm_sq {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset κ) {p : κ → ℝ} (hp : ∀ k ∈ s, 0 ≤ p k)
    (hsum : ∑ k ∈ s, p k = 1) (v : κ → E) :
    ‖∑ k ∈ s, p k • v k‖ ^ 2 ≤ ∑ k ∈ s, p k * ‖v k‖ ^ 2 := by
  have htri : ‖∑ k ∈ s, p k • v k‖ ≤ ∑ k ∈ s, p k * ‖v k‖ := by
    refine (norm_sum_le s fun k ↦ p k • v k).trans_eq ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hp k hk)]
  have hsq : ‖∑ k ∈ s, p k • v k‖ ^ 2 ≤ (∑ k ∈ s, p k * ‖v k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ k ∈ s, p k * ‖v k‖) ^ 2 ≤ (∑ k ∈ s, p k) * ∑ k ∈ s, p k * ‖v k‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ √(p k)) (fun k ↦ √(p k) * ‖v k‖)
    have hlhs : ∑ k ∈ s, √(p k) * (√(p k) * ‖v k‖) = ∑ k ∈ s, p k * ‖v k‖ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp k hk)]
    have hr1 : ∑ k ∈ s, (√(p k)) ^ 2 = ∑ k ∈ s, p k :=
      Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hp k hk)
    have hr2 : ∑ k ∈ s, (√(p k) * ‖v k‖) ^ 2 = ∑ k ∈ s, p k * ‖v k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hp k hk)]
    rw [hlhs, hr1, hr2] at h
    exact h
  rw [hsum, one_mul] at hcs
  exact hsq.trans hcs

/-- Two-term norm-squared inequality `‖a - b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2)`. -/
theorem norm_sub_sq_le_two_mul_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [sub_eq_add_neg]
  have h1 := norm_add_sq_real a (-b)
  have h2 := norm_sub_sq_real a (-b)
  have h3 : 0 ≤ ‖a - -b‖ ^ 2 := sq_nonneg _
  rw [norm_neg] at h1 h2
  linarith

end NormInequalities

/-! ### Local, delayed-gradient, global, and virtual-average iterates -/

section IterationDefs

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Non-splitting local gradient descent sequence `w_{k,t}^n` (eq. `(2)`):
`w^0 = w₀` and `w^{n+1} = w^n - η • grad (w^n)`. -/
@[expose, nolint defsWithUnderscore]
def nonSplitLocalStep (grad : E → E) (η : ℝ) (w₀ : E) : ℕ → E
  | 0 => w₀
  | n + 1 => nonSplitLocalStep grad η w₀ n - η • grad (nonSplitLocalStep grad η w₀ n)

/-- Initial value `nonSplitLocalStep grad η w₀ 0 = w₀`. -/
@[simp]
theorem nonSplitLocalStep_zero (grad : E → E) (η : ℝ) (w₀ : E) :
    nonSplitLocalStep grad η w₀ 0 = w₀ := rfl

/-- Recursive update `nonSplitLocalStep grad η w₀ (n + 1)`. -/
@[simp]
theorem nonSplitLocalStep_succ (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    nonSplitLocalStep grad η w₀ (n + 1) =
      nonSplitLocalStep grad η w₀ n - η • grad (nonSplitLocalStep grad η w₀ n) := rfl

/-- Shifted delayed-gradient sequence indexing `ŵ^{-1} = ŵ^0 = w₀` at indices `0, 1`,
and `ŵ^{n+1} = ŵ^n - η • grad (ŵ^{n-1})` at index `n + 2` (eq. `(8)`). -/
@[expose, nolint defsWithUnderscore]
def delayedLocalRaw (grad : E → E) (η : ℝ) (w₀ : E) : ℕ → E
  | 0 => w₀
  | 1 => w₀
  | n + 2 => delayedLocalRaw grad η w₀ (n + 1) - η • grad (delayedLocalRaw grad η w₀ n)

/-- Base index `0` (`ŵ^{-1} = w₀`) for `delayedLocalRaw`. -/
@[simp]
theorem delayedLocalRaw_zero (grad : E → E) (η : ℝ) (w₀ : E) :
    delayedLocalRaw grad η w₀ 0 = w₀ := rfl

/-- Base index `1` (`ŵ^0 = w₀`) for `delayedLocalRaw`. -/
@[simp]
theorem delayedLocalRaw_one (grad : E → E) (η : ℝ) (w₀ : E) :
    delayedLocalRaw grad η w₀ 1 = w₀ := rfl

/-- Delayed recurrence step `delayedLocalRaw grad η w₀ (n + 2)`. -/
@[simp]
theorem delayedLocalRaw_succ_succ (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    delayedLocalRaw grad η w₀ (n + 2) =
      delayedLocalRaw grad η w₀ (n + 1) - η • grad (delayedLocalRaw grad η w₀ n) := rfl

/-- Delayed-gradient iterate `ŵ^n` (`n ≥ 0`) for a splitting worker (eq. `(8)`). -/
@[expose, nolint defsWithUnderscore]
def delayedLocalStep (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) : E :=
  delayedLocalRaw grad η w₀ (n + 1)

/-- Delayed gradient-evaluation point `ŵ^{n-1}` (`n = 0` gives `ŵ^{-1} = w₀`;
`n = m + 1` gives `ŵ^m`). -/
@[expose, nolint defsWithUnderscore]
def delayedPrev (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) : E :=
  delayedLocalRaw grad η w₀ n

/-- Initial value `delayedLocalStep grad η w₀ 0 = w₀`. -/
@[simp]
theorem delayedLocalStep_zero (grad : E → E) (η : ℝ) (w₀ : E) :
    delayedLocalStep grad η w₀ 0 = w₀ := rfl

/-- Initial evaluation point `delayedPrev grad η w₀ 0 = w₀`. -/
@[simp]
theorem delayedPrev_zero (grad : E → E) (η : ℝ) (w₀ : E) :
    delayedPrev grad η w₀ 0 = w₀ := rfl

/-- Shifting identity `delayedPrev grad η w₀ (n + 1) = delayedLocalStep grad η w₀ n`. -/
@[simp]
theorem delayedPrev_succ (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    delayedPrev grad η w₀ (n + 1) = delayedLocalStep grad η w₀ n := rfl

/-- One-step delayed gradient descent recurrence `delayedLocalStep grad η w₀ (n + 1)`. -/
@[simp]
theorem delayedLocalStep_succ (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    delayedLocalStep grad η w₀ (n + 1) =
      delayedLocalStep grad η w₀ n - η • grad (delayedPrev grad η w₀ n) := rfl

/-- Telescoping representation of `nonSplitLocalStep`:
`w^n = w₀ - η • ∑ m ∈ range n, grad (w^m)`. -/
theorem nonSplitLocalStep_eq_sub_sum (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    nonSplitLocalStep grad η w₀ n =
      w₀ - η • ∑ m ∈ Finset.range n, grad (nonSplitLocalStep grad η w₀ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nonSplitLocalStep_succ, Finset.sum_range_succ, smul_add]
    nth_rw 1 [ih]
    abel

/-- Telescoping representation of `delayedLocalStep`:
`ŵ^n = w₀ - η • ∑ m ∈ range n, grad (ŵ^{m-1})`. -/
theorem delayedLocalStep_eq_sub_sum (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    delayedLocalStep grad η w₀ n =
      w₀ - η • ∑ m ∈ Finset.range n, grad (delayedPrev grad η w₀ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [delayedLocalStep_succ, ih, Finset.sum_range_succ, smul_add]
    abel

/-- Telescoping representation of `delayedPrev`:
`ŵ^{n-1} = w₀ - η • ∑ m ∈ range (n - 1), grad (ŵ^{m-1})`. -/
theorem delayedPrev_eq_sub_sum (grad : E → E) (η : ℝ) (w₀ : E) (n : ℕ) :
    delayedPrev grad η w₀ n =
      w₀ - η • ∑ m ∈ Finset.range (n - 1), grad (delayedPrev grad η w₀ m) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [delayedPrev_succ, Nat.succ_sub_one, delayedLocalStep_eq_sub_sum]

/-- Global model sequence `W_t` under hybrid federated split learning aggregation (eqs. `(3)` and
`(23)`), starting from `W₀` at `t = 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def globalRoundSeq (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) : ℕ → E
  | 0 => W₀
  | t + 1 =>
    let Wprev := globalRoundSeq D gradF I N η W₀ t
    ∑ k : ι, workerWeight D k •
      (I k • nonSplitLocalStep (gradF k) η Wprev (N k) +
        (1 - I k) • delayedLocalStep (gradF k) η Wprev (N k))

/-- Initial global model `globalRoundSeq ... 0 = W₀`. -/
@[simp]
theorem globalRoundSeq_zero (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) : globalRoundSeq D gradF I N η W₀ 0 = W₀ := rfl

/-- Recursive step of `globalRoundSeq` at `t + 1`. -/
@[simp]
theorem globalRoundSeq_succ (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) :
    globalRoundSeq D gradF I N η W₀ (t + 1) =
      ∑ k : ι, workerWeight D k •
        (I k • nonSplitLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (N k) +
          (1 - I k) • delayedLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (N k)) := rfl

/-- Frozen non-split worker iterate `w_{k,t+1}^{min n (N_k)}` during round `t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def roundNonSplitIter (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (k : ι) (n : ℕ) : E :=
  nonSplitLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (min n (N k))

/-- Frozen split worker iterate `ŵ_{k,t+1}^{min n (N_k)}` during round `t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def roundDelayedIter (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (k : ι) (n : ℕ) : E :=
  delayedLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (min n (N k))

/-- Frozen delayed-gradient evaluation iterate `ŵ_{k,t+1}^{min n (N_k + 1) - 1}` during
round `t`: equals `W_t` at `n = 0` and `roundDelayedIter ... (n - 1)` when `1 ≤ n ≤ N_k + 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def roundDelayedPrev (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (k : ι) (n : ℕ) : E :=
  delayedPrev (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (min n (N k + 1))

/-- Virtual average parameter `w̄_{t+1}^n` at local step `n` during round `t` (eq. `(24)`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def virtualAvg (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t n : ℕ) : E :=
  ∑ k : ι, workerWeight D k •
    (I k • roundNonSplitIter D gradF I N η W₀ t k n +
      (1 - I k) • roundDelayedIter D gradF I N η W₀ t k n)

/-- Definitional equality for `virtualAvg`. -/
theorem virtualAvg_def (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t n : ℕ) :
    virtualAvg D gradF I N η W₀ t n =
      ∑ k : ι, workerWeight D k •
        (I k • roundNonSplitIter D gradF I N η W₀ t k n +
          (1 - I k) • roundDelayedIter D gradF I N η W₀ t k n) := rfl

/-- Definitional equality for `roundNonSplitIter`. -/
theorem roundNonSplitIter_def (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (k : ι) (n : ℕ) :
    roundNonSplitIter D gradF I N η W₀ t k n =
      nonSplitLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (min n (N k)) := rfl

/-- Definitional equality for `roundDelayedIter`. -/
theorem roundDelayedIter_def (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (k : ι) (n : ℕ) :
    roundDelayedIter D gradF I N η W₀ t k n =
      delayedLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (min n (N k)) := rfl

/-- Definitional equality for `roundDelayedPrev`. -/
theorem roundDelayedPrev_def (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (k : ι) (n : ℕ) :
    roundDelayedPrev D gradF I N η W₀ t k n =
      delayedPrev (gradF k) η (globalRoundSeq D gradF I N η W₀ t) (min n (N k + 1)) := rfl

/-- At `n = 0`, `virtualAvg ... t 0` equals the round-start global model `globalRoundSeq ... t`. -/
@[simp]
theorem virtualAvg_zero (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t : ℕ) (hDpos : 0 < totalData D) :
    virtualAvg D gradF I N η W₀ t 0 = globalRoundSeq D gradF I N η W₀ t := by
  simp only [virtualAvg_def, roundNonSplitIter_def, roundDelayedIter_def, Nat.zero_min,
    nonSplitLocalStep_zero, delayedLocalStep_zero]
  have hterm : ∀ k : ι,
      I k • globalRoundSeq D gradF I N η W₀ t +
        (1 - I k) • globalRoundSeq D gradF I N η W₀ t =
      globalRoundSeq D gradF I N η W₀ t := fun k ↦ by
    rw [← add_smul, add_sub_cancel, one_smul]
  simp_rw [hterm, ← Finset.sum_smul, sum_workerWeight_eq_one hDpos, one_smul]

/-- Whenever `∀ k, N k ≤ n`, `virtualAvg ... t n` equals `globalRoundSeq ... (t + 1)`. -/
theorem virtualAvg_of_forall_le (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : E) (t n : ℕ) (hn : ∀ k, N k ≤ n) :
    virtualAvg D gradF I N η W₀ t n = globalRoundSeq D gradF I N η W₀ (t + 1) := by
  simp only [virtualAvg_def, roundNonSplitIter_def, roundDelayedIter_def, globalRoundSeq_succ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [min_eq_right (hn k)]

/-- One-step difference of `virtualAvg` when all workers have homogeneous iteration counts
`N k = Nmax` and `n < Nmax`. -/
theorem virtualAvg_succ_sub_of_homogeneous (D : ι → ℝ) (gradF : ι → E → E) (I : ι → ℝ)
    (N : ι → ℕ) (Nmax : ℕ) (hN : ∀ k, N k = Nmax) (η : ℝ) (W₀ : E) (t n : ℕ)
    (hn : n < Nmax) :
    virtualAvg D gradF I N η W₀ t (n + 1) - virtualAvg D gradF I N η W₀ t n =
      -η • ∑ k : ι, workerWeight D k •
        (I k • gradF k (roundNonSplitIter D gradF I N η W₀ t k n) +
          (1 - I k) • gradF k (roundDelayedPrev D gradF I N η W₀ t k n)) := by
  simp only [virtualAvg_def, roundNonSplitIter_def, roundDelayedIter_def, roundDelayedPrev_def]
  have hmin1 : ∀ k : ι, min (n + 1) (N k) = n + 1 := fun k ↦ min_eq_left (by rw [hN k]; omega)
  have hmin0 : ∀ k : ι, min n (N k) = n := fun k ↦ min_eq_left (by rw [hN k]; omega)
  have hminP : ∀ k : ι, min n (N k + 1) = n := fun k ↦ min_eq_left (by rw [hN k]; omega)
  simp_rw [hmin1, hmin0, hminP, nonSplitLocalStep_succ, delayedLocalStep_succ]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_sub, neg_smul, smul_comm η (workerWeight D k), ← smul_neg]
  congr 1
  simp only [smul_sub, smul_add]
  rw [smul_comm (I k) η, smul_comm (1 - I k) η]
  simp only [sub_eq_add_neg, neg_add]
  abel

end IterationDefs

/-! ### Lemma 1: divergence between worker iterates and virtual average -/

section LemmaOne

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_range_min {M : Type*} [AddCommMonoid M] (n B : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.range (min n B), f m = ∑ m ∈ Finset.range n, if m < B then f m else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < B
    · have h1 : min (n + 1) B = min n B + 1 := by omega
      rw [h1, Finset.sum_range_succ, ih, Finset.sum_range_succ, min_eq_left hn.le,
        ite_eq_left hn]
    · have h1 : min (n + 1) B = min n B := by omega
      rw [h1, ih, Finset.sum_range_succ, ite_eq_right hn, add_zero]

/-- Telescoping representation of `virtualAvg D gradF I N η W₀ t n` as an offset from `W_t`. -/
theorem virtualAvg_eq_sub_sum {D : ι → ℝ} (hDpos : 0 < totalData D)
    (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ) (η : ℝ) (W₀ : E) (t n : ℕ) :
    virtualAvg D gradF I N η W₀ t n =
      globalRoundSeq D gradF I N η W₀ t -
        η • ∑ m ∈ Finset.range n, ∑ j : ι, workerWeight D j •
          ((if m < N j then I j else 0) •
              gradF j (nonSplitLocalStep (gradF j) η (globalRoundSeq D gradF I N η W₀ t) m) +
           (if m < N j then 1 - I j else 0) •
              gradF j (delayedPrev (gradF j) η (globalRoundSeq D gradF I N η W₀ t) m)) := by
  let W := globalRoundSeq D gradF I N η W₀ t
  have hsplit : ∀ j : ι,
      I j • roundNonSplitIter D gradF I N η W₀ t j n +
        (1 - I j) • roundDelayedIter D gradF I N η W₀ t j n =
      W - η • ∑ m ∈ Finset.range n,
        ((if m < N j then I j else 0) • gradF j (nonSplitLocalStep (gradF j) η W m) +
         (if m < N j then 1 - I j else 0) • gradF j (delayedPrev (gradF j) η W m)) := by
    intro j
    rw [roundNonSplitIter_def, roundDelayedIter_def, nonSplitLocalStep_eq_sub_sum,
      delayedLocalStep_eq_sub_sum, sum_range_min, sum_range_min]
    have hW : I j • W + (1 - I j) • W = W := by rw [← add_smul, add_sub_cancel, one_smul]
    have hsum_eq :
        I j • (η • ∑ m ∈ Finset.range n,
          if m < N j then gradF j (nonSplitLocalStep (gradF j) η W m) else 0) +
        (1 - I j) • (η • ∑ m ∈ Finset.range n,
          if m < N j then gradF j (delayedPrev (gradF j) η W m) else 0) =
        η • ∑ m ∈ Finset.range n,
          ((if m < N j then I j else 0) • gradF j (nonSplitLocalStep (gradF j) η W m) +
           (if m < N j then 1 - I j else 0) • gradF j (delayedPrev (gradF j) η W m)) := by
      rw [smul_comm (I j) η, smul_comm (1 - I j) η, ← smul_add, Finset.smul_sum,
        Finset.smul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    have hs1 : I j • (W - η • ∑ m ∈ Finset.range n,
          if m < N j then gradF j (nonSplitLocalStep (gradF j) η W m) else 0) =
        I j • W - I j • (η • ∑ m ∈ Finset.range n,
          if m < N j then gradF j (nonSplitLocalStep (gradF j) η W m) else 0) :=
      smul_sub _ _ _
    have hs2 : (1 - I j) • (W - η • ∑ m ∈ Finset.range n,
          if m < N j then gradF j (delayedPrev (gradF j) η W m) else 0) =
        (1 - I j) • W - (1 - I j) • (η • ∑ m ∈ Finset.range n,
          if m < N j then gradF j (delayedPrev (gradF j) η W m) else 0) :=
      smul_sub _ _ _
    rw [hs1, hs2, show (I j • W - I j • (η • ∑ m ∈ Finset.range n,
        if m < N j then gradF j (nonSplitLocalStep (gradF j) η W m) else 0)) +
      ((1 - I j) • W - (1 - I j) • (η • ∑ m ∈ Finset.range n,
        if m < N j then gradF j (delayedPrev (gradF j) η W m) else 0)) =
      (I j • W + (1 - I j) • W) -
      (I j • (η • ∑ m ∈ Finset.range n,
        if m < N j then gradF j (nonSplitLocalStep (gradF j) η W m) else 0) +
       (1 - I j) • (η • ∑ m ∈ Finset.range n,
        if m < N j then gradF j (delayedPrev (gradF j) η W m) else 0)) by abel, hW, hsum_eq]
  rw [virtualAvg_def]
  simp_rw [hsplit, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_workerWeight_eq_one hDpos, one_smul]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact smul_comm (workerWeight D j) η _

/-- Jensen bound on the norm squared of a single step's weighted aggregate gradient. -/
theorem stepAggregateGrad_norm_sq_le {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    {I : ι → ℝ} (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    (gradF : ι → E → E) (N : ι → ℕ) (η : ℝ) (W : E) (m : ℕ) :
    ‖∑ j : ι, workerWeight D j •
      ((if m < N j then I j else 0) • gradF j (nonSplitLocalStep (gradF j) η W m) +
       (if m < N j then 1 - I j else 0) • gradF j (delayedPrev (gradF j) η W m))‖ ^ 2 ≤
      ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2) := by
  have hjens := norm_weighted_sum_sq_le_sum_mul_norm_sq Finset.univ
    (fun j _ ↦ workerWeight_nonneg hD hDpos j) (sum_workerWeight_eq_one hDpos)
    (fun j ↦ (if m < N j then I j else 0) • gradF j (nonSplitLocalStep (gradF j) η W m) +
      (if m < N j then 1 - I j else 0) • gradF j (delayedPrev (gradF j) η W m))
  refine hjens.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (workerWeight_nonneg hD hDpos j)
  by_cases hm : m < N j
  · simp only [hm, ↓reduceIte, min_eq_left hm.le]
    have h := norm_weighted_sum_sq_le_sum_mul_norm_sq (Finset.univ : Finset (Fin 2))
      (p := ![I j, 1 - I j])
      (fun s _ ↦ by fin_cases s <;> simp [hI0 j, sub_nonneg.mpr (hI1 j)])
      (by simp [Fin.sum_univ_two])
      (fun s ↦ if s = 0 then gradF j (nonSplitLocalStep (gradF j) η W m)
        else gradF j (delayedPrev (gradF j) η W m))
    simpa [Fin.sum_univ_two] using h
  · simp only [hm, ↓reduceIte, zero_smul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact add_nonneg (mul_nonneg (hI0 j) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (hI1 j)) (sq_nonneg _))

/-- Pointwise form of the first bound in Lemma 1 (Section 3.2, eq. `(25)`, and Appendix A,
`fed_split.tex:346–352,658–666`):
`‖w̄_{t+1}^n - w_{k,t+1}^{min n (N_k)}‖^2 ≤ 2 * η^2 * n * ∑ m ∈ range n, (...)`,
holding for all `n` and even heterogeneous `N`. -/
theorem lemma1_nonSplit_pointwise {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    {I : ι → ℝ} (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    (gradF : ι → E → E) (N : ι → ℕ) (η : ℝ) (W₀ : E) (t n : ℕ) (k : ι) :
    ‖virtualAvg D gradF I N η W₀ t n - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 ≤
      2 * η ^ 2 * (n : ℝ) * ∑ m ∈ Finset.range n,
        ((∑ j : ι, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η (globalRoundSeq D gradF I N η W₀ t)
            (min m (N j)))‖ ^ 2 +
          (1 - I j) * ‖gradF j (delayedPrev (gradF j) η (globalRoundSeq D gradF I N η W₀ t)
            (min m (N j)))‖ ^ 2)) +
        ‖gradF k (nonSplitLocalStep (gradF k) η (globalRoundSeq D gradF I N η W₀ t)
          (min m (N k)))‖ ^ 2) := by
  let W := globalRoundSeq D gradF I N η W₀ t
  let gA : ℕ → E := fun m ↦ ∑ j : ι, workerWeight D j •
    ((if m < N j then I j else 0) • gradF j (nonSplitLocalStep (gradF j) η W m) +
     (if m < N j then 1 - I j else 0) • gradF j (delayedPrev (gradF j) η W m))
  let gB : ℕ → E := fun m ↦
    (if m < N k then (1 : ℝ) else 0) • gradF k (nonSplitLocalStep (gradF k) η W m)
  have havg : virtualAvg D gradF I N η W₀ t n = W - η • ∑ m ∈ Finset.range n, gA m :=
    virtualAvg_eq_sub_sum hDpos gradF I N η W₀ t n
  have hloc : roundNonSplitIter D gradF I N η W₀ t k n =
      W - η • ∑ m ∈ Finset.range n, gB m := by
    rw [roundNonSplitIter_def, nonSplitLocalStep_eq_sub_sum, sum_range_min]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [gB]
    split_ifs <;> simp [W]
  have hdiff : virtualAvg D gradF I N η W₀ t n - roundNonSplitIter D gradF I N η W₀ t k n =
      (-η) • ((∑ m ∈ Finset.range n, gA m) - (∑ m ∈ Finset.range n, gB m)) := by
    rw [havg, hloc]
    simp only [neg_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hsplit2 : ‖(∑ m ∈ Finset.range n, gA m) - (∑ m ∈ Finset.range n, gB m)‖ ^ 2 ≤
      2 * (‖∑ m ∈ Finset.range n, gA m‖ ^ 2 + ‖∑ m ∈ Finset.range n, gB m‖ ^ 2) :=
    norm_sub_sq_le_two_mul_add_sq _ _
  have hcsA := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range n) gA
  have hcsB := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range n) gB
  rw [Finset.card_range] at hcsA hcsB
  have htermA : ∀ m ∈ Finset.range n, ‖gA m‖ ^ 2 ≤
      ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2) :=
    fun m _ ↦ stepAggregateGrad_norm_sq_le hD hDpos hI0 hI1 gradF N η W m
  have htermB : ∀ m ∈ Finset.range n, ‖gB m‖ ^ 2 ≤
      ‖gradF k (nonSplitLocalStep (gradF k) η W (min m (N k)))‖ ^ 2 := by
    intro m _
    dsimp only [gB]
    by_cases hm : m < N k
    · simp [hm, min_eq_left hm.le]
    · simp [hm]
  have hsum_le : ‖∑ m ∈ Finset.range n, gA m‖ ^ 2 + ‖∑ m ∈ Finset.range n, gB m‖ ^ 2 ≤
      (n : ℝ) * ∑ m ∈ Finset.range n,
        ((∑ j : ι, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2)) +
         ‖gradF k (nonSplitLocalStep (gradF k) η W (min m (N k)))‖ ^ 2) := by
    have hA_le : ‖∑ m ∈ Finset.range n, gA m‖ ^ 2 ≤ (n : ℝ) * ∑ m ∈ Finset.range n,
        ∑ j : ι, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2) :=
      hcsA.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htermA) (Nat.cast_nonneg _))
    have hB_le : ‖∑ m ∈ Finset.range n, gB m‖ ^ 2 ≤ (n : ℝ) * ∑ m ∈ Finset.range n,
        ‖gradF k (nonSplitLocalStep (gradF k) η W (min m (N k)))‖ ^ 2 :=
      hcsB.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htermB) (Nat.cast_nonneg _))
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add hA_le hB_le
  have hcomb : ‖(∑ m ∈ Finset.range n, gA m) - (∑ m ∈ Finset.range n, gB m)‖ ^ 2 ≤
      2 * (n : ℝ) * ∑ m ∈ Finset.range n,
        ((∑ j : ι, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2)) +
         ‖gradF k (nonSplitLocalStep (gradF k) η W (min m (N k)))‖ ^ 2) :=
    (hsplit2.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))).trans_eq
      (mul_assoc (2 : ℝ) (n : ℝ) _).symm
  exact (mul_le_mul_of_nonneg_left hcomb (sq_nonneg η)).trans_eq (by
    dsimp only [W]
    rw [← mul_assoc (η ^ 2) (2 * (n : ℝ)) _, ← mul_assoc (η ^ 2) 2 (n : ℝ),
      mul_comm (η ^ 2) 2])

/-- Pointwise form of the second bound in Lemma 1 (Section 3.2, eq. `(26)`, and Appendix A,
`fed_split.tex:346–352,669–676`):
`‖w̄_{t+1}^n - ŵ_{k,t+1}^{min n (N_k+1) - 1}‖^2` bounded in terms of the gradient norms over
`range n` and `range (n - 1)`, holding for all `n` and even heterogeneous `N`. -/
theorem lemma1_delayed_pointwise {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    {I : ι → ℝ} (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    (gradF : ι → E → E) (N : ι → ℕ) (η : ℝ) (W₀ : E) (t n : ℕ) (k : ι) :
    ‖virtualAvg D gradF I N η W₀ t n - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2 ≤
      2 * η ^ 2 *
        ((n : ℝ) * ∑ m ∈ Finset.range n, ∑ j : ι, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η (globalRoundSeq D gradF I N η W₀ t)
            (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η (globalRoundSeq D gradF I N η W₀ t)
            (min m (N j)))‖ ^ 2) +
         ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n - 1),
          ‖gradF k (delayedPrev (gradF k) η (globalRoundSeq D gradF I N η W₀ t)
            (min m (N k)))‖ ^ 2) := by
  let W := globalRoundSeq D gradF I N η W₀ t
  let gA : ℕ → E := fun m ↦ ∑ j : ι, workerWeight D j •
    ((if m < N j then I j else 0) • gradF j (nonSplitLocalStep (gradF j) η W m) +
     (if m < N j then 1 - I j else 0) • gradF j (delayedPrev (gradF j) η W m))
  let gB : ℕ → E := fun m ↦
    (if m < N k then (1 : ℝ) else 0) • gradF k (delayedPrev (gradF k) η W m)
  have havg : virtualAvg D gradF I N η W₀ t n = W - η • ∑ m ∈ Finset.range n, gA m :=
    virtualAvg_eq_sub_sum hDpos gradF I N η W₀ t n
  have hloc : roundDelayedPrev D gradF I N η W₀ t k n =
      W - η • ∑ m ∈ Finset.range (n - 1), gB m := by
    rw [roundDelayedPrev_def, delayedPrev_eq_sub_sum]
    have hmin_eq : min n (N k + 1) - 1 = min (n - 1) (N k) := by omega
    rw [hmin_eq, sum_range_min]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [gB]
    split_ifs <;> simp [W]
  have hdiff : virtualAvg D gradF I N η W₀ t n - roundDelayedPrev D gradF I N η W₀ t k n =
      (-η) • ((∑ m ∈ Finset.range n, gA m) - (∑ m ∈ Finset.range (n - 1), gB m)) := by
    rw [havg, hloc]
    simp only [neg_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have hsplit2 := norm_sub_sq_le_two_mul_add_sq
    (∑ m ∈ Finset.range n, gA m) (∑ m ∈ Finset.range (n - 1), gB m)
  have hcsA := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range n) gA
  have hcsB := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range (n - 1)) gB
  rw [Finset.card_range] at hcsA hcsB
  have htermA : ∀ m ∈ Finset.range n, ‖gA m‖ ^ 2 ≤
      ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2) :=
    fun m _ ↦ stepAggregateGrad_norm_sq_le hD hDpos hI0 hI1 gradF N η W m
  have htermB : ∀ m ∈ Finset.range (n - 1), ‖gB m‖ ^ 2 ≤
      ‖gradF k (delayedPrev (gradF k) η W (min m (N k)))‖ ^ 2 := by
    intro m _
    dsimp only [gB]
    by_cases hm : m < N k
    · simp [hm, min_eq_left hm.le]
    · simp [hm]
  have hA_le : ‖∑ m ∈ Finset.range n, gA m‖ ^ 2 ≤ (n : ℝ) * ∑ m ∈ Finset.range n,
      ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2) :=
    hcsA.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htermA) (Nat.cast_nonneg _))
  have hB_le : ‖∑ m ∈ Finset.range (n - 1), gB m‖ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) *
      ∑ m ∈ Finset.range (n - 1), ‖gradF k (delayedPrev (gradF k) η W (min m (N k)))‖ ^ 2 :=
    hcsB.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htermB) (Nat.cast_nonneg _))
  have hcomb : ‖(∑ m ∈ Finset.range n, gA m) - (∑ m ∈ Finset.range (n - 1), gB m)‖ ^ 2 ≤
      2 * ((n : ℝ) * ∑ m ∈ Finset.range n, ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η W (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η W (min m (N j)))‖ ^ 2) +
       ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n - 1),
        ‖gradF k (delayedPrev (gradF k) η W (min m (N k)))‖ ^ 2) :=
    hsplit2.trans (mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hcomb (sq_nonneg η)).trans_eq (by
    dsimp only [W]
    rw [mul_left_comm (η ^ 2) 2 _, ← mul_assoc 2 (η ^ 2) _])

/-- Second-moment gradient bound along the local iterates during round `t` up to step `n`. -/
@[expose, nolint defsWithUnderscore]
def RoundIterGradSqBound {Ω : Type*} [MeasureSpace Ω] (μ : Measure Ω)
    {D : ι → ℝ} (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : Ω → E) (t n : ℕ) (G : ℝ) : Prop :=
  ∀ m < n, ∀ j : ι,
    Integrable (fun ω ↦ ‖gradF j (nonSplitLocalStep (gradF j) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) μ ∧
    Integrable (fun ω ↦ ‖gradF j (delayedPrev (gradF j) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) μ ∧
    (∫ ω, ‖gradF j (nonSplitLocalStep (gradF j) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ ≤ G ^ 2) ∧
    (∫ ω, ‖gradF j (delayedPrev (gradF j) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ ≤ G ^ 2)

/-- Definitional equality for `RoundIterGradSqBound`. -/
theorem roundIterGradSqBound_def {Ω : Type*} [MeasureSpace Ω] (μ : Measure Ω)
    {D : ι → ℝ} (gradF : ι → E → E) (I : ι → ℝ) (N : ι → ℕ)
    (η : ℝ) (W₀ : Ω → E) (t n : ℕ) (G : ℝ) :
    RoundIterGradSqBound μ (D := D) gradF I N η W₀ t n G =
      (∀ m < n, ∀ j : ι,
        Integrable (fun ω ↦ ‖gradF j (nonSplitLocalStep (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) μ ∧
        Integrable (fun ω ↦ ‖gradF j (delayedPrev (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) μ ∧
        (∫ ω, ‖gradF j (nonSplitLocalStep (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ ≤ G ^ 2) ∧
        (∫ ω, ‖gradF j (delayedPrev (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ ≤ G ^ 2)) := rfl

/-- Monotonicity of `RoundIterGradSqBound` in the horizon `n' ≤ n`. -/
theorem RoundIterGradSqBound.mono {Ω : Type*} [MeasureSpace Ω] {μ : Measure Ω}
    {D : ι → ℝ} {gradF : ι → E → E} {I : ι → ℝ} {N : ι → ℕ}
    {η : ℝ} {W₀ : Ω → E} {t n n' : ℕ} {G : ℝ}
    (hG : RoundIterGradSqBound μ (D := D) gradF I N η W₀ t n G) (hn : n' ≤ n) :
    RoundIterGradSqBound μ (D := D) gradF I N η W₀ t n' G :=
  fun m hm j ↦ hG m (hm.trans_le hn) j

/-- **Lemma 1 (part 1, expectation form)**:
`∫ ω, ‖w̄_{t+1}^n(ω) - w_{k,t+1}^{min n (N_k)}(ω)‖^2 ∂μ ≤ 4 * η^2 * n^2 * G^2`. -/
theorem lemma1_nonSplit_expectation {Ω : Type*} [MeasureSpace Ω] (μ : Measure Ω)
    {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    {I : ι → ℝ} (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    (gradF : ι → E → E) (N : ι → ℕ) (η : ℝ) (W₀ : Ω → E) (t n : ℕ) (k : ι)
    {G : ℝ} (hG : RoundIterGradSqBound μ (D := D) gradF I N η W₀ t n G)
    (hint : Integrable (fun ω ↦ ‖virtualAvg D gradF I N η (W₀ ω) t n -
      roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2) μ) :
    ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂μ ≤
      4 * η ^ 2 * (n : ℝ) ^ 2 * G ^ 2 := by
  let rhs : ℕ → Ω → ℝ := fun m ω ↦
    (∑ j : ι, workerWeight D j *
      (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
        (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
       (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
        (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2)) +
    ‖gradF k (nonSplitLocalStep (gradF k) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N k)))‖ ^ 2
  have hterm_int : ∀ m ∈ Finset.range n, Integrable (rhs m) μ := by
    intro m hm
    rw [Finset.mem_range] at hm
    refine Integrable.add (integrable_finsetSum Finset.univ fun j _ ↦ ?_) (hG m hm k).1
    exact ((hG m hm j).1.const_mul (I j) |>.add
      ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
  have hsum_int : Integrable (fun ω ↦ 2 * η ^ 2 * (n : ℝ) * ∑ m ∈ Finset.range n, rhs m ω) μ :=
    (integrable_finsetSum (Finset.range n) hterm_int).const_mul _
  have hmono : ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
      roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂μ ≤
      ∫ ω, 2 * η ^ 2 * (n : ℝ) * ∑ m ∈ Finset.range n, rhs m ω ∂μ :=
    integral_mono hint hsum_int fun ω ↦
      lemma1_nonSplit_pointwise hD hDpos hI0 hI1 gradF N η (W₀ ω) t n k
  have hterm_bd : ∀ m ∈ Finset.range n, ∫ ω, rhs m ω ∂μ ≤ 2 * G ^ 2 := by
    intro m hm
    rw [Finset.mem_range] at hm
    dsimp only [rhs]
    have hsum_j_int : Integrable (fun ω ↦ ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2)) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hG m hm j).1.const_mul (I j) |>.add
          ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
    rw [integral_add hsum_j_int (hG m hm k).1]
    have h1 : ∫ ω, ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ ≤ G ^ 2 := by
      have hsum_j_eq :
          ∫ ω, ∑ j : ι, workerWeight D j *
            (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
             (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ =
          ∑ j : ι, ∫ ω, workerWeight D j *
            (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
             (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ :=
        integral_finsetSum Finset.univ fun j _ ↦
          ((hG m hm j).1.const_mul (I j) |>.add
            ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
      rw [hsum_j_eq]
      calc ∑ j : ι, ∫ ω, workerWeight D j *
            (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
             (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ
          = ∑ j : ι, workerWeight D j *
              (I j * ∫ ω, ‖gradF j (nonSplitLocalStep (gradF j) η
                (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ +
               (1 - I j) * ∫ ω, ‖gradF j (delayedPrev (gradF j) η
                (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul, integral_add ((hG m hm j).1.const_mul _)
              ((hG m hm j).2.1.const_mul _), integral_const_mul, integral_const_mul]
        _ ≤ ∑ j : ι, workerWeight D j * (I j * G ^ 2 + (1 - I j) * G ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left (hG m hm j).2.2.1 (hI0 j))
              (mul_le_mul_of_nonneg_left (hG m hm j).2.2.2 (sub_nonneg.mpr (hI1 j))))
              (workerWeight_nonneg hD hDpos j)
        _ = G ^ 2 := by
            simp only [show ∀ j, I j * G ^ 2 + (1 - I j) * G ^ 2 = G ^ 2 from fun j ↦ by ring,
              ← Finset.sum_mul, sum_workerWeight_eq_one hDpos, one_mul]
    linarith [(hG m hm k).2.2.1]
  rw [integral_const_mul, integral_finsetSum (Finset.range n) hterm_int] at hmono
  have hsum_bd : ∑ m ∈ Finset.range n, ∫ ω, rhs m ω ∂μ ≤ (n : ℝ) * (2 * G ^ 2) := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum hterm_bd
  calc ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂μ
      ≤ 2 * η ^ 2 * (n : ℝ) * ∑ m ∈ Finset.range n, ∫ ω, rhs m ω ∂μ := hmono
    _ ≤ 2 * η ^ 2 * (n : ℝ) * ((n : ℝ) * (2 * G ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = 4 * η ^ 2 * (n : ℝ) ^ 2 * G ^ 2 := by ring

/-- **Lemma 1 (part 2, expectation form)**:
`∫ ω, ‖w̄_{t+1}^n(ω) - ŵ_{k,t+1}^{min n (N_k+1) - 1}(ω)‖^2 ∂μ` is bounded by
`2 * η^2 * (n^2 + (n - 1)^2) * G^2`. -/
theorem lemma1_delayed_expectation {Ω : Type*} [MeasureSpace Ω] (μ : Measure Ω)
    {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    {I : ι → ℝ} (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    (gradF : ι → E → E) (N : ι → ℕ) (η : ℝ) (W₀ : Ω → E) (t n : ℕ) (k : ι)
    {G : ℝ} (hG : RoundIterGradSqBound μ (D := D) gradF I N η W₀ t n G)
    (hint : Integrable (fun ω ↦ ‖virtualAvg D gradF I N η (W₀ ω) t n -
      roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2) μ) :
    ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂μ ≤
      2 * η ^ 2 * ((n : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) ^ 2) * G ^ 2 := by
  let rhsA : ℕ → Ω → ℝ := fun m ω ↦ ∑ j : ι, workerWeight D j *
    (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
     (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2)
  let rhsB : ℕ → Ω → ℝ := fun m ω ↦
    ‖gradF k (delayedPrev (gradF k) η
      (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N k)))‖ ^ 2
  have hA_int : ∀ m ∈ Finset.range n, Integrable (rhsA m) μ := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((hG m hm j).1.const_mul (I j) |>.add
        ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
  have hB_int : ∀ m ∈ Finset.range (n - 1), Integrable (rhsB m) μ := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact (hG m (lt_of_lt_of_le hm (Nat.sub_le n 1)) k).2.1
  have hsumA_int : Integrable (fun ω ↦ (n : ℝ) * ∑ m ∈ Finset.range n, rhsA m ω) μ :=
    (integrable_finsetSum (Finset.range n) hA_int).const_mul _
  have hsumB_int : Integrable (fun ω ↦ ((n - 1 : ℕ) : ℝ) *
      ∑ m ∈ Finset.range (n - 1), rhsB m ω) μ :=
    (integrable_finsetSum (Finset.range (n - 1)) hB_int).const_mul _
  have htot_int : Integrable (fun ω ↦ 2 * η ^ 2 *
      ((n : ℝ) * ∑ m ∈ Finset.range n, rhsA m ω +
       ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n - 1), rhsB m ω)) μ :=
    (hsumA_int.add hsumB_int).const_mul _
  have hmono := integral_mono hint htot_int fun ω ↦
    lemma1_delayed_pointwise hD hDpos hI0 hI1 gradF N η (W₀ ω) t n k
  rw [integral_const_mul, integral_add hsumA_int hsumB_int, integral_const_mul,
    integral_const_mul, integral_finsetSum (Finset.range n) hA_int,
    integral_finsetSum (Finset.range (n - 1)) hB_int] at hmono
  have hA_bd : ∀ m ∈ Finset.range n, ∫ ω, rhsA m ω ∂μ ≤ G ^ 2 := by
    intro m hm
    rw [Finset.mem_range] at hm
    dsimp only [rhsA]
    have hsum_j_eq :
        ∫ ω, ∑ j : ι, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
            (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
            (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ =
        ∑ j : ι, ∫ ω, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
            (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
            (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ :=
      integral_finsetSum Finset.univ fun j _ ↦
        ((hG m hm j).1.const_mul (I j) |>.add
          ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
    rw [hsum_j_eq]
    calc ∑ j : ι, ∫ ω, workerWeight D j *
          (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
            (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
           (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
            (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) ∂μ
        = ∑ j : ι, workerWeight D j *
            (I j * ∫ ω, ‖gradF j (nonSplitLocalStep (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ +
             (1 - I j) * ∫ ω, ‖gradF j (delayedPrev (gradF j) η
              (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 ∂μ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, integral_add ((hG m hm j).1.const_mul _)
            ((hG m hm j).2.1.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ ∑ j : ι, workerWeight D j * (I j * G ^ 2 + (1 - I j) * G ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hG m hm j).2.2.1 (hI0 j))
            (mul_le_mul_of_nonneg_left (hG m hm j).2.2.2 (sub_nonneg.mpr (hI1 j))))
            (workerWeight_nonneg hD hDpos j)
      _ = G ^ 2 := by
          simp only [show ∀ j, I j * G ^ 2 + (1 - I j) * G ^ 2 = G ^ 2 from fun j ↦ by ring,
            ← Finset.sum_mul, sum_workerWeight_eq_one hDpos, one_mul]
  have hB_bd : ∀ m ∈ Finset.range (n - 1), ∫ ω, rhsB m ω ∂μ ≤ G ^ 2 := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact (hG m (lt_of_lt_of_le hm (Nat.sub_le n 1)) k).2.2.2
  have hsumA_bd : ∑ m ∈ Finset.range n, ∫ ω, rhsA m ω ∂μ ≤ (n : ℝ) * G ^ 2 := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hA_bd
  have hsumB_bd : ∑ m ∈ Finset.range (n - 1), ∫ ω, rhsB m ω ∂μ ≤ ((n - 1 : ℕ) : ℝ) * G ^ 2 := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hB_bd
  calc ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂μ
      ≤ 2 * η ^ 2 * ((n : ℝ) * ∑ m ∈ Finset.range n, ∫ ω, rhsA m ω ∂μ +
          ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n - 1), ∫ ω, rhsB m ω ∂μ) := hmono
    _ ≤ 2 * η ^ 2 * ((n : ℝ) * ((n : ℝ) * G ^ 2) +
          ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) * G ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hsumA_bd (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hsumB_bd (Nat.cast_nonneg _))) (by positivity)
    _ = 2 * η ^ 2 * ((n : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) ^ 2) * G ^ 2 := by ring

end LemmaOne

end Papers.arxiv_2209_02428
