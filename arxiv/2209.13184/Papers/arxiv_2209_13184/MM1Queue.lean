module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C Fu, "Using Importance
   Samping in Estimating Weak Derivative", arXiv:2209.13184 (v1),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_13184.WeakDerivative
public import PaperLib.Probability.Queueing.LindleyRecursion

/-!
# M/M/1 FCFS Queue System Time and ISWD Estimators

Formalizes the queueing model and weak-derivative / ISWD estimators from Section 3.3
("ISWD estimator in M/M/1 FCFS queue") of Cheng Jie and Michael C. Fu,
*Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v1`):
1. **System time $T_N(X_1, \dots, X_N, A_1, \dots, A_N)$ of customer $N$** (`fcfsSystemTime`):
   constructed directly from the single-server FIFO Lindley waiting-time recursion
   `ProbabilityTheory.lindleyWait` (`PaperLib.Probability.Queueing.LindleyRecursion`),
   satisfying $T_1 = X_1$, $T_{k+1} = \max(0, T_k - A_k) + X_{k+1}$, nonnegativity, and the
   workload bound $T_N \le \sum_{i=1}^N X_i$.
2. **Classical WD and single-run ISWD estimators for $T_N$** (`mm1WdEstimator`,
   `mm1IswdEstimator`, `mm1ExpIswdEstimator`):
   specialization to i.i.d. exponential service times $X_i \sim \mathrm{Exp}(\theta)$ with
   $c(\theta) = \theta^{-1}$ and likelihood ratios $f^+(X_i)/f(X_i) = X_i/\theta$,
   $f^-(X_i)/f(X_i) = 1$, yielding the explicit single-run estimator
   $\frac{1}{\theta} \sum_{i=1}^N T_N(\mathbf{X}, \mathbf{A})\bigl(\frac{X_i}{\theta} - 1\bigr)$.
3. **Truncated exponential moment kernels** (`expMomentKernel`):
   integrable dominating kernels $x^k e^{-rx}\mathbf{1}_{x \ge 0}$ with closed-form moments
   $k! / r^{k+1}$ used in `Papers.arxiv_2209_13184.MM1QueueUnbiasedness`.

## Main declarations

- `Papers.arxiv_2209_13184.fcfsSystemTime`: system time $T_N(X, A)$ of the $N$-th customer in a
  single-server FCFS queue built on `ProbabilityTheory.lindleyWait`.
- `Papers.arxiv_2209_13184.fcfsSystemTime_one` and
  `Papers.arxiv_2209_13184.fcfsSystemTime_succ_succ`: base case and FCFS recursion for $T_N$.
- `Papers.arxiv_2209_13184.fcfsSystemTime_nonneg` and
  `Papers.arxiv_2209_13184.fcfsSystemTime_le_sum`: nonnegativity and linear upper bound.
- `Papers.arxiv_2209_13184.mm1WdEstimator`, `Papers.arxiv_2209_13184.mm1IswdEstimator`,
  `Papers.arxiv_2209_13184.mm1ExpIswdEstimator`: classical WD and explicit exponential ISWD
  estimators for $T_N$.
- `Papers.arxiv_2209_13184.mm1IswdEstimator_exponential_eq`: algebraic reduction to
  $\theta^{-1} \sum_{i=1}^N T_N(X, A)(X_i/\theta - 1)$.

## Source correspondence

- `main.tex`, Section 3.3 (lines 523–603):
  - System time notation $T_N(X_1, \dots, X_N, A_1, \dots, A_N)$ (lines 528–544):
    `fcfsSystemTime`, `fcfsSystemTime_one`, `fcfsSystemTime_succ_succ`.
  - Typical weak derivative estimator, Equation (16) (lines 546–570): `mm1WdEstimator`.
  - ISWD estimator, Equation (17) (lines 581–603): `mm1IswdEstimator`, `mm1ExpIswdEstimator`,
    `mm1IswdEstimator_exponential_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2209_13184

section FCFSSystemTime

/-- Zero-extended sequence on `ℕ` from a finite vector `Fin N → ℝ`. -/
noncomputable def extendFinSeq {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then v ⟨k, h⟩ else 0

lemma extendFinSeq_def {N : ℕ} (v : Fin N → ℝ) :
    extendFinSeq v = fun k : ℕ ↦ if h : k < N then v ⟨k, h⟩ else 0 := rfl

@[simp]
lemma extendFinSeq_of_lt {N : ℕ} (v : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    extendFinSeq v k = v ⟨k, hk⟩ := by
  simp [extendFinSeq_def, hk]

/-- System time (sojourn time) $T_N(X_1, \dots, X_N, A_1, \dots, A_N)$ of the $N$-th customer in
a single-server FCFS queue with service times $X_1, \dots, X_N$ and interarrival times
$A_1, \dots, A_N$, defined from the Lindley waiting-time sequence
`ProbabilityTheory.lindleyWait 0`. For $N = 0$, returns $0$. -/
noncomputable def fcfsSystemTime : ∀ {N : ℕ}, (Fin N → ℝ) → (Fin N → ℝ) → ℝ
  | 0, _, _ => 0
  | N + 1, X, A =>
      lindleyWait 0 (extendFinSeq X) (extendFinSeq A) N + X ⟨N, Nat.lt_succ_self N⟩

lemma fcfsSystemTime_def {N : ℕ} :
    (fcfsSystemTime : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) =
      match N with
      | 0 => fun _ _ ↦ 0
      | n + 1 => fun X A ↦
          lindleyWait 0 (extendFinSeq X) (extendFinSeq A) n + X ⟨n, Nat.lt_succ_self n⟩ := by
  ext X A
  cases N <;> rfl

@[simp]
lemma fcfsSystemTime_zero (X A : Fin 0 → ℝ) :
    fcfsSystemTime X A = 0 := rfl

/-- First customer system time: $T_1(X, A) = X_0$. -/
@[simp]
theorem fcfsSystemTime_one (X A : Fin 1 → ℝ) :
    fcfsSystemTime X A = X 0 := by
  rw [fcfsSystemTime_def]
  simp

private lemma lindleyWait_extendFinSeq_congr {N : ℕ} (X A : Fin (N + 2) → ℝ) (k : ℕ)
    (hk : k ≤ N + 1) :
    lindleyWait 0 (extendFinSeq fun i : Fin (N + 1) ↦ X i.castSucc)
      (extendFinSeq fun i : Fin (N + 1) ↦ A i.castSucc) k =
    lindleyWait 0 (extendFinSeq X) (extendFinSeq A) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [lindleyWait_succ]
    rw [ih (Nat.le_of_succ_le hk)]
    have hk1 : k < N + 1 := Nat.lt_of_succ_le hk
    have hk2 : k < N + 2 := Nat.lt_succ_of_lt hk1
    simp [extendFinSeq_of_lt _ hk1, extendFinSeq_of_lt _ hk2]

/-- FCFS system-time recursion:
$T_{N+2}(X, A) = \max(0, T_{N+1}(X_{\le N}, A_{\le N}) - A_N) + X_{N+1}$. -/
theorem fcfsSystemTime_succ_succ {N : ℕ} (X A : Fin (N + 2) → ℝ) :
    fcfsSystemTime X A =
      max 0 (fcfsSystemTime (fun i : Fin (N + 1) ↦ X i.castSucc)
        (fun i : Fin (N + 1) ↦ A i.castSucc) - A ⟨N, by omega⟩) +
        X ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by
  rw [fcfsSystemTime_def, fcfsSystemTime_def]
  dsimp only
  rw [lindleyWait_succ, lindleyWait_extendFinSeq_congr X A N (Nat.le_succ N)]
  simp [add_sub_assoc]

/-- Nonnegativity of $T_N(X, A)$ when all service times $X_i \ge 0$. -/
theorem fcfsSystemTime_nonneg {N : ℕ} {X A : Fin N → ℝ} (hX : ∀ i, 0 ≤ X i) :
    0 ≤ fcfsSystemTime X A := by
  cases N with
  | zero => simp
  | succ n =>
    rw [fcfsSystemTime_def]
    exact add_nonneg (lindleyWait_nonneg le_rfl _ _ n) (hX _)

/-- Linear workload upper bound $T_N(X, A) \le \sum_{i=1}^N X_i$ when $X_i \ge 0$ and
$A_i \ge 0$. -/
theorem fcfsSystemTime_le_sum {N : ℕ} {X A : Fin N → ℝ}
    (hX : ∀ i, 0 ≤ X i) (hA : ∀ i, 0 ≤ A i) :
    fcfsSystemTime X A ≤ ∑ i : Fin N, X i := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [fcfsSystemTime_succ_succ, Fin.sum_univ_castSucc]
      have hsub : fcfsSystemTime (fun i : Fin (m + 1) ↦ X i.castSucc)
          (fun i : Fin (m + 1) ↦ A i.castSucc) - A ⟨m, by omega⟩ ≤
          ∑ i : Fin (m + 1), X i.castSucc := by
        have h1 := ih (fun i ↦ hX i.castSucc) (fun i ↦ hA i.castSucc)
        have hA_m : 0 ≤ A ⟨m, by omega⟩ := hA _
        linarith
      have hsum_nonneg : 0 ≤ ∑ i : Fin (m + 1), X i.castSucc :=
        sum_nonneg fun i _ ↦ hX i.castSucc
      have hmax : max 0 (fcfsSystemTime (fun i : Fin (m + 1) ↦ X i.castSucc)
          (fun i : Fin (m + 1) ↦ A i.castSucc) - A ⟨m, by omega⟩) ≤
          ∑ i : Fin (m + 1), X i.castSucc :=
        max_le hsum_nonneg hsub
      simp only [Fin.last] at *
      linarith

/-- Measurability of `fun X ↦ fcfsSystemTime X A` for any fixed interarrival vector `A`. -/
theorem measurable_fcfsSystemTime_left (N : ℕ) (A : Fin N → ℝ) :
    Measurable (fun X : Fin N → ℝ ↦ fcfsSystemTime X A) := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    cases n with
    | zero =>
      simpa [fcfsSystemTime_one] using measurable_pi_apply (0 : Fin 1)
    | succ m =>
      have hrec : (fun X : Fin (m + 2) → ℝ ↦ fcfsSystemTime X A) =
          fun X ↦ max 0 (fcfsSystemTime (fun i : Fin (m + 1) ↦ X i.castSucc)
            (fun i : Fin (m + 1) ↦ A i.castSucc) - A ⟨m, by omega⟩) +
            X ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        ext X
        exact fcfsSystemTime_succ_succ X A
      rw [hrec]
      have hproj : Measurable (fun X : Fin (m + 2) → ℝ ↦
          fun i : Fin (m + 1) ↦ X i.castSucc) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
      have hprev := (ih (fun i : Fin (m + 1) ↦ A i.castSucc)).comp hproj
      exact (measurable_const.max (hprev.sub_const _)).add (measurable_pi_apply _)

end FCFSSystemTime

section MM1Estimators

/-- Classical weak derivative estimator for the $N$-th customer system time in an M/M/1 FCFS
queue (Equation (16), `main.tex:562-570`):
$c(\theta) \sum_{i=1}^N \bigl(T_N(X_1, \dots, X_i^+, \dots, X_N, A) -
T_N(X_1, \dots, X_i^-, \dots, X_N, A)\bigr)$. -/
noncomputable def mm1WdEstimator {N : ℕ} (cθ : ℝ) (X XPos XNeg A : Fin N → ℝ) : ℝ :=
  wdIidEstimator cθ (fun x ↦ fcfsSystemTime x A) X XPos XNeg

lemma mm1WdEstimator_def {N : ℕ} (cθ : ℝ) :
    mm1WdEstimator (N := N) cθ = fun X XPos XNeg A ↦
      wdIidEstimator cθ (fun x ↦ fcfsSystemTime x A) X XPos XNeg := rfl

/-- Evaluation lemma for `mm1WdEstimator`. -/
@[simp]
lemma mm1WdEstimator_apply {N : ℕ} (cθ : ℝ) (X XPos XNeg A : Fin N → ℝ) :
    mm1WdEstimator cθ X XPos XNeg A =
      wdIidEstimator cθ (fun x ↦ fcfsSystemTime x A) X XPos XNeg := rfl

/-- General ISWD estimator for the $N$-th customer system time in an M/M/1 FCFS queue
(Equation (17), `main.tex:581-603`):
$\sum_{i=1}^N c(\theta) T_N(X, A) \bigl(\frac{f^+(X_i)}{f(X_i)} - \frac{f^-(X_i)}{f(X_i)}\bigr)$. -/
noncomputable def mm1IswdEstimator {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ)
    (X A : Fin N → ℝ) : ℝ :=
  iswdIidEstimator cθ f fPos fNeg (fun x ↦ fcfsSystemTime x A) X

lemma mm1IswdEstimator_def {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ) :
    mm1IswdEstimator (N := N) cθ f fPos fNeg = fun X A ↦
      iswdIidEstimator cθ f fPos fNeg (fun x ↦ fcfsSystemTime x A) X := rfl

/-- Evaluation lemma for `mm1IswdEstimator`. -/
@[simp]
lemma mm1IswdEstimator_apply {N : ℕ} (cθ : ℝ) (f fPos fNeg : ℝ → ℝ)
    (X A : Fin N → ℝ) :
    mm1IswdEstimator cθ f fPos fNeg X A =
      iswdIidEstimator cθ f fPos fNeg (fun x ↦ fcfsSystemTime x A) X := rfl

/-- Explicit M/M/1 ISWD estimator for i.i.d. $\mathrm{Exp}(\theta)$ service times:
$\frac{1}{\theta} \sum_{i=1}^N T_N(X, A) \bigl(\frac{X_i}{\theta} - 1\bigr)$. -/
noncomputable def mm1ExpIswdEstimator {N : ℕ} (θ : ℝ) (X A : Fin N → ℝ) : ℝ :=
  θ⁻¹ * ∑ i : Fin N, fcfsSystemTime X A * (X i / θ - 1)

lemma mm1ExpIswdEstimator_def {N : ℕ} (θ : ℝ) :
    mm1ExpIswdEstimator (N := N) θ = fun X A ↦
      θ⁻¹ * ∑ i : Fin N, fcfsSystemTime X A * (X i / θ - 1) := rfl

/-- Evaluation lemma for `mm1ExpIswdEstimator`. -/
@[simp]
lemma mm1ExpIswdEstimator_apply {N : ℕ} (θ : ℝ) (X A : Fin N → ℝ) :
    mm1ExpIswdEstimator θ X A = θ⁻¹ * ∑ i : Fin N, fcfsSystemTime X A * (X i / θ - 1) := rfl

/-- Reduction of `mm1IswdEstimator` to `mm1ExpIswdEstimator` for $\mathrm{Exp}(\theta)$ service
times when $X_i > 0$. -/
theorem mm1IswdEstimator_exponential_eq {N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {X A : Fin N → ℝ} (hX : ∀ i, 0 < X i) :
    mm1IswdEstimator (expWeakCoeff θ) (fun x ↦ exponentialPDFReal θ⁻¹ x)
      (expPosDensity θ) (expNegDensity θ) X A =
      mm1ExpIswdEstimator θ X A := by
  simp only [mm1IswdEstimator_apply, iswdIidEstimator_apply, mm1ExpIswdEstimator_apply,
    expWeakCoeff_apply]
  rw [mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exp_likelihoodRatio_pos hθ (hX i), exp_likelihoodRatio_neg hθ (hX i)]
  ring

end MM1Estimators

section ExponentialMomentKernels

/-- One-sided polynomial-exponential moment kernel $x^k e^{-rx}\mathbf{1}_{x \ge 0}$. -/
noncomputable def expMomentKernel (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ k * Real.exp (-(r * x)) else 0

lemma expMomentKernel_def (r : ℝ) (k : ℕ) :
    expMomentKernel r k = fun x ↦ if 0 ≤ x then x ^ k * Real.exp (-(r * x)) else 0 := rfl

/-- Evaluation lemma for `expMomentKernel`. -/
@[simp]
lemma expMomentKernel_apply (r : ℝ) (k : ℕ) (x : ℝ) :
    expMomentKernel r k x = if 0 ≤ x then x ^ k * Real.exp (-(r * x)) else 0 := rfl

/-- Nonnegativity of `expMomentKernel`. -/
lemma expMomentKernel_nonneg (r : ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ expMomentKernel r k x := by
  rw [expMomentKernel_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Representation of `expMomentKernel r k` as a scalar multiple of `gammaPDFReal (k + 1) r`. -/
lemma expMomentKernel_eq_gammaPDFReal {r : ℝ} (hr : 0 < r) (k : ℕ) (x : ℝ) :
    expMomentKernel r k x =
      (Real.Gamma ((k : ℝ) + 1) / r ^ ((k : ℝ) + 1)) *
        gammaPDFReal ((k : ℝ) + 1) r x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hΓ : Real.Gamma ((k : ℝ) + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hk_pos)
  have hr_pow : r ^ ((k : ℝ) + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hgam : gammaPDFReal ((k : ℝ) + 1) r x =
      if 0 ≤ x then
        r ^ ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1) * x ^ ((k : ℝ) + 1 - 1) *
          Real.exp (-(r * x))
      else 0 := rfl
  rw [expMomentKernel_apply, hgam, add_sub_cancel_right]
  split_ifs with hx
  · rw [Real.rpow_natCast]
    field_simp [hΓ, hr_pow]
  · simp

/-- Lebesgue integrability of `expMomentKernel r k` for `r > 0`. -/
lemma integrable_expMomentKernel {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (expMomentKernel r k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : ∫⁻ x, gammaPDF ((k : ℝ) + 1) r x = 1 :=
    lintegral_gammaPDF_eq_one hk_pos hr
  have hcongr : (fun x ↦ ENNReal.ofReal (gammaPDFReal ((k : ℝ) + 1) r x)) =
      gammaPDF ((k : ℝ) + 1) r := by
    ext x
    rw [gammaPDF_eq]
    rfl
  have hnonneg : ∀ x, 0 ≤ gammaPDFReal ((k : ℝ) + 1) r x :=
    gammaPDFReal_nonneg hk_pos hr
  have hgam : Integrable (gammaPDFReal ((k : ℝ) + 1) r) :=
    ⟨(measurable_gammaPDFReal ((k : ℝ) + 1) r).aestronglyMeasurable, by
      simp only [HasFiniteIntegral, Real.eNorm_of_nonneg (hnonneg _)]
      rw [hcongr, h1]
      exact ENNReal.one_lt_top⟩
  have heq : expMomentKernel r k =
      fun x ↦ (Real.Gamma ((k : ℝ) + 1) / r ^ ((k : ℝ) + 1)) *
        gammaPDFReal ((k : ℝ) + 1) r x := by
    ext x
    exact expMomentKernel_eq_gammaPDFReal hr k x
  rw [heq]
  exact hgam.const_mul _

/-- Exact integral $\int_0^\infty x^k e^{-rx}\,dx = k! / r^{k+1}$. -/
lemma integral_expMomentKernel {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ x, expMomentKernel r k x = (Nat.factorial k : ℝ) / r ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : ∫⁻ x, gammaPDF ((k : ℝ) + 1) r x = 1 :=
    lintegral_gammaPDF_eq_one hk_pos hr
  have hcongr : (fun x ↦ ENNReal.ofReal (gammaPDFReal ((k : ℝ) + 1) r x)) =
      gammaPDF ((k : ℝ) + 1) r := by
    ext x
    rw [gammaPDF_eq]
    rfl
  have hnonneg : ∀ x, 0 ≤ gammaPDFReal ((k : ℝ) + 1) r x :=
    gammaPDFReal_nonneg hk_pos hr
  have hgam : Integrable (gammaPDFReal ((k : ℝ) + 1) r) :=
    ⟨(measurable_gammaPDFReal ((k : ℝ) + 1) r).aestronglyMeasurable, by
      simp only [HasFiniteIntegral, Real.eNorm_of_nonneg (hnonneg _)]
      rw [hcongr, h1]
      exact ENNReal.one_lt_top⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hgam (Filter.Eventually.of_forall hnonneg)
  rw [hcongr, h1] at hof
  have hint_one : ∫ x, gammaPDFReal ((k : ℝ) + 1) r x = 1 := ENNReal.ofReal_eq_one.mp hof
  have heq : expMomentKernel r k =
      fun x ↦ (Real.Gamma ((k : ℝ) + 1) / r ^ ((k : ℝ) + 1)) *
        gammaPDFReal ((k : ℝ) + 1) r x := by
    ext x
    exact expMomentKernel_eq_gammaPDFReal hr k x
  rw [heq, integral_const_mul, hint_one, mul_one, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_add_one, Real.rpow_natCast]

/-- Product-space integrability of multi-index `expMomentKernel` products on `Fin N → ℝ`. -/
lemma integrable_prod_expMomentKernel {N : ℕ} {r : ℝ} (hr : 0 < r) (deg : Fin N → ℕ) :
    Integrable (fun x : Fin N → ℝ ↦ ∏ j : Fin N, expMomentKernel r (deg j) (x j)) :=
  Integrable.fintype_prod fun j ↦ integrable_expMomentKernel hr (deg j)

/-- Multiplying a product of `expMomentKernel`s by `x k` increments coordinate `k`'s degree by `1`
when `0 ≤ x k`. -/
lemma mul_prod_expMomentKernel_eq {N : ℕ} (r : ℝ) (deg : Fin N → ℕ) (k : Fin N)
    {x : Fin N → ℝ} (hxk : 0 ≤ x k) :
    x k * ∏ j : Fin N, expMomentKernel r (deg j) (x j) =
      ∏ j : Fin N, expMomentKernel r (deg j + if j = k then 1 else 0) (x j) := by
  rw [← mul_prod_erase univ (fun j ↦ expMomentKernel r (deg j) (x j)) (mem_univ k),
    ← mul_prod_erase univ
      (fun j ↦ expMomentKernel r (deg j + if j = k then 1 else 0) (x j)) (mem_univ k)]
  have hk_eq : x k * expMomentKernel r (deg k) (x k) =
      expMomentKernel r (deg k + if k = k then 1 else 0) (x k) := by
    simp only [expMomentKernel_apply, hxk, ite_true, pow_add, pow_one]
    ring
  rw [← mul_assoc, hk_eq]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  simp [ne_of_mem_erase hj]

end ExponentialMomentKernels

end Papers.arxiv_2209_13184
