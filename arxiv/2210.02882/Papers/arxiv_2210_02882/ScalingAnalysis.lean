module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02882.ConvergenceRate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Specializations, Delay Bounds, Mini-Batch Variance Scaling, and Intended-Domain Witness

Formalizes Section 3.4 (`DPSGD_main.tex`, lines 363–382), the step-size scaling rule
Eq. `\label{exp1}` (Section 4.1, lines 401–403), and an intended-domain joint non-vacuity witness
instantiating Assumptions 1–6, Theorem 1, repaired Corollary 1, and balanced decoupled learning
rates simultaneously, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_02882.dpsgd_async_distributed_specialization`: $p = B = 1$ asynchronous
  distributed SGD specialization ($O(1/\sqrt{TM})$ rate).
- `Papers.arxiv_2210_02882.dpsgd_lockfree_parallel_specialization`: $M = 1$, $D' = 0$ lock-free
  parallel SGD specialization ($O(1/\sqrt{TpB})$ rate).
- `Papers.arxiv_2210_02882.worker_delay_sqrt_bound`,
  `Papers.arxiv_2210_02882.thread_delay_fourth_root_bound`: $O(T^{1/2})$ worker-delay and
  $O(T^{1/4})$ thread-delay bounds implied by Eq. `\label{proof_188}`.
- `Papers.arxiv_2210_02882.minibatchEquiv`, `Papers.arxiv_2210_02882.minibatchComp`,
  `Papers.arxiv_2210_02882.empiricalObj_minibatchComp`,
  `Papers.arxiv_2210_02882.minibatch_grad_variance_le`,
  `Papers.arxiv_2210_02882.dpsgd_minibatch_scaling_rate`,
  `Papers.arxiv_2210_02882.dpsgd_minibatch_variance_rate`: $O(\sigma^2 / G)$ mini-batch
  variance reduction and $O(1/\sqrt{T M \tilde B G})$ convergence rate.
- `Papers.arxiv_2210_02882.lr_scaling_eq_exp1`: Corollary 1 learning-rate scaling law
  Eq. `\label{exp1}`.
- `Papers.arxiv_2210_02882.exists_dpsgd_intended_domain_witness`: concrete non-degenerate
  $d = 2, n = 2, M = 2, \tilde B = 2, D = 1, D' = 1, \alpha = 1/2, \sigma = 1/2$ stochastic
  witness jointly satisfying Assumptions 1–6, Theorem 1, Corollary 1, and balanced-LR rates.

## Source correspondence & errata

- `DPSGD_main.tex`, Section 3.4 (lines 363–382) and Section 4.1, Eq. `\label{exp1}`
  (lines 401–403).
- Errata (`README.md#formalization-notes`): in Section 3.4 (line 365), setting $T = 1$ literally
  fails at non-zero
  initial gradient (proved in `ErrataWitnesses.lean`), so `dpsgd_lockfree_parallel_specialization`
  tracks the true $O(1/\sqrt{TpB})$ rate for $T \ge 1$ under the stability threshold.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped RealInnerProductSpace ENNReal

section SpecializationsAndDelayBounds

variable {d n M tildeB D D' : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
  {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {idx : ℕ → Fin M → ℕ → Ω → Fin n} {S : Matrix (Fin d) (Fin d) ℝ} {α V σ L μRate : ℝ}

/-- **Asynchronous distributed SGD specialization** ($p = 1$, $B = 1$, $\tilde B = 1$;
`DPSGD_main.tex`, Section 3.4, line 365): `dpsgdEqualLrConst 1` is independent of $\mu$ and
repaired Corollary 1 reduces to the $O(1/\sqrt{TM})$ asynchronous distributed bound. -/
theorem dpsgd_async_distributed_specialization (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (hM : 0 < M) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M 1 idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M 1 writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M 1 D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M 1 idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V) (hμ : 1 < μRate)
    {A₁ η : ℝ} (hA₁ : A₁ = (2 * L / α ^ 2) * (V ^ 2 + σ ^ 2 + (1 - α) * V ^ 2))
    (hη : η = Real.sqrt (Real.sqrt (f v₀ - f vStar) / (A₁ * α * Real.sqrt ((T : ℝ) * M))))
    (hT1 : 16 * (M : ℝ) * L ^ 2 * (f v₀ - f vStar) / (A₁ ^ 2 * α ^ 2) ≤ T)
    (hT2 : 8 * (M : ℝ) * L ^ 2 * (D' : ℝ) ^ 2 * (f v₀ - f vStar) / (A₁ ^ 2 * α ^ 2) ≤ T)
    (hT3 : (f v₀ - f vStar) * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
      ((M : ℝ) * A₁ ^ 2 * α ^ 2 * (μRate - 1) ^ 8) ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
        ‖gradient f
          (dpsgdMasterSeq fComp (fun _ ↦ η) η 1 a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
      (2 * A₁ + 1) * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M)) ∧
    (1 ≤ A₁ →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f
            (dpsgdMasterSeq fComp (fun _ ↦ η) η 1 a τ readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
        3 * A₁ * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M))) := by
  have hA : A₁ = dpsgdEqualLrConst 1 α V σ L μRate := by rw [dpsgdEqualLrConst_one, hA₁]
  have hbound := dpsgd_ergodic_rate_equal_lr v₀ vStar T hM Nat.one_pos hT hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hV hμ hA
    (by simpa only [Nat.cast_one, mul_one] using hη)
    (by simpa only [Nat.cast_one, mul_one] using hT1)
    (by simpa only [Nat.cast_one, mul_one] using hT2)
    (by simpa only [Nat.cast_one, mul_one] using hT3)
  simp only [Nat.cast_one, mul_one] at hbound
  exact ⟨hbound, fun hA1 ↦
    hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

/-- **Lock-free parallel SGD specialization** ($M = 1$, $D' = 0$, $\tilde B = p B$;
`DPSGD_main.tex`, Section 3.4, line 365): the $D'$-threshold holds automatically and repaired
Corollary 1 gives the $O(1/\sqrt{TpB})$ convergence rate for any $T \ge 1$ satisfying `hT1` and
`hT3` (see `errata_sec34_T_eq_one_counterexample` for why $T = 1$ requires small $\Delta$). -/
theorem dpsgd_lockfree_parallel_specialization {τ₁ : ℕ → Fin 1 → ℕ}
    {rM₁ : ℕ → Fin 1 → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {wM₁ : ℕ → Fin 1 → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {idx₁ : ℕ → Fin 1 → ℕ → Ω → Fin n}
    (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (p B T : ℕ) (hp : 0 < p) (hB : 0 < B) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ 1 (p * B) idx₁ wM₁)
    (h3 : Assumption3MaskCondPosDef μ ℱ 1 (p * B) wM₁ S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ 1 (p * B) D 0 a τ₁ rM₁)
    (h6 : Assumption6SamplesIndepUniform μ ℱ 1 (p * B) idx₁)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V) (hμ : 1 < μRate)
    {A η : ℝ} (hA : A = dpsgdEqualLrConst (p * B) α V σ L μRate)
    (hη : η = Real.sqrt (Real.sqrt (f v₀ - f vStar) /
      (A * α * Real.sqrt ((T : ℝ) * ((p * B : ℕ) : ℝ)))))
    (hT1 : 16 * ((p * B : ℕ) : ℝ) * L ^ 2 * (f v₀ - f vStar) / (A ^ 2 * α ^ 2) ≤ T)
    (hT3 : (f v₀ - f vStar) * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
      (((p * B : ℕ) : ℝ) * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
        ‖gradient f
          (dpsgdMasterSeq fComp (fun _ ↦ η) η (p * B) a τ₁ rM₁ wM₁ idx₁ v₀ t ω)‖ ^ 2 ∂μ ≤
      (2 * A + 1) * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * ((p * B : ℕ) : ℝ))) ∧
    (1 ≤ A →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f
            (dpsgdMasterSeq fComp (fun _ ↦ η) η (p * B) a τ₁ rM₁ wM₁ idx₁ v₀ t ω)‖ ^ 2 ∂μ ≤
        3 * A * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * ((p * B : ℕ) : ℝ)))) := by
  have hpB : 0 < p * B := Nat.mul_pos hp hB
  have hbound := dpsgd_ergodic_rate_equal_lr v₀ vStar T Nat.one_pos hpB hT hmin h1 h2 h3 h4 h5 h6
    hSmoothComp hα1 hV hμ hA
    (by simpa only [Nat.cast_one, mul_one] using hη)
    (by simpa only [Nat.cast_one, mul_one] using hT1)
    (by simp)
    (by simpa only [Nat.cast_one, one_mul] using hT3)
  simp only [Nat.cast_one, mul_one] at hbound
  exact ⟨hbound, fun hA1 ↦
    hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

/-- **Worker delay bound $D' = O(T^{1/2})$** (`DPSGD_main.tex`, Section 3.4, lines 369–376):
the repaired Corollary 1 worker-delay threshold implies $D' \le C \sqrt{T}$ with $C$ independent of
$T$ and $D'$. -/
theorem worker_delay_sqrt_bound {M tildeB T D' : ℕ} {Δ A α L : ℝ}
    (hM : 0 < M) (hB : 0 < tildeB) (hΔ : 0 < Δ) (hA : 0 < A) (hα : 0 < α) (hL : 0 < L)
    (hT2 : 8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * Δ / (A ^ 2 * α ^ 2) ≤ T) :
    (D' : ℝ) ≤ (A * α / (Real.sqrt (8 * (M : ℝ) * tildeB * Δ) * L)) * Real.sqrt T := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
  have hden1 : 0 < A ^ 2 * α ^ 2 := by positivity
  have hmul := (div_le_iff₀ hden1).mp hT2
  have hden2 : 0 < 8 * (M : ℝ) * tildeB * Δ * L ^ 2 := by positivity
  have hD_sq : (D' : ℝ) ^ 2 ≤ (A ^ 2 * α ^ 2 / (8 * (M : ℝ) * tildeB * Δ * L ^ 2)) * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden2]
    linarith
  have hC_sq : ((A * α / (Real.sqrt (8 * (M : ℝ) * tildeB * Δ) * L)) * Real.sqrt T) ^ 2 =
      (A ^ 2 * α ^ 2 / (8 * (M : ℝ) * tildeB * Δ * L ^ 2)) * T := by
    rw [mul_pow, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 8 * (M : ℝ) * tildeB * Δ),
      Real.sq_sqrt (Nat.cast_nonneg T)]
  have hsq : (D' : ℝ) ^ 2 ≤
      ((A * α / (Real.sqrt (8 * (M : ℝ) * tildeB * Δ) * L)) * Real.sqrt T) ^ 2 := by
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- **Thread delay bound $D + 1 = O(T^{1/4})$** (`DPSGD_main.tex`, Section 3.4, lines 372–376):
for any $\mu > 1$, using $\mu^{D+1} - 1 \ge \mu - 1$, the repaired Corollary 1 thread-delay
threshold `hT3` implies $D + 1 \le C T^{1/4}$ with $C$ independent of $T$ and $D$. -/
theorem thread_delay_fourth_root_bound {M tildeB D T : ℕ} {Δ A α L μRate : ℝ}
    (hM : 0 < M) (hB : 0 < tildeB) (hΔ : 0 < Δ) (hA : 0 < A) (hα : 0 < α) (hL : 0 < L)
    (hμ : 1 < μRate)
    (hT3 : Δ * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
      ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) ≤ T) :
    ((D + 1 : ℕ) : ℝ) ≤
      (((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 4 /
        (Δ * (9 * L ^ 2 * μRate) ^ 4)) ^ ((1 : ℝ) / 4)) * (T : ℝ) ^ ((1 : ℝ) / 4) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBpos : (0 : ℝ) < tildeB := Nat.cast_pos.mpr hB
  have hμ1 : 0 < μRate - 1 := sub_pos.mpr hμ
  have hpow : μRate ≤ μRate ^ (D + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hμ.le (Nat.succ_pos D)
  have hlin : 9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate - 1) ≤
      μRate * (μRate - 1) + 9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1) := by
    have h1 : 9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate - 1) ≤
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1) (by positivity)
    linarith [mul_pos (by linarith : 0 < μRate) hμ1]
  have hpow4 : (9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate - 1)) ^ 4 ≤
      (μRate * (μRate - 1) + 9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlin 4
  have hden1 : 0 < (M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8 := by positivity
  have hmul_le : Δ * (9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate - 1)) ^ 4 ≤
      (T : ℝ) * ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) :=
    (mul_le_mul_of_nonneg_left hpow4 hΔ.le).trans ((div_le_iff₀ hden1).mp hT3)
  have hden2 : 0 < Δ * (9 * L ^ 2 * μRate) ^ 4 := by positivity
  have hD4_le : ((D + 1 : ℕ) : ℝ) ^ 4 ≤
      ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 4 / (Δ * (9 * L ^ 2 * μRate) ^ 4)) * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden2]
    have hlhs_eq : ((D + 1 : ℕ) : ℝ) ^ 4 * (Δ * (9 * L ^ 2 * μRate) ^ 4) * (μRate - 1) ^ 4 =
        Δ * (9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate - 1)) ^ 4 := by ring
    have hrhs_eq : (T : ℝ) * ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) =
        ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 4 * T) * (μRate - 1) ^ 4 := by ring
    rw [hrhs_eq] at hmul_le
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hμ1 4)
  have hrpow := Real.rpow_le_rpow (by positivity) hD4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (((D + 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ((D + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [hlhs, Real.mul_rpow (by positivity) (Nat.cast_nonneg T)] at hrpow
  exact hrpow

end SpecializationsAndDelayBounds

section MiniBatchAndLrScaling

/-- Canonical enumeration of size-$G$ mini-batches over `Fin n`. -/
noncomputable def minibatchEquiv (n G : ℕ) : Fin (n ^ G) ≃ (Fin G → Fin n) :=
  (Fintype.equivFinOfCardEq (Fintype.card_fun.trans (by simp))).symm

/-- Mini-batch average loss $f_k(x) = \frac{1}{G}\sum_{j=0}^{G-1} f_{i_j}(x)$ indexed by
`Fin (n ^ G)` (`DPSGD_main.tex`, Section 3.4, line 381). -/
noncomputable def minibatchComp {d n G : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin (n ^ G)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (G : ℝ)⁻¹ * ∑ j : Fin G, fComp (minibatchEquiv n G k j) x

theorem minibatchComp_def {d n G : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    minibatchComp (G := G) fComp = fun k x ↦
      (G : ℝ)⁻¹ * ∑ j : Fin G, fComp (minibatchEquiv n G k j) x := by
  rfl

@[simp]
theorem minibatchComp_apply {d n G : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin (n ^ G)) (x : EuclideanSpace ℝ (Fin d)) :
    minibatchComp fComp k x = (G : ℝ)⁻¹ * ∑ j : Fin G, fComp (minibatchEquiv n G k j) x := by
  rfl

private def piSplitAt {n G : ℕ} (hn : 0 < n) (j₀ : Fin G) :
    (Fin G → Fin n) ≃ Fin n × {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩} where
  toFun u := (u j₀, ⟨Function.update u j₀ ⟨0, hn⟩, Function.update_self _ _ _⟩)
  invFun p := Function.update p.2.1 j₀ p.1
  left_inv u := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  right_inv p := by
    refine Prod.ext (by simp) (Subtype.ext (funext fun j ↦ ?_))
    by_cases hj : j = j₀
    · subst hj; simp [p.2.2]
    · simp [hj]

private lemma sum_pi_coord {E : Type*} [AddCommMonoid E] {n G : ℕ} (hn : 0 < n) (j₀ : Fin G)
    (g : Fin n → E) :
    ∑ u : Fin G → Fin n, g (u j₀) =
      Fintype.card {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩} • ∑ i : Fin n, g i := by
  calc
    ∑ u : Fin G → Fin n, g (u j₀)
        = ∑ p : Fin n × {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩}, g p.1 :=
          Fintype.sum_equiv (piSplitAt hn j₀) _ _ fun _ ↦ rfl
    _ = ∑ i : Fin n, ∑ _v : {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩}, g i := by
          rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin n, Fintype.card {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩} • g i := by
          simp [Finset.sum_const]
    _ = Fintype.card {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩} • ∑ i : Fin n, g i := by
          rw [← Finset.smul_sum]

private lemma card_piSplitAt_real {n G : ℕ} (hn : 0 < n) (j₀ : Fin G) :
    ((n ^ G : ℕ) : ℝ) =
      (Fintype.card {u : Fin G → Fin n // u j₀ = ⟨0, hn⟩} : ℝ) * (n : ℝ) := by
  have h1 := sum_pi_coord hn j₀ (fun _ : Fin n ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

private lemma sum_pi_coord_ne {n G : ℕ} (hn : 0 < n) {j₁ j₂ : Fin G} (hne : j₁ ≠ j₂)
    (φ : Fin n → Fin n → ℝ) :
    ∑ u : Fin G → Fin n, φ (u j₁) (u j₂) =
      ∑ v : {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩}, ∑ i : Fin n, φ i (v.1 j₂) := by
  calc
    ∑ u : Fin G → Fin n, φ (u j₁) (u j₂)
        = ∑ p : Fin n × {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩}, φ p.1 (p.2.1 j₂) := by
          refine Fintype.sum_equiv (piSplitAt hn j₁) _ _ fun u ↦ ?_
          simp [piSplitAt, Function.update_of_ne (Ne.symm hne)]
    _ = ∑ i : Fin n, ∑ v : {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩}, φ i (v.1 j₂) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ v : {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩}, ∑ i : Fin n, φ i (v.1 j₂) :=
          Finset.sum_comm

/-- The empirical average over all size-$G$ mini-batches equals the original empirical objective. -/
theorem empiricalObj_minibatchComp {d n G : ℕ} (hn : 0 < n) (hG : 0 < G)
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    empiricalObj (minibatchComp (G := G) fComp) x = empiricalObj fComp x := by
  have hGR : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnGR : ((n ^ G : ℕ) : ℝ) ≠ 0 := by positivity
  rw [empiricalObj_apply, empiricalObj_apply]
  simp_rw [minibatchComp_apply]
  rw [← Finset.mul_sum, Equiv.sum_comp (minibatchEquiv n G)
    (fun u : Fin G → Fin n ↦ ∑ j : Fin G, fComp (u j) x), Finset.sum_comm]
  have hinner : ∀ j : Fin G, ∑ u : Fin G → Fin n, fComp (u j) x =
      (Fintype.card {u : Fin G → Fin n // u j = ⟨0, hn⟩} : ℝ) * ∑ i : Fin n, fComp i x := by
    intro j
    simpa [nsmul_eq_mul] using sum_pi_coord hn j (fun i ↦ fComp i x)
  have hterm : ∀ j : Fin G, ((n ^ G : ℕ) : ℝ)⁻¹ * ∑ u : Fin G → Fin n, fComp (u j) x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, fComp i x := fun j ↦ by
    rw [hinner j, card_piSplitAt_real hn j]
    have hc : (Fintype.card {u : Fin G → Fin n // u j = ⟨0, hn⟩} : ℝ) ≠ 0 := by
      have hpos : 0 < ((n ^ G : ℕ) : ℝ) := by positivity
      rw [card_piSplitAt_real hn j] at hpos
      exact left_ne_zero_of_mul hpos.ne'
    field_simp [hc, hnR]
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hGR]

private lemma hasFDerivAt_finset_sum_batch {d : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, g i y)
      (innerSL ℝ (∑ i ∈ s, gradient (g i) x)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) x
  | @insert a s has ih =>
    have ha := hasGradientAt_iff_hasFDerivAt.mp (hdiff a (Finset.mem_insert_self a s)).hasGradientAt
    have hadd := ha.fun_add (ih fun i hi ↦ hdiff i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert has]; rw [map_add]; exact hadd

/-- Gradient of a mini-batch component loss is the average of its $G$ component gradients. -/
theorem gradient_minibatchComp {d n G : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fComp i) x) (k : Fin (n ^ G)) :
    gradient (minibatchComp fComp k) x =
      (G : ℝ)⁻¹ • ∑ j : Fin G, gradient (fComp (minibatchEquiv n G k j)) x := by
  have hsum := hasFDerivAt_finset_sum_batch Finset.univ (x := x)
    (g := fun j y ↦ fComp (minibatchEquiv n G k j) y) fun j _ ↦ hdiff _
  have hsmul : HasFDerivAt (minibatchComp fComp k)
      (innerSL ℝ ((G : ℝ)⁻¹ • ∑ j : Fin G, gradient (fComp (minibatchEquiv n G k j)) x)) x := by
    rw [show minibatchComp fComp k = fun y ↦ (G : ℝ)⁻¹ * ∑ j : Fin G,
        fComp (minibatchEquiv n G k j) y from rfl, map_smul]
    exact hsum.const_mul (G : ℝ)⁻¹
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsmul).gradient

/-- Componentwise $L$-smoothness transfers without loss to all size-$G$ mini-batches. -/
theorem hasLipschitzGrad_minibatchComp {d n G : ℕ} (hG : 0 < G) {L : ℝ}
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (k : Fin (n ^ G)) :
    TauCeti.HasLipschitzGrad L (minibatchComp fComp k) (gradient (minibatchComp fComp k)) := by
  have hL0 : 0 ≤ L := (hSmooth (minibatchEquiv n G k ⟨0, hG⟩)).1
  have hdiff : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)), DifferentiableAt ℝ (fComp i) x :=
    fun i x ↦ (hSmooth i).2.1 x |>.differentiableAt
  refine ⟨hL0, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := hasFDerivAt_finset_sum_batch Finset.univ (x := x)
      (g := fun j y ↦ fComp (minibatchEquiv n G k j) y) fun j _ ↦ hdiff _ _
    have hsmul : HasFDerivAt (minibatchComp fComp k)
        (innerSL ℝ (gradient (minibatchComp fComp k) x)) x := by
      rw [gradient_minibatchComp fComp (fun i ↦ hdiff i x) k, map_smul]
      exact hsum.const_mul (G : ℝ)⁻¹
    exact hsmul
  · rw [gradient_minibatchComp fComp (fun i ↦ hdiff i x) k,
      gradient_minibatchComp fComp (fun i ↦ hdiff i y) k,
      ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg G))]
    have hsum_le : ‖∑ j : Fin G, (gradient (fComp (minibatchEquiv n G k j)) x -
        gradient (fComp (minibatchEquiv n G k j)) y)‖ ≤ (G : ℝ) * (L * ‖x - y‖) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin G ↦ L * ‖x - y‖) fun j _ ↦
        (hSmooth _).2.2 x y).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hGR : (0 : ℝ) < G := Nat.cast_pos.mpr hG
    calc
      (G : ℝ)⁻¹ * ‖∑ j : Fin G, _‖ ≤ (G : ℝ)⁻¹ * ((G : ℝ) * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hGR.le)
      _ = L * ‖x - y‖ := by field_simp [hGR.ne']

/-- **Mini-batch stochastic gradient variance reduction** (`DPSGD_main.tex`, Section 3.4,
line 381): uniform size-$G$ sampling with replacement shrinks the gradient variance by $1/G$,
$\frac{1}{n^G}\sum_k \|\nabla f_k(x) - \nabla f(x)\|^2 \le \sigma^2 / G$. -/
theorem minibatch_grad_variance_le {d n G : ℕ} (hn : 0 < n) (hG : 0 < G)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {V σ : ℝ} (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((n ^ G : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin (n ^ G), ‖gradient (minibatchComp fComp k) x - gradient f x‖ ^ 2 ≤
      σ ^ 2 / G := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, hunb, _, hvar⟩
  have hGR : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fComp i) x := fun i ↦ (h4c i).1 x
  let Δg : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ gradient (fComp i) x - gradient f x
  have hsum_zero : ∑ i : Fin n, Δg i = 0 := by
    have hgf : ∑ i : Fin n, gradient (fComp i) x = n • gradient f x := by
      rw [hunb x, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul]
    simp only [Δg, Finset.sum_sub_distrib, hgf, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, sub_self]
  have hgrad_sub : ∀ k : Fin (n ^ G),
      gradient (minibatchComp fComp k) x - gradient f x =
        (G : ℝ)⁻¹ • ∑ j : Fin G, Δg (minibatchEquiv n G k j) := fun k ↦ by
    rw [gradient_minibatchComp fComp hdiff k]
    have hconst : (G : ℝ)⁻¹ • ∑ _j : Fin G, gradient f x = gradient f x := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hGR.ne', one_smul]
    conv_lhs => rw [← hconst]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_sq : ∀ k : Fin (n ^ G),
      ‖gradient (minibatchComp fComp k) x - gradient f x‖ ^ 2 =
        (G : ℝ)⁻¹ ^ 2 * ‖∑ j : Fin G, Δg (minibatchEquiv n G k j)‖ ^ 2 := fun k ↦ by
    rw [hgrad_sub k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hGR.le), mul_pow]
  simp_rw [hnorm_sq, ← Finset.mul_sum]
  rw [Equiv.sum_comp (minibatchEquiv n G) (fun u : Fin G → Fin n ↦ ‖∑ j : Fin G, Δg (u j)‖ ^ 2)]
  have hexpand : ∀ u : Fin G → Fin n,
      ‖∑ j : Fin G, Δg (u j)‖ ^ 2 =
        ∑ j₁ : Fin G, ∑ j₂ : Fin G, ⟪Δg (u j₁), Δg (u j₂)⟫ := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ inner_sum _ _ _
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap2 : ∑ j₁ : Fin G, ∑ u : Fin G → Fin n, ∑ j₂ : Fin G, ⟪Δg (u j₁), Δg (u j₂)⟫ =
      ∑ j₁ : Fin G, ∑ j₂ : Fin G, ∑ u : Fin G → Fin n, ⟪Δg (u j₁), Δg (u j₂)⟫ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap2]
  have hdiag : ∀ j₁ j₂ : Fin G,
      ∑ u : Fin G → Fin n, ⟪Δg (u j₁), Δg (u j₂)⟫ =
        if j₁ = j₂ then
          (Fintype.card {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩} : ℝ) * ∑ i : Fin n, ‖Δg i‖ ^ 2
        else 0 := fun j₁ j₂ ↦ by
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      simpa [nsmul_eq_mul] using sum_pi_coord hn j₁ (fun i ↦ ‖Δg i‖ ^ 2)
    · simp only [heq, ↓reduceIte]
      rw [sum_pi_coord_ne hn heq (fun i₁ i₂ ↦ ⟪Δg i₁, Δg i₂⟫)]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [← sum_inner, hsum_zero, inner_zero_left]
  have hsum_orth :
      ∑ j₁ : Fin G, ∑ j₂ : Fin G, ∑ u : Fin G → Fin n, ⟪Δg (u j₁), Δg (u j₂)⟫ =
        ∑ j₁ : Fin G,
          (Fintype.card {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩} : ℝ) *
            ∑ i : Fin n, ‖Δg i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp_rw [hdiag j₁]
    simp
  rw [hsum_orth]
  have hterm_eq : ∀ j₁ : Fin G,
      ((n ^ G : ℕ) : ℝ)⁻¹ *
          ((G : ℝ)⁻¹ ^ 2 *
            ((Fintype.card {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩} : ℝ) *
              ∑ i : Fin n, ‖Δg i‖ ^ 2)) =
        (G : ℝ)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg i‖ ^ 2) := fun j₁ ↦ by
    rw [card_piSplitAt_real hn j₁]
    have hc : (Fintype.card {u : Fin G → Fin n // u j₁ = ⟨0, hn⟩} : ℝ) ≠ 0 := by
      have hpos : 0 < ((n ^ G : ℕ) : ℝ) := by positivity
      rw [card_piSplitAt_real hn j₁] at hpos
      exact left_ne_zero_of_mul hpos.ne'
    field_simp [hc, hnR.ne', hGR.ne']
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_x : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg i‖ ^ 2 ≤ σ ^ 2 := hvar x
  calc
    (G : ℝ) * ((G : ℝ)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg i‖ ^ 2))
        = (G : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Δg i‖ ^ 2) := by
          field_simp [hGR.ne']
    _ ≤ (G : ℝ)⁻¹ * σ ^ 2 := mul_le_mul_of_nonneg_left hvar_x (inv_nonneg.mpr hGR.le)
    _ = σ ^ 2 / G := by rw [div_eq_inv_mul]

/-- Assumption 4 holds for the size-$G$ mini-batch components with variance bound
$\sigma / \sqrt{G}$ and the same norm bound $V$. -/
theorem assumption4_minibatchComp {d n G : ℕ} (hn : 0 < n) (hG : 0 < G)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {V σ : ℝ} (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) :
    Assumption4UnbiasedBoundedGrad f (minibatchComp (G := G) fComp) V (σ / Real.sqrt G) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, hσ0, h4c, hunb, h4V, _⟩
  have hGR : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiff : ∀ i : Fin n, Differentiable ℝ (fComp i) := fun i ↦ (h4c i).1
  have hcont : ∀ i : Fin n, Continuous (gradient (fComp i)) := fun i ↦ (h4c i).2
  rw [assumption4UnbiasedBoundedGrad_iff]
  refine ⟨pow_pos hn G, hV0, div_nonneg hσ0 (Real.sqrt_nonneg G), fun k ↦ ⟨?_, ?_⟩,
    fun x ↦ ?_, fun k x ↦ ?_, fun x ↦ ?_⟩
  · intro x
    have hs := hasFDerivAt_finset_sum_batch Finset.univ (x := x)
      (g := fun j y ↦ fComp (minibatchEquiv n G k j) y) fun j _ ↦ hdiff _ x
    exact (hs.const_mul (G : ℝ)⁻¹).differentiableAt
  · have hfun : gradient (minibatchComp fComp k) =
        fun x ↦ (G : ℝ)⁻¹ • ∑ j : Fin G, gradient (fComp (minibatchEquiv n G k j)) x :=
      funext fun x ↦ gradient_minibatchComp fComp (fun i ↦ hdiff i x) k
    rw [hfun]
    fun_prop
  · have hgrad_k : ∀ k : Fin (n ^ G), gradient (minibatchComp fComp k) x =
        (G : ℝ)⁻¹ • ∑ j : Fin G, gradient (fComp (minibatchEquiv n G k j)) x :=
      fun k ↦ gradient_minibatchComp fComp (fun i ↦ hdiff i x) k
    simp_rw [hgrad_k, ← Finset.smul_sum]
    rw [Equiv.sum_comp (minibatchEquiv n G)
      (fun u : Fin G → Fin n ↦ ∑ j : Fin G, gradient (fComp (u j)) x), Finset.sum_comm]
    have hinner : ∀ j : Fin G, ∑ u : Fin G → Fin n, gradient (fComp (u j)) x =
        (Fintype.card {u : Fin G → Fin n // u j = ⟨0, hn⟩} : ℝ) •
          ∑ i : Fin n, gradient (fComp i) x := by
      intro j
      simpa [Nat.cast_smul_eq_nsmul] using sum_pi_coord hn j (fun i ↦ gradient (fComp i) x)
    have hterm : ∀ j : Fin G,
        ((n ^ G : ℕ) : ℝ)⁻¹ • ∑ u : Fin G → Fin n, gradient (fComp (u j)) x =
          (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fComp i) x := fun j ↦ by
      rw [hinner j, smul_smul, card_piSplitAt_real hn j]
      have hc : (Fintype.card {u : Fin G → Fin n // u j = ⟨0, hn⟩} : ℝ) ≠ 0 := by
        have hpos : 0 < ((n ^ G : ℕ) : ℝ) := by positivity
        rw [card_piSplitAt_real hn j] at hpos
        exact left_ne_zero_of_mul hpos.ne'
      congr 1
      field_simp [hc, hnR]
    rw [smul_comm, Finset.smul_sum]
    simp_rw [hterm, ← hunb x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hGR.ne', one_smul]
  · rw [gradient_minibatchComp fComp (fun i ↦ hdiff i x) k, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hGR.le)]
    have hsum_le : ‖∑ j : Fin G, gradient (fComp (minibatchEquiv n G k j)) x‖ ≤ (G : ℝ) * V :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ V) fun j _ ↦ h4V _ x).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    calc
      (G : ℝ)⁻¹ * ‖∑ j : Fin G, gradient (fComp (minibatchEquiv n G k j)) x‖
          ≤ (G : ℝ)⁻¹ * ((G : ℝ) * V) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hGR.le)
      _ = V := by field_simp [hGR.ne']
  · rw [div_pow, Real.sq_sqrt hGR.le]
    exact minibatch_grad_variance_le hn hG h4 x

/-- **Mini-batch balanced learning-rate convergence**: running DPSGD on size-$G$ mini-batches
reduces the variance constant in `dpsgdBalancedLrConst` from $\sigma^2$ to $\sigma^2 / G$. -/
theorem dpsgd_minibatch_scaling_rate
    {d n M tildeB D D' G T : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
    {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {idx : ℕ → Fin M → ℕ → Ω → Fin (n ^ G)} {S : Matrix (Fin d) (Fin d) ℝ}
    {α V σ L : ℝ} (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (hn : 0 < n) (hG : 0 < G) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hα1 : α ≤ 1) (hV : 0 < V)
    {Abal : ℝ} (hAbal : Abal = dpsgdBalancedLrConst α V (σ / Real.sqrt G) L)
    (hT1 : 16 * (M : ℝ) * tildeB * L ^ 2 * (f v₀ - f vStar) / (Abal ^ 2 * α ^ 2) ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 * (f v₀ - f vStar) /
      (Abal ^ 2 * α ^ 2) ≤ T) :
    ∃ η ρ₀ : ℝ, 0 ≤ η ∧ 0 ≤ ρ₀ ∧
      (0 < f v₀ - f vStar → 0 < η ∧ 0 < ρ₀) ∧
      η * ρ₀ = Real.sqrt (f v₀ - f vStar) / (Abal * α * Real.sqrt ((T : ℝ) * M * tildeB)) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f (dpsgdMasterSeq (minibatchComp (G := G) fComp) (fun _ ↦ ρ₀) η tildeB a τ
            readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
        (2 * Abal + 1) * Real.sqrt ((f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) :=
  dpsgd_ergodic_rate_balanced_lr v₀ vStar T hM hB hT hmin h1 h2 h3
    (assumption4_minibatchComp hn hG h4) h5 h6
    (fun k ↦ hasLipschitzGrad_minibatchComp hG hSmoothComp k) hα1 hV hAbal hT1 hT2

/-- **Mini-batch $O(1/\sqrt{T M \tilde B G})$ variance-dominated rate** (`DPSGD_main.tex`,
Section 3.4, line 381): for $\alpha = 1$ and $\sigma > 0$, combining size-$G$ mini-batches with
`dpsgd_ergodic_rate_balanced_lr_var_add` achieves the exact $O(1/\sqrt{B M G T})$ rate
$7 \sigma \sqrt{L \Delta / (T M \tilde B G)}$ (where $\tilde B = p B$). -/
theorem dpsgd_minibatch_variance_rate
    {d n M tildeB D D' G T : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
    {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {idx : ℕ → Fin M → ℕ → Ω → Fin (n ^ G)} {S : Matrix (Fin d) (Fin d) ℝ}
    {V σ L : ℝ} (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (hn : 0 < n) (hG : 0 < G) (hM : 0 < M) (hB : 0 < tildeB) (hT : 0 < T)
    (hmin : IsMinOn f Set.univ vStar)
    (h1 : Assumption1Smooth L f)
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S 1)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
    (hV : 0 < V) (hσ : 0 < σ)
    (hT1 : 16 * (M : ℝ) * tildeB * G * L * (f v₀ - f vStar) / σ ^ 2 ≤ T)
    (hT2 : 8 * (M : ℝ) * tildeB * G * L * (D' : ℝ) ^ 2 * (f v₀ - f vStar) / σ ^ 2 ≤ T) :
    ∃ η ρ₀ : ℝ, 0 ≤ η ∧ 0 ≤ ρ₀ ∧
      (0 < f v₀ - f vStar → 0 < η ∧ 0 < ρ₀) ∧
      η * ρ₀ = Real.sqrt (f v₀ - f vStar) /
        (σ * Real.sqrt (L * (T : ℝ) * M * tildeB / G)) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient f (dpsgdMasterSeq (minibatchComp (G := G) fComp) (fun _ ↦ ρ₀) η tildeB a τ
            readMask writeMask idx v₀ t ω)‖ ^ 2 ∂μ ≤
        7 * σ * Real.sqrt (L * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB * G)) := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hsG_pos : 0 < Real.sqrt G := Real.sqrt_pos.mpr hGpos
  have hσG_pos : 0 < σ / Real.sqrt G := div_pos hσ hsG_pos
  have hT1' : 16 * (M : ℝ) * tildeB * L * (f v₀ - f vStar) / (σ / Real.sqrt G) ^ 2 ≤ T := by
    rwa [div_pow, Real.sq_sqrt hGpos.le, div_div_eq_mul_div,
      show 16 * (M : ℝ) * tildeB * L * (f v₀ - f vStar) * G =
        16 * (M : ℝ) * tildeB * G * L * (f v₀ - f vStar) by ring]
  have hT2' : 8 * (M : ℝ) * tildeB * L * (D' : ℝ) ^ 2 * (f v₀ - f vStar) /
      (σ / Real.sqrt G) ^ 2 ≤ T := by
    rwa [div_pow, Real.sq_sqrt hGpos.le, div_div_eq_mul_div,
      show 8 * (M : ℝ) * tildeB * L * (D' : ℝ) ^ 2 * (f v₀ - f vStar) * G =
        8 * (M : ℝ) * tildeB * G * L * (D' : ℝ) ^ 2 * (f v₀ - f vStar) by ring]
  obtain ⟨η, ρ₀, hη0, hρ0, hpos, hprod, hbound⟩ :=
    dpsgd_ergodic_rate_balanced_lr_var_add v₀ vStar T hM hB hT hmin h1 h2 h3
      (assumption4_minibatchComp hn hG h4) h5 h6
      (fun k ↦ hasLipschitzGrad_minibatchComp hG hSmoothComp k) hV hσG_pos hT1' hT2'
  have hL0 : 0 ≤ L := (assumption1Smooth_iff.mp h1).1.le
  have hΔ0 : 0 ≤ f v₀ - f vStar := sub_nonneg.mpr (hmin (Set.mem_univ v₀))
  have hprod' : η * ρ₀ = Real.sqrt (f v₀ - f vStar) /
      (σ * Real.sqrt (L * (T : ℝ) * M * tildeB / G)) := by
    refine hprod.trans ?_
    have heq : Real.sqrt (L * (T : ℝ) * M * tildeB / G) =
        Real.sqrt (L * (T : ℝ) * M * tildeB) / Real.sqrt G :=
      Real.sqrt_div (by positivity) G
    rw [heq]
    field_simp [hsG_pos.ne']
  have hrhs' : 7 * (σ / Real.sqrt G) * Real.sqrt (L * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) =
      7 * σ * Real.sqrt (L * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB * G)) := by
    have heq : Real.sqrt (L * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB * G)) =
        Real.sqrt (L * (f v₀ - f vStar) / ((T : ℝ) * M * tildeB)) / Real.sqrt G := by
      rw [← div_div, Real.sqrt_div (by positivity)]
    rw [heq]
    ring
  exact ⟨η, ρ₀, hη0, hρ0, hpos, hprod', hbound.trans_eq hrhs'⟩

private lemma sqrt_sqrt_eq_rpow_quarter {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- **Corollary 1 step-size scaling law** (`DPSGD_main.tex`, Section 4.1, Eq. `\label{exp1}`,
lines 401–403): changing $(p, B, M)$ to $(p', B', M')$ at fixed $(\Delta, T, A, \alpha)$ scales
the equal step size by $(p B M / (p' B' M'))^{1/4}$, specializing to $0.1 / (p' B' M')^{1/4}$
when $p = B = M = 1$ and $\rho = 0.1$. -/
theorem lr_scaling_eq_exp1 {p B M p' B' M' T : ℕ} {Δ A α ρ ρ' : ℝ}
    (hp : 0 < p) (hB : 0 < B) (hM : 0 < M)
    (hp' : 0 < p') (hB' : 0 < B') (hM' : 0 < M') (hT : 0 < T)
    (hΔ : 0 < Δ) (hA : 0 < A) (hα : 0 < α)
    (hρ : ρ = Real.sqrt (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M * ((p * B : ℕ) : ℝ)))))
    (hρ' : ρ' =
      Real.sqrt (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * M' * ((p' * B' : ℕ) : ℝ))))) :
    ρ' = ρ * (((p : ℝ) * B * M / ((p' : ℝ) * B' * M')) ^ ((1 : ℝ) / 4)) ∧
      ρ' / ρ = ((p : ℝ) * B * M / ((p' : ℝ) * B' * M')) ^ ((1 : ℝ) / 4) ∧
      (p = 1 → B = 1 → M = 1 → ρ = 1 / 10 →
        ρ' = (1 / 10 : ℝ) / (((p' : ℝ) * B' * M') ^ ((1 : ℝ) / 4))) := by
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp'pos : (0 : ℝ) < p' := Nat.cast_pos.mpr hp'
  have hB'pos : (0 : ℝ) < B' := Nat.cast_pos.mpr hB'
  have hM'pos : (0 : ℝ) < M' := Nat.cast_pos.mpr hM'
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let K : ℝ := Real.sqrt Δ / (A * α * Real.sqrt T)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hrew : ∀ (q₁ q₂ q₃ : ℕ), 0 < q₁ → 0 < q₂ → 0 < q₃ →
      Real.sqrt (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * q₃ * ((q₁ * q₂ : ℕ) : ℝ)))) =
        Real.sqrt K / (((q₁ : ℝ) * q₂ * q₃) ^ ((1 : ℝ) / 4)) := fun q₁ q₂ q₃ h₁ h₂ h₃ ↦ by
    have hq1 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr h₁
    have hq2 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr h₂
    have hq3 : (0 : ℝ) < q₃ := Nat.cast_pos.mpr h₃
    have hprod : (T : ℝ) * q₃ * ((q₁ * q₂ : ℕ) : ℝ) = (T : ℝ) * ((q₁ : ℝ) * q₂ * q₃) := by
      push_cast; ring
    have hqprod : 0 < (q₁ : ℝ) * q₂ * q₃ := by positivity
    calc Real.sqrt (Real.sqrt Δ / (A * α * Real.sqrt ((T : ℝ) * q₃ * ((q₁ * q₂ : ℕ) : ℝ))))
        = Real.sqrt (Real.sqrt Δ / (A * α * Real.sqrt T * Real.sqrt ((q₁ : ℝ) * q₂ * q₃))) := by
          rw [hprod, Real.sqrt_mul hTpos.le]; ring_nf
      _ = Real.sqrt (K / Real.sqrt ((q₁ : ℝ) * q₂ * q₃)) := by
          rw [show Real.sqrt Δ / (A * α * Real.sqrt T * Real.sqrt ((q₁ : ℝ) * q₂ * q₃)) =
            K / Real.sqrt ((q₁ : ℝ) * q₂ * q₃) by dsimp only [K]; rw [div_div]]
      _ = Real.sqrt K / Real.sqrt (Real.sqrt ((q₁ : ℝ) * q₂ * q₃)) :=
          Real.sqrt_div hKpos.le _
      _ = Real.sqrt K / (((q₁ : ℝ) * q₂ * q₃) ^ ((1 : ℝ) / 4)) := by
          rw [sqrt_sqrt_eq_rpow_quarter hqprod.le]
  have hρ_eq : ρ = Real.sqrt K / (((p : ℝ) * B * M) ^ ((1 : ℝ) / 4)) :=
    hρ.trans (hrew p B M hp hB hM)
  have hρ'_eq : ρ' = Real.sqrt K / (((p' : ℝ) * B' * M') ^ ((1 : ℝ) / 4)) :=
    hρ'.trans (hrew p' B' M' hp' hB' hM')
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hratio : ρ' / ρ = ((p : ℝ) * B * M / ((p' : ℝ) * B' * M')) ^ ((1 : ℝ) / 4) := by
    rw [hρ_eq, hρ'_eq, Real.div_rpow (by positivity) (by positivity)]
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
    have h1 : (((p : ℝ) * B * M) ^ ((1 : ℝ) / 4)) ≠ 0 := by positivity
    have h2 : (((p' : ℝ) * B' * M') ^ ((1 : ℝ) / 4)) ≠ 0 := by positivity
    field_simp [hsK, h1, h2]
  have hmain : ρ' = ρ * (((p : ℝ) * B * M / ((p' : ℝ) * B' * M')) ^ ((1 : ℝ) / 4)) := by
    rw [← hratio, mul_div_cancel₀ _ hρ_pos.ne']
  refine ⟨hmain, hratio, fun hp1 hB1 hM1 hρ10 ↦ ?_⟩
  rw [hmain, hp1, hB1, hM1, hρ10]
  simp only [Nat.cast_one, mul_one]
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, mul_one_div]

end MiniBatchAndLrScaling

section IntendedDomainWitness

private lemma fin2_eq_zero_or_one_w : ∀ i : Fin 2, i = 0 ∨ i = 1 :=
  Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩

private noncomputable def e2 (k : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k 1
private lemma norm_e2 (k : Fin 2) : ‖e2 k‖ = 1 := by simp [e2]

private lemma inner_e2_eq (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪e2 k, x⟫ = x.ofLp k := by
  rw [PiLp.inner_apply]
  fin_cases k <;> simp [e2]

private lemma e2_00 : (e2 0).ofLp 0 = 1 := by simp [e2]
private lemma e2_01 : (e2 0).ofLp 1 = 0 := by simp [e2]
private lemma e2_10 : (e2 1).ofLp 0 = 0 := by simp [e2]
private lemma e2_11 : (e2 1).ofLp 1 = 1 := by simp [e2]

private lemma hasFDerivAt_ofLp2 (k : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp k) (innerSL ℝ (e2 k)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp k) = fun y ↦ innerSL ℝ (e2 k) y :=
    funext fun y ↦ (inner_e2_eq k y).symm
  rw [heq]; exact (innerSL ℝ (e2 k)).hasFDerivAt

private noncomputable def obj2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - Real.cos (x.ofLp 0)) + (1 / 2 : ℝ) * (1 - Real.cos (x.ofLp 1))

private noncomputable def comp2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then obj2 x + (1 / 2 : ℝ) * Real.sin (x.ofLp 0)
  else obj2 x - (1 / 2 : ℝ) * Real.sin (x.ofLp 0)

private lemma hasFDerivAt_obj2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt obj2
      (innerSL ℝ (Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1)) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (0 - -Real.sin (x.ofLp 0)) (x.ofLp 0) :=
    (hasDerivAt_const (x.ofLp 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x.ofLp 0))
  rw [sub_neg_eq_add, zero_add] at h0
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.cos t))
      ((1 / 2 : ℝ) * (0 - -Real.sin (x.ofLp 1))) (x.ofLp 1) :=
    ((hasDerivAt_const (x.ofLp 1) (1 : ℝ)).sub
      (Real.hasDerivAt_cos (x.ofLp 1))).const_mul (1 / 2 : ℝ)
  rw [sub_neg_eq_add, zero_add] at h1
  have hd0 := h0.comp_hasFDerivAt x (hasFDerivAt_ofLp2 0 x)
  have hd1 := h1.comp_hasFDerivAt x (hasFDerivAt_ofLp2 1 x)
  have hadd := hd0.fun_add hd1
  change HasFDerivAt obj2 _ x at hadd
  rwa [← map_smul, ← map_smul, ← map_add] at hadd

private lemma gradient_obj2 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient obj2 x = Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_obj2 x)).gradient

private lemma hasFDerivAt_comp2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (comp2 i)
      (innerSL ℝ ((Real.sin (x.ofLp 0) + (if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
        Real.cos (x.ofLp 0)) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1)) x := by
  have hs : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t)
      ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) (x.ofLp 0) :=
    (Real.hasDerivAt_sin (x.ofLp 0)).const_mul (1 / 2 : ℝ)
  have hds := hs.comp_hasFDerivAt x (hasFDerivAt_ofLp2 0 x)
  rcases fin2_eq_zero_or_one_w i with rfl | rfl
  · have hcomp : comp2 0 =
        fun y ↦ obj2 y + ((fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t) ∘ fun y ↦ y.ofLp 0) y :=
      funext fun y ↦ by simp [comp2]
    have hadd := (hasFDerivAt_obj2 x).fun_add hds
    rw [← hcomp, ← map_smul, ← map_add] at hadd
    have heq :
        (Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1) +
          ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) • e2 0 =
        (Real.sin (x.ofLp 0) + (if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else -(1 / 2)) *
          Real.cos (x.ofLp 0)) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 := by
      simp only [↓reduceIte, add_smul]; abel
    rwa [heq] at hadd
  · have hcomp : comp2 1 =
        fun y ↦ obj2 y - ((fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t) ∘ fun y ↦ y.ofLp 0) y :=
      funext fun y ↦ by simp [comp2]
    have hsub := (hasFDerivAt_obj2 x).fun_sub hds
    rw [← hcomp, ← map_smul, ← map_sub] at hsub
    have heq :
        (Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1) -
          ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) • e2 0 =
        (Real.sin (x.ofLp 0) + (if (1 : Fin 2) = 0 then (1 / 2 : ℝ) else -(1 / 2)) *
          Real.cos (x.ofLp 0)) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 := by
      simp only [Fin.reduceEq, ↓reduceIte, neg_mul, add_smul, neg_smul]; abel
    rwa [heq] at hsub

private lemma gradient_comp2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (comp2 i) x =
      (Real.sin (x.ofLp 0) +
        (if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * Real.cos (x.ofLp 0)) • e2 0 +
      ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_comp2 i x)).gradient

private lemma empiricalObj_comp2 : empiricalObj comp2 = obj2 := by
  ext x; rw [empiricalObj_apply, Fin.sum_univ_two]; simp [comp2]; ring

private lemma hasLipschitzGrad_obj2 : TauCeti.HasLipschitzGrad 2 obj2 (gradient obj2) := by
  refine ⟨by norm_num, fun x ↦ gradient_obj2 x ▸ hasFDerivAt_obj2 x, fun x y ↦ ?_⟩
  have hsq : ‖gradient obj2 x - gradient obj2 y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, gradient_obj2, gradient_obj2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : ‖(Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 -
        (Real.sin (y.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (y.ofLp 1)) • e2 1)).ofLp 0‖ ^ 2 ≤
        (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_00, e2_10,
        mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
      simpa only [sq_abs] using sq_le_sq' (abs_le.mp (Real.abs_sin_sub_sin_le (x.ofLp 0)
        (y.ofLp 0))).1 (abs_le.mp (Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0))).2
    have h1 : ‖(Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 -
        (Real.sin (y.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (y.ofLp 1)) • e2 1)).ofLp 1‖ ^ 2 ≤
        (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_01, e2_11,
        mul_one, mul_zero, zero_add, Real.norm_eq_abs, sq_abs]
      have hsin : |(1 / 2 : ℝ) * Real.sin (x.ofLp 1) - (1 / 2 : ℝ) * Real.sin (y.ofLp 1)| ≤
          |x.ofLp 1 - y.ofLp 1| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
          (Real.abs_sin_sub_sin_le _ _)
      simpa only [sq_abs] using sq_le_sq' (abs_le.mp hsin).1 (abs_le.mp hsin).2
    have hn0 : ‖(x - y).ofLp 0‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by simp [Real.norm_eq_abs]
    have hn1 : ‖(x - y).ofLp 1‖ ^ 2 = (x.ofLp 1 - y.ofLp 1) ^ 2 := by simp [Real.norm_eq_abs]
    rw [hn0, hn1]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma hasLipschitzGrad_comp2 (i : Fin 2) :
    TauCeti.HasLipschitzGrad 2 (comp2 i) (gradient (comp2 i)) := by
  refine ⟨by norm_num, fun x ↦ gradient_comp2 i x ▸ hasFDerivAt_comp2 i x, fun x y ↦ ?_⟩
  have hsq : ‖gradient (comp2 i) x - gradient (comp2 i) y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    let sgn : ℝ := if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    have hsgn : |sgn| = 1 / 2 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hdiff0 : |(Real.sin (x.ofLp 0) + sgn * Real.cos (x.ofLp 0)) -
        (Real.sin (y.ofLp 0) + sgn * Real.cos (y.ofLp 0))| ≤ 2 * |x.ofLp 0 - y.ofLp 0| := by
      have heq : (Real.sin (x.ofLp 0) + sgn * Real.cos (x.ofLp 0)) -
          (Real.sin (y.ofLp 0) + sgn * Real.cos (y.ofLp 0)) =
          (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) +
            sgn * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hsgn]
      linarith [Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0),
        Real.abs_cos_sub_cos_le (x.ofLp 0) (y.ofLp 0), abs_nonneg (x.ofLp 0 - y.ofLp 0)]
    have h0 : ‖(gradient (comp2 i) x - gradient (comp2 i) y).ofLp 0‖ ^ 2 ≤
        4 * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [gradient_comp2, gradient_comp2]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_00, e2_10,
        mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_le_sq' (abs_le.mp hdiff0).1 (abs_le.mp hdiff0).2, sq_abs (x.ofLp 0 - y.ofLp 0)]
    have h1 : ‖(gradient (comp2 i) x - gradient (comp2 i) y).ofLp 1‖ ^ 2 ≤
        4 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
      rw [gradient_comp2, gradient_comp2]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_01, e2_11,
        mul_one, mul_zero, zero_add, Real.norm_eq_abs, sq_abs]
      have hsin : |(1 / 2 : ℝ) * Real.sin (x.ofLp 1) - (1 / 2 : ℝ) * Real.sin (y.ofLp 1)| ≤
          2 * |x.ofLp 1 - y.ofLp 1| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [Real.abs_sin_sub_sin_le (x.ofLp 1) (y.ofLp 1), abs_nonneg (x.ofLp 1 - y.ofLp 1)]
      nlinarith [sq_le_sq' (abs_le.mp hsin).1 (abs_le.mp hsin).2, sq_abs (x.ofLp 1 - y.ofLp 1)]
    have hn0 : ‖(x - y).ofLp 0‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by simp [Real.norm_eq_abs]
    have hn1 : ‖(x - y).ofLp 1‖ ^ 2 = (x.ofLp 1 - y.ofLp 1) ^ 2 := by simp [Real.norm_eq_abs]
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, hn0, hn1]
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private noncomputable def unif2W : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance instIsProbabilityMeasureUnif2W : IsProbabilityMeasure unif2W :=
  ⟨by simp [unif2W, ENNReal.inv_two_add_inv_two]⟩

private abbrev Omega2 := (ℕ × Fin 2 × ℕ × Bool) → Fin 2

private noncomputable def prodMeas2 : Measure Omega2 :=
  Measure.infinitePi fun _ : ℕ × Fin 2 × ℕ × Bool ↦ unif2W

private instance instIsProbabilityMeasureProdMeas2 : IsProbabilityMeasure prodMeas2 := by
  dsimp only [prodMeas2]; infer_instance

@[instance_reducible]
private def coordMeas2 (p : ℕ × Fin 2 × ℕ × Bool) : MeasurableSpace Omega2 :=
  MeasurableSpace.comap (fun ω : Omega2 ↦ ω p) ⊤

private lemma coordMeas2_le (p : ℕ × Fin 2 × ℕ × Bool) :
    coordMeas2 p ≤ (inferInstance : MeasurableSpace Omega2) :=
  (measurable_pi_apply p).comap_le

private def stepFiltration2 : Filtration ℕ (inferInstance : MeasurableSpace Omega2) :=
  ⟨fun k ↦ ⨆ p ∈ {p : ℕ × Fin 2 × ℕ × Bool | p.2.2.1 < 2 ∧
      dpsgdStepIdx 2 2 p.1 p.2.1 p.2.2.1 < k}, coordMeas2 p,
    fun _ _ hij ↦ iSup₂_mono' fun p hp ↦ ⟨p, ⟨hp.1, lt_of_lt_of_le hp.2 hij⟩, le_rfl⟩,
    fun _ ↦ iSup₂_le fun p _ ↦ coordMeas2_le p⟩

private lemma iIndepFun_prodMeas2 :
    ProbabilityTheory.iIndepFun (fun (p : ℕ × Fin 2 × ℕ × Bool) (ω : Omega2) ↦ ω p) prodMeas2 :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × Fin 2 × ℕ × Bool ↦ unif2W)
    (X := fun _ (x : Fin 2) ↦ x) fun _ ↦ measurable_id

private lemma prodMeas2_real_eq_half (p : ℕ × Fin 2 × ℕ × Bool) (i₀ : Fin 2) :
    prodMeas2.real {ω : Omega2 | ω p = i₀} = (2 : ℝ)⁻¹ := by
  have heval : prodMeas2.map (fun ω : Omega2 ↦ ω p) = unif2W :=
    Measure.infinitePi_map_eval (fun _ : ℕ × Fin 2 × ℕ × Bool ↦ unif2W) p
  have hmeas : prodMeas2 {ω : Omega2 | ω p = i₀} = unif2W {i₀} := by
    change prodMeas2 ((fun ω ↦ ω p) ⁻¹' {i₀}) = unif2W {i₀}
    rw [← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton i₀), heval]
  rw [Measure.real, hmeas]; rcases fin2_eq_zero_or_one_w i₀ with rfl | rfl <;> simp [unif2W]

/-- **Joint intended-domain non-vacuity witness** (`DPSGD_main.tex`, Sections 3.3–3.4):
on $d = 2, n = 2, M = 2, \tilde B = 2, D = 1, D' = 1$, non-constant smooth non-convex objective
$f(x) = (1 - \cos x_0) + \frac{1}{2}(1 - \cos x_1)$ with heterogeneous component gradients
($\sigma = 1/2 > 0$, $V = 2$, $L = 2$), genuine local and worker delays ($D = D' = 1$), and
anisotropic random Bernoulli binary diagonal write masks ($S = \mathrm{diag}(1, 1/2)$,
$\alpha = 1/2 < 1$), Assumptions 1–6, Theorem 1, repaired Corollary 1 ($T = 682479$, $\mu = 2$,
$A = 228 \ge 1$), and the balanced decoupled learning-rate theorem ($T = 1$, $A_{\mathrm{bal}} = 132
\ge 1$) are all simultaneously satisfied. -/
theorem exists_dpsgd_intended_domain_witness :
    ∃ (fComp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (μ : Measure ((ℕ × Fin 2 × ℕ × Bool) → Fin 2)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (a : ℕ → ℕ) (τ : ℕ → Fin 2 → ℕ)
      (rM : ℕ → Fin 2 → ℕ → ℕ → ((ℕ × Fin 2 × ℕ × Bool) → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (wM : ℕ → Fin 2 → ℕ → ((ℕ × Fin 2 × ℕ × Bool) → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (idx : ℕ → Fin 2 → ℕ → ((ℕ × Fin 2 × ℕ × Bool) → Fin 2) → Fin 2)
      (S : Matrix (Fin 2) (Fin 2) ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin 2)),
      S 0 0 ≠ S 1 1 ∧
      IsMinOn (empiricalObj fComp) Set.univ vStar ∧
      empiricalObj fComp v₀ - empiricalObj fComp vStar = 1 ∧
      0 < ‖gradient (empiricalObj fComp) v₀‖ ^ 2 ∧
      Assumption1Smooth 2 (empiricalObj fComp) ∧
      Assumption2MaskSampleIndep μ ℱ 2 2 idx wM ∧
      Assumption3MaskCondPosDef μ ℱ 2 2 wM S (1 / 2) ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp 2 (1 / 2) ∧
      Assumption5BoundedDelays ℱ 2 2 1 1 a τ rM ∧
      Assumption6SamplesIndepUniform μ ℱ 2 2 idx ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (fComp i) (gradient (fComp i))) ∧
      (10 : ℝ)⁻¹ * ∑ t ∈ Finset.range 10, ∫ ω, ‖gradient (empiricalObj fComp)
          (dpsgdMasterSeq fComp (fun _ ↦ 1 / 2000) (1 / 2000) 2 a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ ≤
        2 * 1 / (2 * 2 * (1 / 2000 : ℝ) * (1 / 2) * ∑ _t ∈ Finset.range 10, (1 / 2000 : ℝ)) +
          (2 * (1 / 2000 : ℝ) ^ 2 * 2 ^ 2 /
              (2 * (1 / 2) * ∑ _t ∈ Finset.range 10, (1 / 2000 : ℝ))) *
            ∑ t ∈ Finset.range 10, (1 / 2000 : ℝ) *
              (2 ^ 2 * ∑ b ∈ Finset.range 2, (b : ℝ) * (2 * ((2 : ℝ) ^ b - 1) / (2 - 1)) +
                2 * 2 * (2 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) * 2 ^ 2) *
                  ∑ _j ∈ Finset.Ico (t - 1) t, (1 / 2000 : ℝ) ^ 2) +
          (2 * 2 * (1 / 2000 : ℝ) * 2 ^ 2 / ((1 / 2) * ∑ _t ∈ Finset.range 10, (1 / 2000 : ℝ))) *
            ∑ _t ∈ Finset.range 10, (1 / 2000 : ℝ) ^ 2 ∧
      (let A := dpsgdEqualLrConst 2 (1 / 2) 2 (1 / 2) 2 2
       let η := Real.sqrt (Real.sqrt 1 / (A * (1 / 2) * Real.sqrt ((682479 : ℝ) * 2 * 2)))
       1 ≤ A ∧
       (682479 : ℝ)⁻¹ * ∑ t ∈ Finset.range 682479, ∫ ω, ‖gradient (empiricalObj fComp)
           (dpsgdMasterSeq fComp (fun _ ↦ η) η 2 a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ ≤
         3 * A * Real.sqrt (1 / ((682479 : ℝ) * 2 * 2))) ∧
      (∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧
        η * ρ₀ = Real.sqrt 1 / (dpsgdBalancedLrConst (1 / 2) 2 (1 / 2) 2 * (1 / 2) *
          Real.sqrt ((1 : ℝ) * 2 * 2)) ∧
        (1 : ℝ)⁻¹ * ∑ t ∈ Finset.range 1, ∫ ω, ‖gradient (empiricalObj fComp)
            (dpsgdMasterSeq fComp (fun _ ↦ ρ₀) η 2 a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ ≤
          3 * dpsgdBalancedLrConst (1 / 2) 2 (1 / 2) 2 * Real.sqrt (1 / ((1 : ℝ) * 2 * 2))) := by
  let a2 : ℕ → ℕ := fun b ↦ if b = 0 then 0 else b - 1
  let τ2 : ℕ → Fin 2 → ℕ := fun t _ ↦ if t = 0 then 0 else 1
  let rM2 : ℕ → Fin 2 → ℕ → ℕ → Omega2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ _ _ ↦ Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 0
  let wM2 : ℕ → Fin 2 → ℕ → Omega2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t m b ω ↦ Matrix.diagonal fun k : Fin 2 ↦
      if k = 0 then (1 : ℝ) else if ω (t, m, b, false) = 0 then 0 else 1
  let idx2 : ℕ → Fin 2 → ℕ → Omega2 → Fin 2 := fun t m b ω ↦ ω (t, m, b, true)
  let S2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 1 / 2
  let v₀2 : EuclideanSpace ℝ (Fin 2) := (Real.pi / 2) • e2 0
  have hv0_0 : v₀2.ofLp 0 = Real.pi / 2 := by simp [v₀2, e2]
  have hv0_1 : v₀2.ofLp 1 = 0 := by simp [v₀2, e2]
  have hmin2 : IsMinOn (empiricalObj comp2) Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro x _; change empiricalObj comp2 0 ≤ empiricalObj comp2 x
    rw [empiricalObj_comp2, obj2, obj2]
    simp only [PiLp.zero_apply, Real.cos_zero, sub_self, mul_zero, add_zero]
    exact add_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
  have hgap2 : empiricalObj comp2 v₀2 - empiricalObj comp2 0 = 1 := by
    rw [empiricalObj_comp2]; simp [obj2, hv0_0, hv0_1]
  have hgrad0_pos : 0 < ‖gradient (empiricalObj comp2) v₀2‖ ^ 2 := by
    rw [empiricalObj_comp2, gradient_obj2, hv0_0, hv0_1, Real.sin_pi_div_two, Real.sin_zero,
      one_smul, mul_zero, zero_smul, add_zero, norm_e2]; norm_num
  have h1 : Assumption1Smooth 2 (empiricalObj comp2) := by
    rw [assumption1Smooth_iff, empiricalObj_comp2]
    exact ⟨by norm_num, hasLipschitzGrad_obj2⟩
  have h2 : Assumption2MaskSampleIndep prodMeas2 stepFiltration2 2 2 idx2 wM2 := by
    rw [assumption2MaskSampleIndep_iff]
    refine ⟨fun t m b t' m' j ↦ ?_, fun t m b _ ↦ ?_⟩
    · have hne : (t, m, b, false) ≠ (t', m', j, true) := by simp
      have hind := iIndepFun_prodMeas2.indepFun hne
      let φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun c ↦
        Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else if c = 0 then 0 else 1
      exact hind.comp (measurable_of_finite φ) measurable_id
    · have hwle : MeasurableSpace.comap (wM2 t m b) inferInstance ≤
          coordMeas2 (t, m, b, false) := by
        let φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun c ↦
          Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else if c = 0 then 0 else 1
        exact ((measurable_of_finite φ).comp (Measurable.of_comap_le le_rfl)).comap_le
      let Sset : Set (ℕ × Fin 2 × ℕ × Bool) := {(t, m, b, true)}
      let Tset : Set (ℕ × Fin 2 × ℕ × Bool) :=
        insert (t, m, b, false)
          {p | p.2.2.1 < 2 ∧ dpsgdStepIdx 2 2 p.1 p.2.1 p.2.2.1 < dpsgdStepIdx 2 2 t m b}
      have hdisj : Disjoint Sset Tset := by
        rw [Set.disjoint_singleton_left]
        rintro (hfalse | hm)
        · simp at hfalse
        · exact lt_irrefl _ hm.2
      have hind := ProbabilityTheory.indep_iSup_of_disjoint coordMeas2_le iIndepFun_prodMeas2 hdisj
      have hle_right : stepFiltration2 (dpsgdStepIdx 2 2 t m b) ⊔
            MeasurableSpace.comap (wM2 t m b) inferInstance ≤
          ⨆ p ∈ Tset, coordMeas2 p := by
        refine sup_le ?_ (hwle.trans (le_iSup₂_of_le (t, m, b, false) (Or.inl rfl) le_rfl))
        exact iSup₂_le fun p hp ↦ le_iSup₂_of_le p (Or.inr hp) le_rfl
      have hle_left : MeasurableSpace.comap (idx2 t m b) ⊤ ≤ ⨆ p ∈ Sset, coordMeas2 p :=
        le_iSup₂_of_le (t, m, b, true) rfl le_rfl
      exact ProbabilityTheory.indep_of_indep_of_le hind hle_left hle_right
  have h3 : Assumption3MaskCondPosDef prodMeas2 stepFiltration2 2 2 wM2 S2 (1 / 2) := by
    rw [assumption3MaskCondPosDef_iff]
    refine ⟨fun t m b ω ↦ isBinaryDiag_iff.mpr ⟨Matrix.isDiag_diagonal _, fun k ↦ ?_⟩,
      fun t m b hb ↦ ?_, Matrix.isDiag_diagonal _,
      Matrix.PosDef.diagonal fun k ↦ by fin_cases k <;> norm_num,
      by norm_num, fun k ↦ by fin_cases k <;> simp [S2] <;> norm_num, fun t m b hb k l ↦ ?_⟩
    · fin_cases k
      · simp [wM2]
      · rcases fin2_eq_zero_or_one_w (ω (t, m, b, false)) with h | h <;> simp [wM2, h]
    · have hcle : coordMeas2 (t, m, b, false) ≤
          stepFiltration2 (dpsgdStepIdx 2 2 t m b + 1) :=
        le_iSup₂_of_le (t, m, b, false) ⟨hb, Nat.lt_succ_self _⟩ le_rfl
      let φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun c ↦
        Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then (1 : ℝ) else if c = 0 then 0 else 1
      exact ((measurable_of_finite φ).comp (Measurable.of_comap_le le_rfl)).mono hcle le_rfl
    · by_cases hkl : k = l
      · subst hkl
        rcases fin2_eq_zero_or_one_w k with rfl | rfl
        · have heq : (fun ω : Omega2 ↦ wM2 t m b ω 0 0) = fun _ ↦ (1 : ℝ) := by
            ext ω; simp [wM2]
          have hs0 : S2 0 0 = 1 := by simp [S2]
          rw [heq, hs0]
          exact EventuallyEq.of_eq (condExp_const (stepFiltration2.le _) _)
        · have hindep_coord : ProbabilityTheory.Indep (coordMeas2 (t, m, b, false))
              (stepFiltration2 (dpsgdStepIdx 2 2 t m b)) prodMeas2 := by
            let Sset : Set (ℕ × Fin 2 × ℕ × Bool) := {(t, m, b, false)}
            let Tset : Set (ℕ × Fin 2 × ℕ × Bool) :=
              {p | p.2.2.1 < 2 ∧ dpsgdStepIdx 2 2 p.1 p.2.1 p.2.2.1 < dpsgdStepIdx 2 2 t m b}
            have hdisj : Disjoint Sset Tset :=
              Set.disjoint_singleton_left.mpr fun hm ↦ lt_irrefl _ hm.2
            simpa [Sset, Tset, stepFiltration2] using
              ProbabilityTheory.indep_iSup_of_disjoint coordMeas2_le iIndepFun_prodMeas2 hdisj
          have hsm : StronglyMeasurable[coordMeas2 (t, m, b, false)]
              (fun ω : Omega2 ↦ wM2 t m b ω 1 1) :=
            ((measurable_of_finite fun c : Fin 2 ↦
              if c = 0 then (0 : ℝ) else 1).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
          have hind_eq : (fun ω : Omega2 ↦ wM2 t m b ω 1 1) =
              Set.indicator {ω : Omega2 | ω (t, m, b, false) = 1} (fun _ ↦ (1 : ℝ)) := by
            ext ω; simp only [wM2, Matrix.diagonal_apply_eq]
            rcases fin2_eq_zero_or_one_w (ω (t, m, b, false)) with h | h <;> simp [h]
          have hms : MeasurableSet {ω : Omega2 | ω (t, m, b, false) = 1} :=
            (measurableSet_singleton (1 : Fin 2)).preimage (measurable_pi_apply _)
          have hint : ∫ ω, wM2 t m b ω 1 1 ∂prodMeas2 = S2 1 1 := by
            rw [hind_eq, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one,
              prodMeas2_real_eq_half]
            simp [S2]
          exact (condExp_indep_eq (coordMeas2_le _) (stepFiltration2.le _) hsm hindep_coord).trans
            (EventuallyEq.of_eq (funext fun _ ↦ hint))
      · have heq0 : (fun ω : Omega2 ↦ wM2 t m b ω k l) = fun _ ↦ (0 : ℝ) := by
          ext ω; simp [wM2, Matrix.diagonal_apply_ne _ hkl]
        have hs0 : S2 k l = 0 := Matrix.diagonal_apply_ne _ hkl
        rw [heq0, hs0]
        exact EventuallyEq.of_eq (condExp_const (stepFiltration2.le _) _)
  have h4 : Assumption4UnbiasedBoundedGrad (empiricalObj comp2) comp2 2 (1 / 2) := by
    rw [assumption4UnbiasedBoundedGrad_iff]
    refine ⟨by omega, by norm_num, by norm_num,
      fun i ↦ ⟨fun x ↦ (hasFDerivAt_comp2 i x).differentiableAt,
        (hasLipschitzGrad_comp2 i).continuous_grad⟩,
      fun x ↦ gradient_empiricalObj fun i ↦ (hasFDerivAt_comp2 i x).differentiableAt,
      fun i x ↦ ?_, fun x ↦ ?_⟩
    · have hsq : ‖gradient (comp2 i) x‖ ^ 2 ≤ 2 ^ 2 := by
        let sgn : ℝ := if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
        have hsgn : |sgn| = 1 / 2 := by dsimp only [sgn]; split_ifs <;> norm_num
        have h0 : |Real.sin (x.ofLp 0) + sgn * Real.cos (x.ofLp 0)| ≤ 3 / 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, hsgn]
          linarith [Real.abs_sin_le_one (x.ofLp 0), Real.abs_cos_le_one (x.ofLp 0)]
        have h1 : |(1 / 2 : ℝ) * Real.sin (x.ofLp 1)| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [Real.abs_sin_le_one (x.ofLp 1)]
        have h0sq : ‖(gradient (comp2 i) x).ofLp 0‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
          rw [gradient_comp2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_00, e2_10, mul_one, mul_zero,
            add_zero, Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
        have h1sq : ‖(gradient (comp2 i) x).ofLp 1‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [gradient_comp2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_01, e2_11, mul_one, mul_zero,
            zero_add, Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    · rw [empiricalObj_comp2, Fin.sum_univ_two]
      have hd0 : ‖gradient (comp2 0) x - gradient obj2 x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [gradient_comp2, gradient_obj2]
        have heq : (Real.sin (x.ofLp 0) + (if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else -(1 / 2)) *
                Real.cos (x.ofLp 0)) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 -
            (Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1) =
            ((1 / 2 : ℝ) * Real.cos (x.ofLp 0)) • e2 0 := by simp [add_smul]
        rw [heq, norm_smul, norm_e2, mul_one, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
        nlinarith [Real.cos_sq_le_one (x.ofLp 0)]
      have hd1 : ‖gradient (comp2 1) x - gradient obj2 x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [gradient_comp2, gradient_obj2]
        have heq : (Real.sin (x.ofLp 0) + (if (1 : Fin 2) = 0 then (1 / 2 : ℝ) else -(1 / 2)) *
                Real.cos (x.ofLp 0)) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1 -
            (Real.sin (x.ofLp 0) • e2 0 + ((1 / 2 : ℝ) * Real.sin (x.ofLp 1)) • e2 1) =
            (-(1 / 2 : ℝ) * Real.cos (x.ofLp 0)) • e2 0 := by simp [add_smul]
        rw [heq, norm_smul, norm_e2, mul_one, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
        nlinarith [Real.cos_sq_le_one (x.ofLp 0)]
      linarith
  have h5 : Assumption5BoundedDelays stepFiltration2 2 2 1 1 a2 τ2 rM2 := by
    rw [assumption5BoundedDelays_iff]
    refine ⟨fun b ↦ ⟨?_, ?_⟩, fun t _ ↦ ⟨?_, ?_⟩,
      fun _ _ _ _ _ ↦ isBinaryDiag_iff.mpr ⟨Matrix.isDiag_diagonal _, fun k ↦ by
        rcases fin2_eq_zero_or_one_w k with rfl | rfl <;> simp [rM2]⟩,
      fun _ _ _ _ _ ↦ measurable_const⟩
    · dsimp only [a2]; split_ifs <;> omega
    · dsimp only [a2]; split_ifs <;> omega
    · dsimp only [τ2]; split_ifs <;> omega
    · dsimp only [τ2]; split_ifs <;> omega
  have h6 : Assumption6SamplesIndepUniform prodMeas2 stepFiltration2 2 2 idx2 := by
    rw [assumption6SamplesIndepUniform_iff]
    have hinj : Function.Injective (fun p : ℕ × Fin 2 × ℕ ↦ (p.1, p.2.1, p.2.2, true)) := by
      intro p₁ p₂ h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg (fun q ↦ q.2.1) h
      have h3 := congr_arg (fun q ↦ q.2.2.1) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    refine ⟨iIndepFun_prodMeas2.precomp hinj, fun t m b i₀ ↦ ?_, fun t m b hb ↦ ?_,
      fun t m b hb ↦ ProbabilityTheory.indep_of_indep_of_le
        ((assumption2MaskSampleIndep_iff.mp h2).2 t m b hb) le_rfl le_sup_left⟩
    · simpa using prodMeas2_real_eq_half (t, m, b, true) i₀
    · have hcle : coordMeas2 (t, m, b, true) ≤ stepFiltration2 (dpsgdStepIdx 2 2 t m b + 1) :=
        le_iSup₂_of_le (t, m, b, true) ⟨hb, Nat.lt_succ_self _⟩ le_rfl
      exact (Measurable.of_comap_le le_rfl).mono hcle le_rfl
  have hthm1 := dpsgd_ergodic_grad_bound (fun _ ↦ 1 / 2000) (1 / 2000) v₀2 0 10
    (by omega) (by omega) (fun _ ↦ by norm_num) (by norm_num)
    hmin2 h1 h2 h3 h4 h5 h6 hasLipschitzGrad_comp2 (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
    (fun t _ ↦ by simp [Finset.Icc_self]; norm_num)
  have hsum_eq : (∑ _t ∈ Finset.range 10, (1 / 2000 : ℝ))⁻¹ *
      ∑ t ∈ Finset.range 10, (1 / 2000 : ℝ) * ∫ ω, ‖gradient (empiricalObj comp2)
        (dpsgdMasterSeq comp2 (fun _ ↦ 1 / 2000) (1 / 2000) 2 a2 τ2 rM2 wM2 idx2 v₀2 t ω)‖ ^ 2
        ∂prodMeas2 =
      (10 : ℝ)⁻¹ * ∑ t ∈ Finset.range 10, ∫ ω, ‖gradient (empiricalObj comp2)
        (dpsgdMasterSeq comp2 (fun _ ↦ 1 / 2000) (1 / 2000) 2 a2 τ2 rM2 wM2 idx2 v₀2 t ω)‖ ^ 2
        ∂prodMeas2 := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; ring
  rw [hsum_eq, hgap2] at hthm1
  have hAeq : dpsgdEqualLrConst 2 (1 / 2) 2 (1 / 2) 2 2 = 228 := by
    rw [dpsgdEqualLrConst_apply, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have hA1 : 1 ≤ dpsgdEqualLrConst 2 (1 / 2) 2 (1 / 2) 2 2 := by rw [hAeq]; norm_num
  have hcor1 := dpsgd_ergodic_rate_equal_lr_of_one_le v₀2 0 682479
    (by omega) (by omega) (by omega) hmin2 h1 h2 h3 h4 h5 h6 hasLipschitzGrad_comp2
    (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) < 2) rfl hA1 rfl
    (by rw [hgap2, hAeq]; norm_num) (by rw [hgap2, hAeq]; norm_num)
    (by rw [hgap2, hAeq]; norm_num)
  rw [hgap2] at hcor1
  have hAbal_eq : dpsgdBalancedLrConst (1 / 2) 2 (1 / 2) 2 = 132 := by
    rw [dpsgdBalancedLrConst_apply]; norm_num
  have hAbal1 : 1 ≤ dpsgdBalancedLrConst (1 / 2) 2 (1 / 2) 2 := by rw [hAbal_eq]; norm_num
  obtain ⟨η, ρ₀, _, _, hpos, hprod, hbal⟩ := dpsgd_ergodic_rate_balanced_lr_of_one_le v₀2 0 1
    (by omega) (by omega) (by omega) hmin2 h1 h2 h3 h4 h5 h6 hasLipschitzGrad_comp2
    (by norm_num) (by norm_num) rfl hAbal1
    (by rw [hgap2, hAbal_eq]; norm_num) (by rw [hgap2, hAbal_eq]; norm_num)
  rw [hgap2] at hpos hprod hbal
  simp only [Nat.cast_one, Nat.cast_ofNat] at hprod hbal
  obtain ⟨hη_pos, hρ0_pos⟩ := hpos zero_lt_one
  refine ⟨comp2, prodMeas2, inferInstance, stepFiltration2, a2, τ2, rM2, wM2, idx2, S2, v₀2, 0,
    by simp [S2], hmin2, hgap2, hgrad0_pos, h1, h2, h3, h4, h5, h6,
    hasLipschitzGrad_comp2, hthm1, ⟨hA1, hcor1⟩,
    ⟨η, ρ₀, hη_pos, hρ0_pos, hprod, hbal⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2210_02882
