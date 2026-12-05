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

public import Papers.arxiv_2210_02882.LocalReadBound
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Martingale Orthogonality and Per-Round Noise and Drift Sum Bounds

Formalizes exact $L^2$-orthogonality of bounded filtration martingale-difference sequences together
with the per-round martingale noise sum $N_t$, expected gradient drift sum $G_t$, adaptedness,
norm bounds, zero conditional expectation, and delayed second-moment bounds needed in Theorem 1
(`arXiv:2210.02882v1`, Section 6, Eqs. `\label{proof_1}`–`\label{proof_10}`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2210_02882.integral_sum_Ico_norm_sq_of_martingaleDiff`: exact second-moment
  orthogonality for bounded filtration martingale-difference sequences.
- `Papers.arxiv_2210_02882.dpsgdNoiseSum`, `Papers.arxiv_2210_02882.dpsgdDriftSum`:
  per-round martingale-noise and expected-drift gradient sums.
- `Papers.arxiv_2210_02882.dpsgdMasterSeq_succ_sub_decomp`,
  `Papers.arxiv_2210_02882.condExp_dpsgdNoiseSum_eq_zero`,
  `Papers.arxiv_2210_02882.integral_dpsgdNoiseSum_norm_sq_le`,
  `Papers.arxiv_2210_02882.integral_staleNoiseSum_norm_sq_le`: increment decomposition and
  second-moment bounds for per-round and delayed martingale noise sums.

## Source correspondence

- `DPSGD_main.tex`, Section 6, Eqs. `\label{proof_1}`–`\label{proof_10}` (lines 625–666).
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped RealInnerProductSpace

section MartingaleOrthogonality

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma integrable_of_bdd_euclid (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hmeas : Measurable[mΩ] X) {C : ℝ}
    (hb : ∀ ω : Ω, ‖X ω‖ ≤ C) : Integrable X μ :=
  ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hb)⟩

private lemma integrable_sq_of_bdd {E : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {g : Ω → E} (hg : Measurable[mΩ] g) {C : ℝ} (hb : ∀ ω : Ω, ‖g ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ :=
  ⟨((continuous_norm.pow 2).measurable.comp hg).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [norm_nonneg (g ω), hb ω]) (hb ω))⟩

/-- Expecting zero conditional inner product when one factor is $\mathcal{F}_0$-measurable and the
other has zero conditional expectation given $\mathcal{F}_0$. -/
theorem integral_inner_eq_zero_of_condExp_zero {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) {U W : Ω → EuclideanSpace ℝ (Fin d)}
    (hUm : Measurable[mΩ] U) (hWm : Measurable[m₀] W)
    {CU CW : ℝ} (hCU : 0 ≤ CU) (hUb : ∀ ω, ‖U ω‖ ≤ CU) (hWb : ∀ ω, ‖W ω‖ ≤ CW)
    (hUce : μ[U | m₀] =ᵐ[μ] 0) :
    ∫ ω, ⟪U ω, W ω⟫ ∂μ = 0 := by
  have hWmΩ := hWm.mono hm₀ le_rfl
  have hUW_int : Integrable (fun ω ↦ innerSL ℝ (U ω) (W ω)) μ :=
    ⟨(continuous_inner.measurable.comp (hUm.prodMk hWmΩ)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := CU * CW) (Eventually.of_forall fun ω ↦ by
        simp only [innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hUb ω) (hWb ω) (norm_nonneg _) hCU))⟩
  have hce : μ[(fun ω ↦ innerSL ℝ (U ω) (W ω)) | m₀] =ᵐ[μ] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hWm.stronglyMeasurable
      hUW_int (integrable_of_bdd_euclid μ hUm hUb), hUce] with ω hb1 hb2
    rw [hb1, hb2]; simp
  rw [show (fun ω ↦ ⟪U ω, W ω⟫) = fun ω ↦ innerSL ℝ (U ω) (W ω) from rfl,
    ← integral_condExp hm₀, integral_congr_ae hce, Pi.zero_def, integral_zero]

private lemma integral_add_norm_sq_of_condExp_zero {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) {U W : Ω → EuclideanSpace ℝ (Fin d)}
    (hUm : Measurable[mΩ] U) (hWm : Measurable[m₀] W)
    {CU CW : ℝ} (hCU : 0 ≤ CU) (hUb : ∀ ω, ‖U ω‖ ≤ CU) (hWb : ∀ ω, ‖W ω‖ ≤ CW)
    (hUce : μ[U | m₀] =ᵐ[μ] 0) :
    ∫ ω, ‖W ω + U ω‖ ^ 2 ∂μ = ∫ ω, ‖W ω‖ ^ 2 ∂μ + ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
  have hWmΩ := hWm.mono hm₀ le_rfl
  have hW2 : Integrable (fun ω ↦ ‖W ω‖ ^ 2) μ := integrable_sq_of_bdd μ hWmΩ hWb
  have hU2 : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := integrable_sq_of_bdd μ hUm hUb
  have hWU_int : Integrable (fun ω ↦ innerSL ℝ (U ω) (W ω)) μ :=
    ⟨(continuous_inner.measurable.comp (hUm.prodMk hWmΩ)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := CU * CW) (Eventually.of_forall fun ω ↦ by
        simp only [innerSL_apply_apply, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hUb ω) (hWb ω) (norm_nonneg _) hCU))⟩
  have h2WU : Integrable (fun ω ↦ 2 * ⟪W ω, U ω⟫) μ :=
    (hWU_int.congr (Eventually.of_forall fun ω ↦ by
      simp [innerSL_apply_apply, real_inner_comm])).const_mul 2
  have hW2_add : Integrable (fun ω ↦ ‖W ω‖ ^ 2 + 2 * ⟪W ω, U ω⟫) μ := hW2.add h2WU
  have hcross : ∫ ω, ⟪W ω, U ω⟫ ∂μ = 0 := by
    rw [show (fun ω ↦ ⟪W ω, U ω⟫) = fun ω ↦ ⟪U ω, W ω⟫ from funext fun ω ↦ real_inner_comm _ _]
    exact integral_inner_eq_zero_of_condExp_zero hm₀ hUm hWm hCU hUb hWb hUce
  calc
    ∫ ω, ‖W ω + U ω‖ ^ 2 ∂μ =
        ∫ ω, (‖W ω‖ ^ 2 + 2 * ⟪W ω, U ω⟫) + ‖U ω‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ norm_add_sq_real (W ω) (U ω))
    _ = (∫ ω, ‖W ω‖ ^ 2 ∂μ + ∫ ω, 2 * ⟪W ω, U ω⟫ ∂μ) + ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
      rw [integral_add hW2_add hU2, integral_add hW2 h2WU]
    _ = ∫ ω, ‖W ω‖ ^ 2 ∂μ + ∫ ω, ‖U ω‖ ^ 2 ∂μ := by
      rw [integral_const_mul, hcross, mul_zero, add_zero]

/-- Exact $L^2$-orthogonality of a bounded martingale-difference sequence with step schedule
$s : \mathbb{N} \to \mathbb{N}$ adapted to a filtration $\mathcal{F}$: if $Z_k$ is
$\mathcal{F}_{s(k+1)}$-measurable and $\mathbb{E}[Z_k \mid \mathcal{F}_{s(k)}] = 0$, then
$\mathbb{E}\|\sum_{k \in [a, b)} Z_k\|^2 = \sum_{k \in [a, b)} \mathbb{E}\|Z_k\|^2$. -/
theorem integral_sum_Ico_norm_sq_of_martingaleDiff (ℱ : Filtration ℕ mΩ) (s : ℕ → ℕ)
    (hs : Monotone s) (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hZm : ∀ k, Measurable[ℱ (s (k + 1))] (Z k))
    (hZb : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖Z k ω‖ ≤ C)
    (hZce : ∀ k, μ[Z k | ℱ (s k)] =ᵐ[μ] 0) (a b : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.Ico a b, Z k ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico a b, ∫ ω, ‖Z k ω‖ ^ 2 ∂μ := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hsplit : ∀ ω, ∑ k ∈ Finset.Ico a (b + 1), Z k ω =
          (∑ k ∈ Finset.Ico a b, Z k ω) + Z b ω :=
        fun ω ↦ Finset.sum_Ico_succ_top hab (fun k ↦ Z k ω)
      simp_rw [hsplit]
      rw [Finset.sum_Ico_succ_top hab]
      let W : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ k ∈ Finset.Ico a b, Z k ω
      have hWm : Measurable[ℱ (s b)] W :=
        Finset.measurable_sum (Finset.Ico a b) fun k hk ↦
          (hZm k).mono (ℱ.mono (hs (Finset.mem_Ico.mp hk).2)) le_rfl
      have hWb : ∃ CW : ℝ, 0 ≤ CW ∧ ∀ ω, ‖W ω‖ ≤ CW := by
        choose C hC0 hCb using hZb
        refine ⟨∑ k ∈ Finset.Ico a b, C k, Finset.sum_nonneg fun k _ ↦ hC0 k, fun ω ↦ ?_⟩
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hCb k ω)
      rcases hWb with ⟨CW, _, hCW⟩
      rcases hZb b with ⟨CU, hCU0, hCU⟩
      have hZmΩ : Measurable[mΩ] (Z b) := (hZm b).mono (ℱ.le _) le_rfl
      have heq : ∫ ω, ‖W ω + Z b ω‖ ^ 2 ∂μ = ∫ ω, ‖W ω‖ ^ 2 ∂μ + ∫ ω, ‖Z b ω‖ ^ 2 ∂μ :=
        integral_add_norm_sq_of_condExp_zero (ℱ.le _) hZmΩ hWm hCU0 hCU hCW (hZce b)
      simpa only [W] using heq.trans (by rw [ih])
    · simp [Finset.Ico_eq_empty_of_le (by omega : b + 1 ≤ a)]

end MartingaleOrthogonality

section StepSumsAndBounds

variable {d n M tildeB D D' : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
  {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {idx : ℕ → Fin M → ℕ → Ω → Fin n} {S : Matrix (Fin d) (Fin d) ℝ} {α V σ L : ℝ}

private lemma integrable_sum_pi {ι E : Type*} (μ : Measure Ω)
    [NormedAddCommGroup E] (s : Finset ι) {g : ι → Ω → E} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (∑ i ∈ s, g i) μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Per-round martingale noise sum $N_t(\omega) = \sum_{m,b} (S_{t,m,b}\nabla f_{i_{t,m,b}}(\hat u)
- S\nabla f(\hat u))$. -/
noncomputable def dpsgdNoiseSum
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (S : Matrix (Fin d) (Fin d) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
    (Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
      Matrix.toEuclideanLin S (gradient f
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)))

/-- Per-round expected gradient drift sum
$G_t(\omega) = \sum_{m,b} \nabla f(\hat u_{t-\tau_{t,m},m,b}(\omega))$. -/
noncomputable def dpsgdDriftSum
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
    gradient f (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)

/-- Defining equation for `dpsgdNoiseSum`. -/
theorem dpsgdNoiseSum_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (S : Matrix (Fin d) (Fin d) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t = fun ω ↦
      ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        (Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
          Matrix.toEuclideanLin S (gradient f
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) := by
  rfl

/-- Pointwise evaluation of `dpsgdNoiseSum`. -/
@[simp]
theorem dpsgdNoiseSum_apply
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (S : Matrix (Fin d) (Fin d) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω =
      ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        (Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
          Matrix.toEuclideanLin S (gradient f
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) := by
  rfl

/-- Defining equation for `dpsgdDriftSum`. -/
theorem dpsgdDriftSum_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t = fun ω ↦
      ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        gradient f (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω) := by
  rfl

/-- Pointwise evaluation of `dpsgdDriftSum`. -/
@[simp]
theorem dpsgdDriftSum_apply
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        gradient f (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω) := by
  rfl

/-- Decomposition of the master increment $v_{t+1} - v_t$ into martingale noise $N_t$ and
expected drift $S G_t$. -/
theorem dpsgdMasterSeq_succ_sub_decomp
    (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω -
        dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      -(η * ρ t) •
        (dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω +
          Matrix.toEuclideanLin S
            (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)) := by
  rw [dpsgdMasterSeq_succ_sub]
  congr 1
  simp only [dpsgdNoiseSum, dpsgdDriftSum, map_sum, Finset.sum_sub_distrib, sub_add_cancel]

/-- Norm bound $\|S \nabla f(x)\| \le V$ from Assumption 3 ($\alpha \le S_{k,k} \le 1$) and
Assumption 4 ($\|\nabla f_i(x)\| \le V$). -/
theorem toEuclideanLin_S_grad_norm_le
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin S (gradient f x)‖ ≤ V := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, hSd, _, hα0, hSα1, _⟩
  have hsq : ‖Matrix.toEuclideanLin S (gradient f x)‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 :=
    (norm_toEuclideanLin_sq_le_diagQuadForm hSd
      (fun k ↦ hα0.le.trans (hSα1 k).1) (fun k ↦ (hSα1 k).2) (gradient f x)).trans <| by
      rw [diagQuadForm_apply, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hSα1 k).2, sq_nonneg ((gradient f x).ofLp k)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2.trans (h4.norm_gradient_le x)

/-- Continuity of $\nabla f$ deduced from Assumption 4. -/
theorem continuous_grad_of_a4 (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) :
    Continuous (gradient f) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, hunb, _⟩
  have hc : ∀ i : Fin n, Continuous (gradient (fComp i)) := fun i ↦ (h4c i).2
  rw [funext hunb]; fun_prop

/-- $\mathcal{F}_{(t+1)M\tilde B}$-measurability of the expected drift sum $G_t$. -/
theorem measurable_dpsgdDriftSum (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (t : ℕ) :
    Measurable[ℱ ((t + 1) * M * tildeB)]
      (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t) := by
  refine Finset.measurable_sum Finset.univ fun m _ ↦
    Finset.measurable_sum (Finset.range tildeB) fun b hb ↦ ?_
  have hbB := Finset.mem_range.mp hb
  have hle : dpsgdStepIdx M tildeB t m b ≤ (t + 1) * M * tildeB :=
    le_trans (Nat.le_succ _) (dpsgdStepIdx_succ_le_mul_succ t m hbB)
  exact (continuous_grad_of_a4 h4).measurable.comp
    ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hbB.le).mono (ℱ.mono hle) le_rfl)

/-- $\mathcal{F}_{(t+1)M\tilde B}$-measurability of the martingale noise sum $N_t$. -/
theorem measurable_dpsgdNoiseSum (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (t : ℕ) :
    Measurable[ℱ ((t + 1) * M * tildeB)]
      (dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t) := by
  refine Finset.measurable_sum Finset.univ fun m _ ↦
    Finset.measurable_sum (Finset.range tildeB) fun b hb ↦ ?_
  have hbB := Finset.mem_range.mp hb
  have hle_step := dpsgdStepIdx_succ_le_mul_succ t m hbB
  have h1 := (measurable_maskedStochGrad_step ρ η v₀ h3 h4 h5 h6 t m hbB).mono
    (ℱ.mono hle_step) le_rfl
  have h2 : Measurable[ℱ ((t + 1) * M * tildeB)] (fun ω ↦ Matrix.toEuclideanLin S
      (gradient f (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) := by
    have hread := (measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hbB.le).mono
      (ℱ.mono (le_trans (Nat.le_succ _) hle_step)) le_rfl
    exact ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S)).comp
      (continuous_grad_of_a4 h4)).measurable.comp hread
  exact h1.sub h2

/-- $\mathcal{F}_{\mathrm{step}(t,m,b)+1}$-measurability of the unmasked stochastic gradient
$\nabla f_{i_{t,m,b}}(\hat u_{t,m,b})$. -/
theorem measurable_stochGrad_step_of_lt (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
    (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)]
      (fun ω ↦ gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) := by
  classical
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, _⟩
  rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, _, h6m, _⟩
  have hread := (measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le).mono
    (ℱ.mono (Nat.le_succ _)) le_rfl
  rw [show (fun ω ↦ gradient (fComp (idx t m b ω))
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) =
      fun ω ↦ ∑ i₀ : Fin n, Set.indicator {ω' | idx t m b ω' = i₀}
        (fun ω' ↦ gradient (fComp i₀)
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω')) ω from
    funext fun ω ↦ by
      symm; refine (Finset.sum_eq_single (idx t m b ω) (fun i₀ _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans
        (Set.indicator_of_mem (show ω ∈ {ω' | idx t m b ω' = idx t m b ω} from rfl) _)
      exact Set.indicator_of_notMem (show ω ∉ {ω' | idx t m b ω' = i₀} from fun h ↦ hne h.symm) _]
  exact Finset.measurable_sum Finset.univ fun i₀ _ ↦ ((h4c i₀).2.measurable.comp hread).indicator
    ((h6m t m b hb) (DiscreteMeasurableSpace.forall_measurableSet ({i₀} : Set (Fin n))))

/-- Uniform norm bound $\|N_t(\omega)\| \le 2 M \tilde B V$. -/
theorem norm_dpsgdNoiseSum_le (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (t : ℕ) (ω : Ω) :
    ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ≤
      (M : ℝ) * (tildeB : ℝ) * (2 * V) := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, _, _, h4V, _⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (tildeB : ℝ) * (2 * V))
    fun m _ ↦ (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * V) fun b _ ↦
      (norm_sub_le _ _).trans (by
        have h1 := ((h3bin t m b ω).norm_toEuclideanLin_le
          (gradient (fComp (idx t m b ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))).trans
          (h4V (idx t m b ω) _)
        have h2 := toEuclideanLin_S_grad_norm_le h3 h4
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)
        linarith)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))

/-- Uniform norm bound $\|G_t(\omega)\| \le M \tilde B V$. -/
theorem norm_dpsgdDriftSum_le (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (t : ℕ) (ω : Ω) :
    ‖dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω‖ ≤
      (M : ℝ) * (tildeB : ℝ) * V :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (tildeB : ℝ) * V) fun _ _ ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ V) fun _ _ ↦
      h4.norm_gradient_le _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))

/-- Uniform norm bound $\|S G_t(\omega)\| \le M \tilde B V$. -/
theorem norm_toEuclideanLin_S_dpsgdDriftSum_le (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (t : ℕ) (ω : Ω) :
    ‖Matrix.toEuclideanLin S
        (dpsgdDriftSum f fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω)‖ ≤
      (M : ℝ) * (tildeB : ℝ) * V := by
  dsimp only [dpsgdDriftSum]; rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (tildeB : ℝ) * V)
    fun _ _ ↦ ?_).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]))
  rw [map_sum]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ V) fun _ _ ↦
    toEuclideanLin_S_grad_norm_le h3 h4 _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))

section ProbPerRound

variable [IsProbabilityMeasure μ]

/-- Zero conditional expectation of $N_t$ given round-start filtration
$\mathcal{F}_{t M \tilde B}$. -/
theorem condExp_dpsgdNoiseSum_eq_zero (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (t : ℕ) :
    μ[dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t |
        ℱ (t * M * tildeB)] =ᵐ[μ] 0 := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, _, _, h4V, _⟩
  let Z : Fin M → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m b ω ↦
    Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
    Matrix.toEuclideanLin S (gradient f
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))
  have hZint : ∀ m : Fin M, ∀ b < tildeB, Integrable (Z m b) μ := fun m b hb ↦ by
    have hm_s : Measurable[mΩ] (Z m b) :=
      ((measurable_maskedStochGrad_step ρ η v₀ h3 h4 h5 h6 t m hb).mono (ℱ.le _) le_rfl).sub
        (((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S)).comp
          (continuous_grad_of_a4 h4)).measurable.comp
          ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le).mono (ℱ.le _) le_rfl))
    exact integrable_of_bdd_euclid μ hm_s (C := 2 * V) fun ω ↦ (norm_sub_le _ _).trans <| by
      linarith [((h3bin t m b ω).norm_toEuclideanLin_le
        (gradient (fComp (idx t m b ω))
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))).trans
        (h4V (idx t m b ω) _),
        toEuclideanLin_S_grad_norm_le h3 h4
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)]
  have hZce : ∀ m : Fin M, ∀ b ∈ Finset.range tildeB,
      μ[Z m b | ℱ (t * M * tildeB)] =ᵐ[μ] 0 := fun m b hb ↦ by
    have hbB := Finset.mem_range.mp hb
    have htower : μ[μ[Z m b | ℱ (dpsgdStepIdx M tildeB t m b)] | ℱ (t * M * tildeB)] =ᵐ[μ]
        μ[Z m b | ℱ (t * M * tildeB)] :=
      condExp_condExp_of_le (ℱ.mono (mul_le_dpsgdStepIdx M tildeB t m b)) (ℱ.le _)
    have hstep := condExp_martingale_diff_eq_zero ρ η v₀ h3 h4 h5 h6 h2 t m hbB
    refine htower.symm.trans ((condExp_congr_ae hstep).trans ?_)
    exact condExp_zero.eventuallyEq
  have hsum_m : ∀ m : Fin M, μ[(fun ω ↦ ∑ b ∈ Finset.range tildeB, Z m b ω) |
      ℱ (t * M * tildeB)] =ᵐ[μ] 0 := fun m ↦ by
    have h1 := condExp_finsetSum (s := Finset.range tildeB) (fun b hb ↦
      hZint m b (Finset.mem_range.mp hb)) (ℱ (t * M * tildeB))
    have h2 : ∀ᵐ ω ∂μ, ∀ b ∈ Finset.range tildeB, μ[Z m b | ℱ (t * M * tildeB)] ω = 0 :=
      (Finset.eventually_all (Finset.range tildeB)).mpr (hZce m)
    filter_upwards [h1, h2] with ω hω1 hω2
    have hsum_fn : (fun ω ↦ ∑ b ∈ Finset.range tildeB, Z m b ω) =
        ∑ b ∈ Finset.range tildeB, Z m b := by ext ω'; simp
    rw [hsum_fn, hω1, Finset.sum_apply]
    exact Finset.sum_eq_zero fun b hb ↦ hω2 b hb
  have hS_int : ∀ m : Fin M, Integrable (fun ω ↦ ∑ b ∈ Finset.range tildeB, Z m b ω) μ := by
    intro m
    exact (integrable_sum_pi μ (Finset.range tildeB) fun b hb ↦
      hZint m b (Finset.mem_range.mp hb)).congr (Eventually.of_forall fun _ ↦ by simp)
  have houter := condExp_finsetSum (s := (Finset.univ : Finset (Fin M)))
    (fun m _ ↦ hS_int m) (ℱ (t * M * tildeB))
  rw [show (∑ m : Fin M, fun ω ↦ ∑ b ∈ Finset.range tildeB, Z m b ω) =
    dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t from
    by ext ω; simp [dpsgdNoiseSum, Z]] at houter
  filter_upwards [houter, eventually_all.mpr hsum_m] with ω hω1 hω2
  rw [hω1, Finset.sum_apply]; exact Finset.sum_eq_zero fun m _ ↦ hω2 m

private noncomputable def stepNoiseDiff
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (S : Matrix (Fin d) (Fin d) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hk : ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k then
    let m := hk.choose
    let b := hk.choose_spec.choose
    Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
      Matrix.toEuclideanLin S (gradient f
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))
  else 0

private lemma stepNoiseDiff_eq_of_exists (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t k : ℕ) (ω : Ω)
    (hk : ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k) :
    stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω =
      Matrix.toEuclideanLin (writeMask t hk.choose hk.choose_spec.choose ω)
          (gradient (fComp (idx t hk.choose hk.choose_spec.choose ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
              hk.choose_spec.choose ω)) -
        Matrix.toEuclideanLin S (gradient f
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
            hk.choose_spec.choose ω)) := by
  classical
  dsimp only [stepNoiseDiff]; split_ifs; rfl

private lemma stepNoiseDiff_eq_zero (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t k : ℕ) (ω : Ω)
    (hk : ¬ ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k) :
    stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω = 0 := by
  classical
  dsimp only [stepNoiseDiff]; split_ifs; rfl

private lemma integral_dpsgdNoiseSum_norm_sq_eq (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (t : ℕ) :
    ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ =
      ∑ k ∈ Finset.Ico (t * M * tildeB) ((t + 1) * M * tildeB),
        ∫ ω, ‖stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω‖ ^ 2 ∂μ := by
  classical
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, h4V, _⟩
  let Zs : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω
  have hinj : ∀ m₁ m₂ : Fin M, ∀ b₁ b₂, b₁ < tildeB → b₂ < tildeB →
      dpsgdStepIdx M tildeB t m₁ b₁ = dpsgdStepIdx M tildeB t m₂ b₂ → m₁ = m₂ ∧ b₁ = b₂ := by
    intro m₁ m₂ b₁ b₂ hb1 hb2 heq
    simp only [dpsgdStepIdx_apply] at heq
    have hm : (t * M + m₁.1) = (t * M + m₂.1) := by nlinarith
    exact ⟨Fin.ext (by omega), by rw [hm] at heq; omega⟩
  have hsum_eq : ∀ ω, dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω =
      ∑ k ∈ Finset.Ico (t * M * tildeB) ((t + 1) * M * tildeB), Zs k ω := by
    intro ω
    have hbij : ∑ p ∈ Finset.univ ×ˢ Finset.range tildeB,
        (Matrix.toEuclideanLin (writeMask t p.1 p.2 ω) (gradient (fComp (idx t p.1 p.2 ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t p.1 p.2 ω)) -
          Matrix.toEuclideanLin S (gradient f
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t p.1 p.2 ω))) =
        ∑ k ∈ Finset.Ico (t * M * tildeB) ((t + 1) * M * tildeB), Zs k ω := by
      refine Finset.sum_bij (fun p _ ↦ dpsgdStepIdx M tildeB t p.1 p.2) ?_ ?_ ?_ ?_
      · intro ⟨m, b⟩ hp
        have hbB := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_Ico.mpr
          ⟨mul_le_dpsgdStepIdx M tildeB t m b, dpsgdStepIdx_succ_le_mul_succ t m hbB⟩
      · intro ⟨m₁, b₁⟩ hp1 ⟨m₂, b₂⟩ hp2 heq
        have hb1 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
        have hb2 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
        obtain ⟨rfl, rfl⟩ := hinj m₁ m₂ b₁ b₂ hb1 hb2 heq
        rfl
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
        rcases Nat.eq_zero_or_pos tildeB with rfl | hBpos
        · simp at hk1 hk2
        · rcases Nat.eq_zero_or_pos M with rfl | hMpos
          · simp at hk1 hk2
          · let q := k / tildeB
            let b := k % tildeB
            have hbB : b < tildeB := Nat.mod_lt _ hBpos
            have hq1 : t * M ≤ q := by
              rw [Nat.le_div_iff_mul_le hBpos]; exact hk1
            have hq2 : q < (t + 1) * M := by
              rw [Nat.div_lt_iff_lt_mul hBpos]; exact hk2
            let m : Fin M := ⟨q - t * M, by rw [add_mul, one_mul] at hq2; omega⟩
            refine ⟨(m, b),
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hbB⟩, ?_⟩
            simp only [dpsgdStepIdx_apply, m, show t * M + (q - t * M) = q by omega]
            exact Nat.div_add_mod' k tildeB
      · intro ⟨m, b⟩ hp
        have hbB := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        have hex : ∃ (m' : Fin M) (b' : ℕ), b' < tildeB ∧ dpsgdStepIdx M tildeB t m' b' =
            dpsgdStepIdx M tildeB t m b := ⟨m, b, hbB, rfl⟩
        dsimp only [Zs]
        rw [stepNoiseDiff_eq_of_exists (f := f) (fComp := fComp) ρ η (S := S) v₀ t _ ω hex]
        obtain ⟨hm_eq, hb_eq⟩ := hinj hex.choose m hex.choose_spec.choose b
          hex.choose_spec.choose_spec.1 hbB hex.choose_spec.choose_spec.2
        have hstep : ∀ (m' : Fin M) (b' : ℕ), m = m' → b = b' →
            Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
              Matrix.toEuclideanLin S (gradient f
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) =
            Matrix.toEuclideanLin (writeMask t m' b' ω) (gradient (fComp (idx t m' b' ω))
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m' b' ω)) -
              Matrix.toEuclideanLin S (gradient f
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m' b' ω)) := by
          rintro _ _ rfl rfl; rfl
        exact hstep _ _ hm_eq.symm hb_eq.symm
    rw [← hbij, Finset.sum_product]; rfl
  simp_rw [hsum_eq]
  refine integral_sum_Ico_norm_sq_of_martingaleDiff ℱ id monotone_id Zs ?_ ?_ ?_ _ _
  · intro k
    by_cases hk : ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k
    · have hfn : Zs k = fun ω ↦
          Matrix.toEuclideanLin (writeMask t hk.choose hk.choose_spec.choose ω)
              (gradient (fComp (idx t hk.choose hk.choose_spec.choose ω))
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
                  hk.choose_spec.choose ω)) -
            Matrix.toEuclideanLin S (gradient f
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
                hk.choose_spec.choose ω)) :=
        funext fun ω ↦
          stepNoiseDiff_eq_of_exists (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk
      rw [hfn]
      have hbB : hk.choose_spec.choose < tildeB := hk.choose_spec.choose_spec.1
      have hk_eq : dpsgdStepIdx M tildeB t hk.choose hk.choose_spec.choose = k :=
        hk.choose_spec.choose_spec.2
      refine (((measurable_maskedStochGrad_step ρ η v₀ h3 h4 h5 h6 t hk.choose hbB).sub
        (((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin S)).comp
          (continuous_grad_of_a4 h4)).measurable.comp
          ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t hk.choose hbB.le).mono
            (ℱ.mono (Nat.le_succ _)) le_rfl))).mono
        (ℱ.mono (le_of_eq (congrArg (· + 1) hk_eq))) le_rfl)
    · have hfn : Zs k = fun _ ↦ 0 := funext fun ω ↦
        stepNoiseDiff_eq_zero (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk
      rw [hfn]; exact measurable_const
  · intro k
    refine ⟨2 * V, by linarith, fun ω ↦ ?_⟩
    by_cases hk : ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k
    · dsimp only [Zs]
      rw [stepNoiseDiff_eq_of_exists (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk]
      set m := hk.choose
      set b := hk.choose_spec.choose
      refine (norm_sub_le _ _).trans ?_
      have h1 := ((h3bin t m b ω).norm_toEuclideanLin_le
        (gradient (fComp (idx t m b ω))
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))).trans
        (h4V (idx t m b ω) _)
      have h2 := toEuclideanLin_S_grad_norm_le h3 h4
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)
      linarith
    · dsimp only [Zs]
      rw [stepNoiseDiff_eq_zero (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk, norm_zero]
      linarith
  · intro k
    by_cases hk : ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k
    · have hfn : Zs k = fun ω ↦
          Matrix.toEuclideanLin (writeMask t hk.choose hk.choose_spec.choose ω)
              (gradient (fComp (idx t hk.choose hk.choose_spec.choose ω))
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
                  hk.choose_spec.choose ω)) -
            Matrix.toEuclideanLin S (gradient f
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
                hk.choose_spec.choose ω)) :=
        funext fun ω ↦
          stepNoiseDiff_eq_of_exists (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk
      rw [hfn]
      have hbB : hk.choose_spec.choose < tildeB := hk.choose_spec.choose_spec.1
      have hk_eq : dpsgdStepIdx M tildeB t hk.choose hk.choose_spec.choose = k :=
        hk.choose_spec.choose_spec.2
      rw [show id k = dpsgdStepIdx M tildeB t hk.choose hk.choose_spec.choose from hk_eq.symm]
      exact condExp_martingale_diff_eq_zero ρ η v₀ h3 h4 h5 h6 h2 t hk.choose hbB
    · have hfn : Zs k = 0 := funext fun ω ↦
        stepNoiseDiff_eq_zero (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk
      rw [hfn]; exact condExp_zero.eventuallyEq

private lemma integral_dpsgdNoiseSum_norm_sq_le_of_step (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (t : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ (m : Fin M) {b : ℕ}, b < tildeB →
      ∫ ω, ‖Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
        Matrix.toEuclideanLin S (gradient f
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))‖ ^ 2 ∂μ ≤ C) :
    ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
      (M : ℝ) * (tildeB : ℝ) * C := by
  classical
  rw [integral_dpsgdNoiseSum_norm_sq_eq ρ η v₀ h2 h3 h4 h5 h6 t]
  have hterm : ∀ k ∈ Finset.Ico (t * M * tildeB) ((t + 1) * M * tildeB),
      ∫ ω, ‖stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω‖ ^ 2 ∂μ ≤ C := by
    intro k _
    by_cases hk : ∃ (m : Fin M) (b : ℕ), b < tildeB ∧ dpsgdStepIdx M tildeB t m b = k
    · have hfun : (fun ω ↦
          ‖stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω‖ ^ 2) =
          fun ω ↦ ‖Matrix.toEuclideanLin (writeMask t hk.choose hk.choose_spec.choose ω)
              (gradient (fComp (idx t hk.choose hk.choose_spec.choose ω))
                (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
                  hk.choose_spec.choose ω)) -
            Matrix.toEuclideanLin S (gradient f
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t hk.choose
                hk.choose_spec.choose ω))‖ ^ 2 :=
        funext fun ω ↦ by
          rw [stepNoiseDiff_eq_of_exists (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk]
      rw [hfun]
      exact hstep hk.choose hk.choose_spec.choose_spec.1
    · have hfun : (fun ω ↦
          ‖stepNoiseDiff f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t k ω‖ ^ 2) =
          fun _ ↦ 0 := funext fun ω ↦ by
        rw [stepNoiseDiff_eq_zero (f := f) (fComp := fComp) ρ η (S := S) v₀ t k ω hk]
        simp
      rw [hfun, integral_zero]
      exact hC
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcard : ((t + 1) * M * tildeB - t * M * tildeB : ℕ) = M * tildeB := by
    rw [add_mul, one_mul, add_mul, Nat.add_sub_cancel_left]
  rw [hcard, Nat.cast_mul, mul_assoc]

/-- Variance-plus-mask bound $\mathbb{E}\|N_t\|^2 \le M \tilde B (\sigma^2 + (1 - \alpha)V^2)$. -/
theorem integral_dpsgdNoiseSum_norm_sq_le_var_add (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (hα1 : α ≤ 1) (t : ℕ) :
    ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
      (M : ℝ) * (tildeB : ℝ) * (σ ^ 2 + (1 - α) * V ^ 2) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, _, _⟩
  have hC : 0 ≤ σ ^ 2 + (1 - α) * V ^ 2 := by
    have : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    positivity
  exact integral_dpsgdNoiseSum_norm_sq_le_of_step ρ η v₀ h2 h3 h4 h5 h6 t hC fun m _ hb ↦
    integral_martingale_diff_norm_sq_le_var_add ρ η v₀ h3 h4 h5 h6 h2 hα1 t m hb

/-- Second-moment bound $\mathbb{E}\|N_t\|^2 \le M \tilde B V^2$ using orthogonality and
Assumption 4. -/
theorem integral_dpsgdNoiseSum_norm_sq_le (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (t : ℕ) :
    ∫ ω, ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ t ω‖ ^ 2 ∂μ ≤
      (M : ℝ) * (tildeB : ℝ) * V ^ 2 :=
  integral_dpsgdNoiseSum_norm_sq_le_of_step ρ η v₀ h2 h3 h4 h5 h6 t (sq_nonneg V) fun m _ hb ↦
    integral_martingale_diff_norm_sq_le ρ η v₀ h3 h4 h5 h6 h2 t m hb

/-- Delayed martingale-noise second-moment bound
$\mathbb{E}\|\sum_{j \in [a_0, b_0)} \rho_j N_j\|^2 \le
M \tilde B (\sigma^2 + (1 - \alpha) V^2) \sum_{j \in [a_0, b_0)} \rho_j^2$. -/
theorem integral_staleNoiseSum_norm_sq_le (ρ : ℕ → ℝ) (η : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
    (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx) (hα1 : α ≤ 1) (a0 b0 : ℕ) :
    ∫ ω, ‖∑ j ∈ Finset.Ico a0 b0,
        ρ j • dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j ω‖ ^ 2 ∂μ ≤
      (M : ℝ) * (tildeB : ℝ) * (σ ^ 2 + (1 - α) * V ^ 2) *
        ∑ j ∈ Finset.Ico a0 b0, (ρ j) ^ 2 := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, _, _⟩
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦
    ρ j • dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j ω
  have hZm : ∀ j, Measurable[ℱ ((j + 1) * M * tildeB)] (Z j) := fun j ↦
    (measurable_dpsgdNoiseSum ρ η v₀ h3 h4 h5 h6 j).const_smul (ρ j)
  have hZb : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖Z j ω‖ ≤ C := fun j ↦
    ⟨|ρ j| * ((M : ℝ) * (tildeB : ℝ) * (2 * V)), by positivity, fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_dpsgdNoiseSum_le ρ η v₀ h3 h4 j ω) (abs_nonneg _)⟩
  have hZce : ∀ j, μ[Z j | ℱ (j * M * tildeB)] =ᵐ[μ] 0 := fun j ↦ by
    have hsm : μ[Z j | ℱ (j * M * tildeB)] =ᵐ[μ]
        ρ j • μ[dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j |
          ℱ (j * M * tildeB)] :=
      condExp_smul (ρ j) (dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j) _
    filter_upwards [hsm, condExp_dpsgdNoiseSum_eq_zero ρ η v₀ h2 h3 h4 h5 h6 j] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, smul_zero]
  have hs_mono : Monotone (fun j ↦ j * M * tildeB) := fun j₁ j₂ h12 ↦
    Nat.mul_le_mul_right tildeB (Nat.mul_le_mul_right M h12)
  rw [show (fun ω ↦ ‖∑ j ∈ Finset.Ico a0 b0,
      ρ j • dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j ω‖ ^ 2) =
    fun ω ↦ ‖∑ j ∈ Finset.Ico a0 b0, Z j ω‖ ^ 2 from rfl,
    integral_sum_Ico_norm_sq_of_martingaleDiff ℱ (fun j ↦ j * M * tildeB) hs_mono Z
      hZm hZb hZce a0 b0]
  have hterm : ∀ j ∈ Finset.Ico a0 b0, ∫ ω, ‖Z j ω‖ ^ 2 ∂μ ≤
      (M : ℝ) * (tildeB : ℝ) * (σ ^ 2 + (1 - α) * V ^ 2) * (ρ j) ^ 2 := fun j _ ↦ by
    have hrew : (fun ω ↦ ‖Z j ω‖ ^ 2) = fun ω ↦ (ρ j) ^ 2 *
        ‖dpsgdNoiseSum f fComp ρ η tildeB a τ readMask writeMask idx S v₀ j ω‖ ^ 2 := by
      ext ω; simp only [Z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hrew, integral_const_mul, mul_comm ((ρ j) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (integral_dpsgdNoiseSum_norm_sq_le_var_add ρ η v₀ h2 h3 h4 h5 h6 hα1 j) (sq_nonneg _)
  exact (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm

end ProbPerRound

end StepSumsAndBounds

end Papers.arxiv_2210_02882
