module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy and Francis J. Doyle III,
"Personalized Dose Guidance using Safe Bayesian Optimization", arXiv:2210.16944 (v1),
https://arxiv.org/abs/2210.16944. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Statistics.Bayesian.KernelBandit
public import Papers.arxiv_2210_16944.BarrierDose
public import Papers.arxiv_2210_16944.GlycemicControl

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Probabilistic Safe Bayesian Dose Optimization and RKHS Instantiation (`arXiv:2210.16944v1`)

Formalization of Assumption 1 (well-calibrated Gaussian process constraint surrogates),
sequential interior-point barrier dose selection, Theorem 1 (anytime probabilistic safety
guarantee `f_i(x^k, d^k) ≥ 0` with probability at least `1 - δ` for all `k > 0` and
`i = 1, ..., m`), verification of Assumption 1 from reproducing kernel Hilbert space (RKHS)
Gaussian process posteriors via Chowdhury and Gopalan (2017, Theorem 2), and closed-loop
personalization of bolus insulin dose guidance from Sections 2–3 of Dinesh Krishnamoorthy and
Francis J. Doyle III, *Personalized Dose Guidance using Safe Bayesian Optimization*
(`arXiv:2210.16944v1`).

## Main declarations

* **Assumption 1 (calibrated constraint GP models)**:
  `Papers.arxiv_2210_16944.IsWellCalibratedConstraintGP`,
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_def`,
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_iff`,
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_antitone_delta`,
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_const_one`.
* **Sequential safe barrier dose policies**:
  `Papers.arxiv_2210_16944.IsSafeBarrierDoseSequence`,
  `Papers.arxiv_2210_16944.isSafeBarrierDoseSequence_def`,
  `Papers.arxiv_2210_16944.isSafeBarrierDoseSequence_iff`,
  `Papers.arxiv_2210_16944.exists_isSafeBarrierDoseSequence`,
  `Papers.arxiv_2210_16944.safeBarrierDoseSeq`,
  `Papers.arxiv_2210_16944.safeBarrierDoseSeq_zero`,
  `Papers.arxiv_2210_16944.safeBarrierDoseSeq_succ`,
  `Papers.arxiv_2210_16944.isSafeBarrierDoseSequence_safeBarrierDoseSeq`.
* **Theorem 1 (anytime probabilistic safety guarantee)**:
  `Papers.arxiv_2210_16944.prob_forall_feasible_of_isWellCalibratedConstraintGP`,
  `Papers.arxiv_2210_16944.prob_forall_mem_feasibleSet_of_isWellCalibratedConstraintGP`,
  `Papers.arxiv_2210_16944.prob_forall_constraint_pos_of_isWellCalibratedConstraintGP`.
* **RKHS GP verification of Assumption 1 and end-to-end safe Bayesian optimization**:
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_of_rkhs_gpPosterior`,
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_of_chowdhuryGopalan`,
  `Papers.arxiv_2210_16944.rkhs_safe_bayesian_opt_prob_ge`,
  `Papers.arxiv_2210_16944.rkhs_chowdhuryGopalan_safe_bayesian_opt_prob_ge`.
* **Bolus insulin safe Bayesian optimization and joint non-vacuity witness**:
  `Papers.arxiv_2210_16944.bolus_safe_bayesian_opt_prob_ge`,
  `Papers.arxiv_2210_16944.exists_safe_bayesian_opt_witness`.

## Source correspondence

Corresponds to `pmlr-sample.tex`, Section 2
(`\section{Technical details}`, lines 186–210) and Section 3 (`\section{\textit{In silico}
experimental results}`, lines 218–225) of `arXiv:2210.16944v1`:

* Assumption 1 (`pmlr-sample.tex` lines 191–193):
  `Papers.arxiv_2210_16944.IsWellCalibratedConstraintGP`.
* Chowdhury and Gopalan (2017, Theorem 2) justification of Assumption 1 (`pmlr-sample.tex`
  line 194): `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_of_rkhs_gpPosterior`,
  `Papers.arxiv_2210_16944.isWellCalibratedConstraintGP_of_chowdhuryGopalan`.
* Theorem 1 (`pmlr-sample.tex` lines 195–210):
  `Papers.arxiv_2210_16944.prob_forall_feasible_of_isWellCalibratedConstraintGP`,
  `Papers.arxiv_2210_16944.prob_forall_mem_feasibleSet_of_isWellCalibratedConstraintGP`,
  `Papers.arxiv_2210_16944.rkhs_safe_bayesian_opt_prob_ge`,
  `Papers.arxiv_2210_16944.rkhs_chowdhuryGopalan_safe_bayesian_opt_prob_ge`.
* Personalized bolus insulin safety (`pmlr-sample.tex` lines 218–225):
  `Papers.arxiv_2210_16944.bolus_safe_bayesian_opt_prob_ge`,
  `Papers.arxiv_2210_16944.exists_safe_bayesian_opt_witness`.

## Formalization Notes

None beyond the barrier sign and confidence-scaling discrepancies in Section 2 documented in
`Papers/arxiv_2210_16944/BarrierDose.lean` and `Papers/arxiv_2210_16944/README.md`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Real

namespace Papers.arxiv_2210_16944

/-! ### 1. Assumption 1: Well-calibrated Gaussian process constraint surrogates -/

section AssumptionOne

variable {X Ω : Type*} {mΩ : MeasurableSpace Ω} {m n_d : ℕ}

/-- **Assumption 1 (well-calibrated GP constraint surrogates)**: with probability at least `1 - δ`,
for every step `k + 1 ≥ 1`, every admissible dose `x ∈ S`, and every safety constraint `i : Fin m`,
the true constraint `f i (x, d (k + 1) ω)` lies within `√(β i (k + 1) ω) * σ i k ω (x, d (k + 1) ω)`
of the posterior mean `μ i k ω (x, d (k + 1) ω)` conditioned on the first `k` observations. -/
def IsWellCalibratedConstraintGP (P : Measure Ω) (S : Set X)
    (f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) (δ : ℝ) : Prop :=
  1 - δ ≤ P.real {ω | ∀ (k : ℕ) (x : X) (i : Fin m), x ∈ S →
    |f i (x, d (k + 1) ω) - μ i k ω (x, d (k + 1) ω)| ≤
      Real.sqrt (β i (k + 1) ω) * σ i k ω (x, d (k + 1) ω)}

/-- Definitional characterization of `Papers.arxiv_2210_16944.IsWellCalibratedConstraintGP`. -/
theorem isWellCalibratedConstraintGP_def (P : Measure Ω) (S : Set X)
    (f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) (δ : ℝ) :
    IsWellCalibratedConstraintGP P S f μ σ β d δ ↔
      1 - δ ≤ P.real {ω | ∀ (k : ℕ) (x : X) (i : Fin m), x ∈ S →
        |f i (x, d (k + 1) ω) - μ i k ω (x, d (k + 1) ω)| ≤
          Real.sqrt (β i (k + 1) ω) * σ i k ω (x, d (k + 1) ω)} := Iff.rfl

/-- Expansion lemma for `Papers.arxiv_2210_16944.IsWellCalibratedConstraintGP`. -/
@[simp, grind =]
theorem isWellCalibratedConstraintGP_iff {P : Measure Ω} {S : Set X}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℕ → Ω → ℝ} {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {δ : ℝ} :
    IsWellCalibratedConstraintGP P S f μ σ β d δ ↔
      1 - δ ≤ P.real {ω | ∀ (k : ℕ) (x : X) (i : Fin m), x ∈ S →
        |f i (x, d (k + 1) ω) - μ i k ω (x, d (k + 1) ω)| ≤
          Real.sqrt (β i (k + 1) ω) * σ i k ω (x, d (k + 1) ω)} := Iff.rfl

/-- Relaxing the failure tolerance from `δ₁` to `δ₂` (`δ₁ ≤ δ₂`) preserves
`IsWellCalibratedConstraintGP`. -/
theorem isWellCalibratedConstraintGP_antitone_delta {P : Measure Ω} {S : Set X}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℕ → Ω → ℝ} {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {δ₁ δ₂ : ℝ}
    (hcal : IsWellCalibratedConstraintGP P S f μ σ β d δ₁) (hδ : δ₁ ≤ δ₂) :
    IsWellCalibratedConstraintGP P S f μ σ β d δ₂ :=
  (sub_le_sub_left hδ 1).trans hcal

/-- Unit-confidence (`β = fun _ _ _ ↦ 1`) specialization of `IsWellCalibratedConstraintGP`. -/
theorem isWellCalibratedConstraintGP_const_one {P : Measure Ω} {S : Set X}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {δ : ℝ}
    (hcal : IsWellCalibratedConstraintGP P S f μ σ (fun _ _ _ ↦ 1) d δ) :
    1 - δ ≤ P.real {ω | ∀ (k : ℕ) (x : X) (i : Fin m), x ∈ S →
      |f i (x, d (k + 1) ω) - μ i k ω (x, d (k + 1) ω)| ≤ σ i k ω (x, d (k + 1) ω)} := by
  simpa [isWellCalibratedConstraintGP_def] using hcal

end AssumptionOne

/-! ### 2. Sequential safe barrier dose-guidance policies and Theorem 1 -/

section SequentialSafeBO

variable {X Ω : Type*} {m n_d : ℕ}

/-- Sequential safe barrier dose-guidance policy starting at baseline `xSeq 0 ω = x₀` and
selecting `xSeq (k + 1) ω` at step `k + 1 ≥ 1` via `IsSafeBarrierSelection` conditioned on the
first `k` observations. -/
def IsSafeBarrierDoseSequence (S : Set X)
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) (xSeq : ℕ → Ω → X) : Prop :=
  (∀ ω, xSeq 0 ω = x₀) ∧
    ∀ (k : ℕ) (ω : Ω), IsSafeBarrierSelection S (A k ω) (fun i ↦ μ i k ω) (fun i ↦ σ i k ω)
      (fun i ↦ β i (k + 1) ω) (τ (k + 1) ω) x₀ (d (k + 1) ω) (xSeq (k + 1) ω)

/-- Definitional characterization of `Papers.arxiv_2210_16944.IsSafeBarrierDoseSequence`. -/
theorem isSafeBarrierDoseSequence_def (S : Set X)
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) (xSeq : ℕ → Ω → X) :
    IsSafeBarrierDoseSequence S A μ σ β τ x₀ d xSeq ↔
      (∀ ω, xSeq 0 ω = x₀) ∧
        ∀ (k : ℕ) (ω : Ω), IsSafeBarrierSelection S (A k ω) (fun i ↦ μ i k ω) (fun i ↦ σ i k ω)
          (fun i ↦ β i (k + 1) ω) (τ (k + 1) ω) x₀ (d (k + 1) ω) (xSeq (k + 1) ω) := Iff.rfl

/-- Expansion lemma for `Papers.arxiv_2210_16944.IsSafeBarrierDoseSequence`. -/
@[simp, grind =]
theorem isSafeBarrierDoseSequence_iff {S : Set X}
    {A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℕ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {x₀ : X}
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {xSeq : ℕ → Ω → X} :
    IsSafeBarrierDoseSequence S A μ σ β τ x₀ d xSeq ↔
      (∀ ω, xSeq 0 ω = x₀) ∧
        ∀ (k : ℕ) (ω : Ω), IsSafeBarrierSelection S (A k ω) (fun i ↦ μ i k ω) (fun i ↦ σ i k ω)
          (fun i ↦ β i (k + 1) ω) (τ (k + 1) ω) x₀ (d (k + 1) ω) (xSeq (k + 1) ω) := Iff.rfl

/-- Canonical sequential safe barrier dose selector defined via `selectSafeBarrierDose`. -/
noncomputable def safeBarrierDoseSeq (S : Set X)
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) : ℕ → Ω → X
  | 0, _ => x₀
  | k + 1, ω => selectSafeBarrierDose S (A k ω) (fun i ↦ μ i k ω) (fun i ↦ σ i k ω)
      (fun i ↦ β i (k + 1) ω) (τ (k + 1) ω) x₀ (d (k + 1) ω)

/-- At `k = 0`, `safeBarrierDoseSeq` returns the known safe baseline `x₀`. -/
@[simp, grind =]
theorem safeBarrierDoseSeq_zero (S : Set X)
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) (ω : Ω) :
    safeBarrierDoseSeq S A μ σ β τ x₀ d 0 ω = x₀ := rfl

/-- At step `k + 1`, `safeBarrierDoseSeq` evaluates `selectSafeBarrierDose`. -/
@[simp, grind =]
theorem safeBarrierDoseSeq_succ (S : Set X)
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)) (k : ℕ) (ω : Ω) :
    safeBarrierDoseSeq S A μ σ β τ x₀ d (k + 1) ω =
      selectSafeBarrierDose S (A k ω) (fun i ↦ μ i k ω) (fun i ↦ σ i k ω)
        (fun i ↦ β i (k + 1) ω) (τ (k + 1) ω) x₀ (d (k + 1) ω) := rfl

/-- Whenever `S` is compact, `0 < τ (k + 1) ω`, and `A, μ, σ` are continuous on `S`,
`safeBarrierDoseSeq` satisfies `IsSafeBarrierDoseSequence`. -/
theorem isSafeBarrierDoseSequence_safeBarrierDoseSeq [TopologicalSpace X] {S : Set X}
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d))
    (hS : IsCompact S) (hτ : ∀ k ω, 0 < τ (k + 1) ω)
    (hA : ∀ k ω, ContinuousOn (fun x ↦ A k ω (x, d (k + 1) ω)) S)
    (hμ : ∀ k ω i, ContinuousOn (fun x ↦ μ i k ω (x, d (k + 1) ω)) S)
    (hσ : ∀ k ω i, ContinuousOn (fun x ↦ σ i k ω (x, d (k + 1) ω)) S) :
    IsSafeBarrierDoseSequence S A μ σ β τ x₀ d (safeBarrierDoseSeq S A μ σ β τ x₀ d) :=
  ⟨fun _ ↦ rfl, fun k ω ↦ isSafeBarrierSelection_selectSafeBarrierDose x₀ hS (hτ k ω)
    (hA k ω) (hμ k ω) (hσ k ω)⟩

/-- Unconditional existence of a safe barrier dose sequence on any compact set `S` when
`0 < τ (k + 1) ω` and `A, μ, σ` are continuous on `S`. -/
theorem exists_isSafeBarrierDoseSequence [TopologicalSpace X] {S : Set X}
    (A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℕ → Ω → ℝ) (τ : ℕ → Ω → ℝ) (x₀ : X)
    (d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d))
    (hS : IsCompact S) (hτ : ∀ k ω, 0 < τ (k + 1) ω)
    (hA : ∀ k ω, ContinuousOn (fun x ↦ A k ω (x, d (k + 1) ω)) S)
    (hμ : ∀ k ω i, ContinuousOn (fun x ↦ μ i k ω (x, d (k + 1) ω)) S)
    (hσ : ∀ k ω i, ContinuousOn (fun x ↦ σ i k ω (x, d (k + 1) ω)) S) :
    ∃ xSeq, IsSafeBarrierDoseSequence S A μ σ β τ x₀ d xSeq :=
  ⟨safeBarrierDoseSeq S A μ σ β τ x₀ d,
    isSafeBarrierDoseSequence_safeBarrierDoseSeq A μ σ β τ x₀ d hS hτ hA hμ hσ⟩

/-- **Theorem 1 (set-membership form)**: under Assumption 1 (`IsWellCalibratedConstraintGP`),
nonnegative confidence parameters `0 ≤ β i (k + 1) ω`, a known safe baseline
`x₀ ∈ feasibleSet S f (d (k + 1) ω)`, and a safe barrier dose sequence `xSeq`, with probability at
least `1 - δ` every dose `xSeq (k + 1) ω` belongs to `feasibleSet S f (d (k + 1) ω)`. -/
theorem prob_forall_mem_feasibleSet_of_isWellCalibratedConstraintGP
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Set X}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℕ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {x₀ : X}
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {xSeq : ℕ → Ω → X} {δ : ℝ}
    (hcal : IsWellCalibratedConstraintGP P S f μ σ β d δ)
    (hβ : ∀ (k : ℕ) (ω : Ω) (i : Fin m), 0 ≤ β i (k + 1) ω)
    (hx₀ : ∀ (k : ℕ) (ω : Ω), x₀ ∈ feasibleSet S f (d (k + 1) ω))
    (hseq : IsSafeBarrierDoseSequence S A μ σ β τ x₀ d xSeq) :
    1 - δ ≤ P.real {ω | ∀ k : ℕ, xSeq (k + 1) ω ∈ feasibleSet S f (d (k + 1) ω)} := by
  refine hcal.trans (measureReal_mono (fun ω hω k ↦ ?_) (measure_ne_top P _))
  exact feasible_of_isSafeBarrierSelection (hx₀ k ω) (hβ k ω)
    (fun x hx i ↦ hω k x i hx) (hseq.2 k ω)

/-- **Theorem 1 (`arXiv:2210.16944v1`, Section 2)**: under Assumption 1, nonnegative confidence
parameters `0 ≤ β i (k + 1) ω`, a known safe fallback `x₀ ∈ feasibleSet S f (d (k + 1) ω)`, and a
safe barrier dose sequence `xSeq`, the administered doses satisfy
`0 ≤ f i (xSeq (k + 1) ω, d (k + 1) ω)` for all `k : ℕ` (all steps `k + 1 ≥ 1`) and all
`i : Fin m` with probability at least `1 - δ`. -/
theorem prob_forall_feasible_of_isWellCalibratedConstraintGP
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Set X}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℕ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {x₀ : X}
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {xSeq : ℕ → Ω → X} {δ : ℝ}
    (hcal : IsWellCalibratedConstraintGP P S f μ σ β d δ)
    (hβ : ∀ (k : ℕ) (ω : Ω) (i : Fin m), 0 ≤ β i (k + 1) ω)
    (hx₀ : ∀ (k : ℕ) (ω : Ω), x₀ ∈ feasibleSet S f (d (k + 1) ω))
    (hseq : IsSafeBarrierDoseSequence S A μ σ β τ x₀ d xSeq) :
    1 - δ ≤ P.real {ω | ∀ (k : ℕ) (i : Fin m), 0 ≤ f i (xSeq (k + 1) ω, d (k + 1) ω)} := by
  refine (prob_forall_mem_feasibleSet_of_isWellCalibratedConstraintGP hcal hβ hx₀ hseq).trans
    (measureReal_mono (fun ω hω k i ↦ (hω k).2 i) (measure_ne_top P _))

/-- **Theorem 1 (strict interior safety guarantee)**: under Assumption 1, with probability at least
`1 - δ`, at every step `k + 1 ≥ 1` where `strictRevealedSafeSet` is nonempty, every constraint
is strictly positive (`0 < f i (xSeq (k + 1) ω, d (k + 1) ω)`). -/
theorem prob_forall_constraint_pos_of_isWellCalibratedConstraintGP
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Set X}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℕ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {x₀ : X}
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)} {xSeq : ℕ → Ω → X} {δ : ℝ}
    (hcal : IsWellCalibratedConstraintGP P S f μ σ β d δ)
    (hβ : ∀ (k : ℕ) (ω : Ω) (i : Fin m), 0 ≤ β i (k + 1) ω)
    (hseq : IsSafeBarrierDoseSequence S A μ σ β τ x₀ d xSeq) :
    1 - δ ≤ P.real {ω | ∀ (k : ℕ),
      (strictRevealedSafeSet S (fun i ↦ μ i k ω) (fun i ↦ σ i k ω)
        (fun i ↦ β i (k + 1) ω) (d (k + 1) ω)).Nonempty →
      ∀ i : Fin m, 0 < f i (xSeq (k + 1) ω, d (k + 1) ω)} := by
  refine hcal.trans (measureReal_mono (fun ω hω k hne i ↦ ?_) (measure_ne_top P _))
  exact constraint_pos_of_isSafeBarrierSelection (hβ k ω)
    (fun x hx j ↦ hω k x j hx) hne (hseq.2 k ω) i

end SequentialSafeBO

/-! ### 3. RKHS GP verification of Assumption 1 (Chowdhury & Gopalan 2017, Theorem 2) -/

section RKHSSafeBO

private lemma measurable_matrix_det {Ω n : Type*} [Fintype n] [DecidableEq n]
    {m : MeasurableSpace Ω} {A : Ω → Matrix n n ℝ}
    (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) : Measurable[m] (fun ω ↦ (A ω).det) := by
  simp_rw [Matrix.det_apply]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i).const_smul _

private lemma measurable_matrix_inv_entry {Ω n : Type*} [Fintype n] [DecidableEq n]
    {m : MeasurableSpace Ω} {A : Ω → Matrix n n ℝ}
    (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) (i j : n) :
    Measurable[m] (fun ω ↦ (A ω)⁻¹ i j) := by
  simp_rw [show ∀ ω, (A ω)⁻¹ i j = (A ω).det⁻¹ * ((A ω).updateRow j (Pi.single i 1)).det from
    fun ω ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]]
  refine (measurable_matrix_det hA).inv.mul (measurable_matrix_det fun a b ↦ ?_)
  simp_rw [Matrix.updateRow_apply]
  by_cases ha : a = j
  · subst ha
    simp [measurable_const]
  · simp [ha, hA a b]

/-- **Verification of Assumption 1 via RKHS Gaussian process posteriors**: when each safety
constraint `f i` belongs to a scalar RKHS `H i` over `X × EuclideanSpace ℝ (Fin n_d)` with
kernel `K i` and RKHS norm `‖f i‖ ≤ B i`, sequential queries `(xSeq t ω, d t ω)` lie in
`S ×ˢ univ`, and observations `f i (xSeq t ω, d t ω) + ε i t ω` have conditionally
`R i`-sub-Gaussian noise, setting `β_i^{k+1} = gpConfidenceBeta (B i) (R i) (lam i)
(maxKernelInfoGain (K i) (lam i) (S ×ˢ univ) k) (δ / m)` satisfies `IsWellCalibratedConstraintGP`
with probability at least `1 - δ`. -/
theorem isWellCalibratedConstraintGP_of_rkhs_gpPosterior
    {X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {m n_d : ℕ} (hm : 0 < m)
    {S : Set X} {D : Set (EuclideanSpace ℝ (Fin n_d))}
    {xSeq : ℕ → Ω → X} {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)}
    (hx_meas : ∀ t, Measurable[ℱ t] (xSeq t))
    (hd_meas : ∀ t, Measurable[ℱ t] (d t))
    (hxS : ∀ t ω, xSeq t ω ∈ S)
    (hdD : ∀ t ω, d t ω ∈ D)
    (H : Fin m → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) (X × EuclideanSpace ℝ (Fin n_d)) ℝ]
    {K : Fin m → (X × EuclideanSpace ℝ (Fin n_d)) → (X × EuclideanSpace ℝ (Fin n_d)) → ℝ}
    (hK : ∀ i a b, RKHS.kernel (H i) a b 1 = K i a b)
    (hK_meas : ∀ i, Measurable (Function.uncurry (K i)))
    (hK_bdd : ∀ i, ∃ M, ∀ z ∈ S ×ˢ D, K i z z ≤ M)
    {f : ∀ i : Fin m, H i} {B R lam : Fin m → ℝ} {δ : ℝ}
    (hfB : ∀ i, ‖f i‖ ≤ B i) (hR : ∀ i, 0 < R i) (hlam : ∀ i, 0 < lam i)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin m → ℕ → Ω → ℝ}
    (hε_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (ε i t))
    (hε_int : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε i t ω)) P)
    (hε_mgf : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε i t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R i ^ 2 * ξ ^ 2 / 2)) :
    let Z_seq : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) :=
      fun _ t ω ↦ (xSeq t ω, d t ω)
    IsWellCalibratedConstraintGP P S (fun i z ↦ f i z)
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeMean (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
        (fun j ↦ f i (Z_seq i j.1 ω) + ε i j.1 ω) z)
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeStd (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω) z)
      (fun i k _ ↦ ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
        (ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) (k - 1)) (δ / m))
      d δ := by
  intro Z_seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδm_pos : 0 < δ / m := div_pos hδ0 hm_pos
  have hδm_le_one : δ / m ≤ 1 := (div_le_one hm_pos).mpr (hδ1.trans hm_ge_one)
  have hZ_meas : ∀ (i : Fin m) (t : ℕ), Measurable[ℱ t] (Z_seq i t) :=
    fun _ t ↦ (hx_meas t).prodMk (hd_meas t)
  let bad : Fin m → Set Ω := fun i ↦
    {ω | ∃ k : ℕ, 2 * R i ^ 2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m))) <
      ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
        (ProbabilityTheory.seqPrefix (ε i) k ω)}
  have hbad_meas : ∀ i : Fin m, MeasurableSet (bad i) := by
    intro i
    have hrew : bad i = ⋃ k : ℕ, {ω |
        2 * R i ^ 2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
          (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m))) <
        ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
          (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
          (ProbabilityTheory.seqPrefix (ε i) k ω)} := by
      ext ω
      simp [bad]
    rw [hrew]
    refine MeasurableSet.iUnion fun k ↦ measurableSet_lt ?_ ?_
    · simp only [ProbabilityTheory.kernelInfoGain_def, ProbabilityTheory.kernelSampleGram_def,
        ProbabilityTheory.seqPrefix_apply]
      refine measurable_const.mul ((measurable_const.mul (Real.measurable_log.comp ?_)).add
        measurable_const)
      exact measurable_matrix_det fun r s ↦ measurable_const.add (measurable_const.mul
        ((hK_meas i).comp (((hZ_meas i r.1).mono (ℱ.le _) le_rfl).prodMk
          ((hZ_meas i s.1).mono (ℱ.le _) le_rfl))))
    · simp only [ProbabilityTheory.kernelNoiseQuad_def, dotProduct, Matrix.mulVec,
        ProbabilityTheory.kernelSampleGram_def, ProbabilityTheory.seqPrefix_apply]
      have hMinv_meas (b c : Fin k) : Measurable (fun ω ↦
          (Matrix.of (fun r s : Fin k ↦ K i (Z_seq i r.1 ω) (Z_seq i s.1 ω)) +
            lam i • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ b c) :=
        measurable_matrix_inv_entry
          (A := fun ω ↦ Matrix.of (fun r s : Fin k ↦ K i (Z_seq i r.1 ω) (Z_seq i s.1 ω)) +
            lam i • (1 : Matrix (Fin k) (Fin k) ℝ))
          (fun r s ↦ ((hK_meas i).comp (((hZ_meas i r.1).mono (ℱ.le _) le_rfl).prodMk
            ((hZ_meas i s.1).mono (ℱ.le _) le_rfl))).add measurable_const) b c
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        ((hε_meas i a.1).measurable.mono (ℱ.le _) le_rfl).mul
          (Finset.measurable_sum Finset.univ fun b _ ↦
            ((hK_meas i).comp (((hZ_meas i a.1).mono (ℱ.le _) le_rfl).prodMk
              ((hZ_meas i b.1).mono (ℱ.le _) le_rfl))).mul
              (Finset.measurable_sum Finset.univ fun c _ ↦
                (hMinv_meas b c).mul ((hε_meas i c.1).measurable.mono (ℱ.le _) le_rfl)))
  have hbad_le : ∀ i : Fin m, P.real (bad i) ≤ δ / m := fun i ↦
    ProbabilityTheory.measureReal_exists_kernelNoiseQuad_gt_le
      (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hK i)).1 (hK_meas i) (hlam i) (hR i)
      hδm_pos (hZ_meas i) (hε_meas i) (hε_int i) (hε_mgf i)
  have hunion_le : P.real (⋃ i : Fin m, bad i) ≤ δ := by
    calc P.real (⋃ i : Fin m, bad i) ≤ ∑ i : Fin m, P.real (bad i) :=
          measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _i : Fin m, δ / m := Finset.sum_le_sum fun i _ ↦ hbad_le i
      _ = (m : ℝ) * (δ / m) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = δ := mul_div_cancel₀ δ hm_pos.ne'
  have hgood_ge : 1 - δ ≤ P.real (⋃ i : Fin m, bad i)ᶜ := by
    rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hbad_meas)]
    linarith
  rw [isWellCalibratedConstraintGP_def]
  refine hgood_ge.trans (measureReal_mono (fun ω hω k x i _ ↦ ?_) (measure_ne_top P _))
  have hnot_bad : ω ∉ bad i := fun hbi ↦ hω (Set.mem_iUnion.mpr ⟨i, hbi⟩)
  have hK_psd := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (hK i)).1
  have hB_nn : 0 ≤ B i := (norm_nonneg (f i)).trans (hfB i)
  have hquad_le : ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
      (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
      (ProbabilityTheory.seqPrefix (ε i) k ω) ≤
      2 * R i ^ 2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m))) := by
    by_contra hlt
    exact hnot_bad ⟨k, not_le.mp hlt⟩
  have hquad_div : ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
      (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
      (ProbabilityTheory.seqPrefix (ε i) k ω) / lam i ≤
      (R i / Real.sqrt (lam i)) ^ 2 * (2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m)))) := by
    rw [div_pow, Real.sq_sqrt (hlam i).le]
    exact (div_le_div_of_nonneg_right hquad_le (hlam i).le).trans_eq (by ring)
  have hsqrt_le : Real.sqrt (ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
      (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
      (ProbabilityTheory.seqPrefix (ε i) k ω) / lam i) ≤
      R i / Real.sqrt (lam i) * Real.sqrt (2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m)))) :=
    (Real.sqrt_le_sqrt hquad_div).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg (hR i).le (Real.sqrt_nonneg _))])
  have hγ_le : ProbabilityTheory.kernelInfoGain (K i) (lam i)
      (ProbabilityTheory.seqPrefix (Z_seq i) k ω) ≤
      ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) k :=
    ProbabilityTheory.kernelInfoGain_le_maxKernelInfoGain hK_psd (hlam i) (hK_bdd i)
      (ProbabilityTheory.seqPrefix (Z_seq i) k ω) fun j ↦ ⟨hxS j.1 ω, hdD j.1 ω⟩
  have hbeta_mono : ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
      (ProbabilityTheory.kernelInfoGain (K i) (lam i)
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω)) (δ / m) ≤
      ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
        (ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) k) (δ / m) := by
    rw [ProbabilityTheory.gpConfidenceBeta_def, ProbabilityTheory.gpConfidenceBeta_def]
    have h1 : 2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
          (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m))) ≤
        2 * (ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) k +
          Real.log (1 / (δ / m))) := by linarith
    have hbase : 0 ≤ B i + R i / Real.sqrt (lam i) * Real.sqrt
        (2 * (ProbabilityTheory.kernelInfoGain (K i) (lam i)
          (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m)))) :=
      add_nonneg hB_nn
        (mul_nonneg (div_nonneg (hR i).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    exact pow_le_pow_left₀ hbase
      (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1)
        (div_nonneg (hR i).le (Real.sqrt_nonneg _))) _) 2
  have hrad : ‖f i‖ + Real.sqrt (ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
      (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
      (ProbabilityTheory.seqPrefix (ε i) k ω) / lam i) ≤
      Real.sqrt (ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
        (ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) k) (δ / m)) := by
    calc ‖f i‖ + Real.sqrt (ProbabilityTheory.kernelNoiseQuad (K i) (lam i)
          (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
          (ProbabilityTheory.seqPrefix (ε i) k ω) / lam i)
        ≤ B i + R i / Real.sqrt (lam i) * Real.sqrt (2 * (ProbabilityTheory.kernelInfoGain (K i)
            (lam i) (ProbabilityTheory.seqPrefix (Z_seq i) k ω) + Real.log (1 / (δ / m)))) :=
          add_le_add (hfB i) hsqrt_le
      _ = Real.sqrt (ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
            (ProbabilityTheory.kernelInfoGain (K i) (lam i)
              (ProbabilityTheory.seqPrefix (Z_seq i) k ω)) (δ / m)) :=
          (ProbabilityTheory.sqrt_gpConfidenceBeta hB_nn (hR i).le (hlam i)
            (ProbabilityTheory.kernelInfoGain_nonneg hK_psd (hlam i) _) hδm_pos hδm_le_one).symm
      _ ≤ Real.sqrt (ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
            (ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) k) (δ / m)) :=
          Real.sqrt_le_sqrt hbeta_mono
  exact (ProbabilityTheory.abs_sub_kernelRidgeMean_le (hK i) (hlam i) (f i) _ _
    (x, d (k + 1) ω)).trans
    (mul_le_mul_of_nonneg_right hrad (ProbabilityTheory.kernelRidgeStd_nonneg _ _ _ _))

/-- **End-to-end RKHS safe Bayesian dose optimization theorem**: combining RKHS Gaussian process
posterior calibration with Theorem 1 guarantees that the sequential safe barrier dose policy
satisfies `0 ≤ f i (xSeq (k + 1) ω, d (k + 1) ω)` for all `k : ℕ` and all `i : Fin m` with
probability at least `1 - δ`. -/
theorem rkhs_safe_bayesian_opt_prob_ge
    {X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {m n_d : ℕ} (hm : 0 < m)
    {S : Set X} {D : Set (EuclideanSpace ℝ (Fin n_d))} {x₀ : X}
    {A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {τ : ℕ → Ω → ℝ}
    {xSeq : ℕ → Ω → X} {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)}
    (hx_meas : ∀ t, Measurable[ℱ t] (xSeq t))
    (hd_meas : ∀ t, Measurable[ℱ t] (d t))
    (hxS : ∀ t ω, xSeq t ω ∈ S)
    (hdD : ∀ t ω, d t ω ∈ D)
    (H : Fin m → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) (X × EuclideanSpace ℝ (Fin n_d)) ℝ]
    {K : Fin m → (X × EuclideanSpace ℝ (Fin n_d)) → (X × EuclideanSpace ℝ (Fin n_d)) → ℝ}
    (hK : ∀ i a b, RKHS.kernel (H i) a b 1 = K i a b)
    (hK_meas : ∀ i, Measurable (Function.uncurry (K i)))
    (hK_bdd : ∀ i, ∃ M, ∀ z ∈ S ×ˢ D, K i z z ≤ M)
    {f : ∀ i : Fin m, H i} {B R lam : Fin m → ℝ} {δ : ℝ}
    (hfB : ∀ i, ‖f i‖ ≤ B i) (hR : ∀ i, 0 < R i) (hlam : ∀ i, 0 < lam i)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin m → ℕ → Ω → ℝ}
    (hε_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (ε i t))
    (hε_int : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε i t ω)) P)
    (hε_mgf : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε i t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R i ^ 2 * ξ ^ 2 / 2))
    (hx₀ : ∀ (k : ℕ) (ω : Ω), x₀ ∈ feasibleSet S (fun i z ↦ f i z) (d (k + 1) ω))
    (hseq : IsSafeBarrierDoseSequence S A
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeMean (K i) (lam i)
        (ProbabilityTheory.seqPrefix (fun t ω' ↦ (xSeq t ω', d t ω')) k ω)
        (fun j ↦ f i (xSeq j.1 ω, d j.1 ω) + ε i j.1 ω) z)
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeStd (K i) (lam i)
        (ProbabilityTheory.seqPrefix (fun t ω' ↦ (xSeq t ω', d t ω')) k ω) z)
      (fun i k _ ↦ ProbabilityTheory.gpConfidenceBeta (B i) (R i) (lam i)
        (ProbabilityTheory.maxKernelInfoGain (K i) (lam i) (S ×ˢ D) (k - 1)) (δ / m))
      τ x₀ d xSeq) :
    1 - δ ≤ P.real {ω | ∀ (k : ℕ) (i : Fin m), 0 ≤ f i (xSeq (k + 1) ω, d (k + 1) ω)} :=
  prob_forall_feasible_of_isWellCalibratedConstraintGP
    (isWellCalibratedConstraintGP_of_rkhs_gpPosterior hm hx_meas hd_meas hxS hdD H hK hK_meas
      hK_bdd hfB hR hlam hδ0 hδ1 hε_meas hε_int hε_mgf)
    (fun _ _ _ ↦ ProbabilityTheory.gpConfidenceBeta_nonneg _ _ _ _ _) hx₀ hseq

/-- **Chowdhury and Gopalan (2017, Theorem 2) unit-regularized (`λ = 1`) verification of
Assumption 1**: using the slack confidence radius `gpSlackConfidenceBeta` at `λ = 1` satisfies
`IsWellCalibratedConstraintGP` with probability at least `1 - δ`. -/
theorem isWellCalibratedConstraintGP_of_chowdhuryGopalan
    {X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {m n_d : ℕ} (hm : 0 < m)
    {S : Set X} {D : Set (EuclideanSpace ℝ (Fin n_d))}
    {xSeq : ℕ → Ω → X} {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)}
    (hx_meas : ∀ t, Measurable[ℱ t] (xSeq t))
    (hd_meas : ∀ t, Measurable[ℱ t] (d t))
    (hxS : ∀ t ω, xSeq t ω ∈ S)
    (hdD : ∀ t ω, d t ω ∈ D)
    (H : Fin m → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) (X × EuclideanSpace ℝ (Fin n_d)) ℝ]
    {K : Fin m → (X × EuclideanSpace ℝ (Fin n_d)) → (X × EuclideanSpace ℝ (Fin n_d)) → ℝ}
    (hK : ∀ i a b, RKHS.kernel (H i) a b 1 = K i a b)
    (hK_meas : ∀ i, Measurable (Function.uncurry (K i)))
    (hK_bdd : ∀ i, ∃ M, ∀ z ∈ S ×ˢ D, K i z z ≤ M)
    {f : ∀ i : Fin m, H i} {B R : Fin m → ℝ} {δ : ℝ}
    (hfB : ∀ i, ‖f i‖ ≤ B i) (hR : ∀ i, 0 < R i)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin m → ℕ → Ω → ℝ}
    (hε_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (ε i t))
    (hε_int : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε i t ω)) P)
    (hε_mgf : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε i t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R i ^ 2 * ξ ^ 2 / 2)) :
    let Z_seq : Fin m → ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) :=
      fun _ t ω ↦ (xSeq t ω, d t ω)
    IsWellCalibratedConstraintGP P S (fun i z ↦ f i z)
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeMean (K i) 1
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω)
        (fun j ↦ f i (Z_seq i j.1 ω) + ε i j.1 ω) z)
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeStd (K i) 1
        (ProbabilityTheory.seqPrefix (Z_seq i) k ω) z)
      (fun i k _ ↦ ProbabilityTheory.gpSlackConfidenceBeta (B i) (R i)
        (ProbabilityTheory.maxKernelInfoGain (K i) 1 (S ×ˢ D) (k - 1)) (δ / m))
      d δ := by
  intro Z_seq
  have hbase := isWellCalibratedConstraintGP_of_rkhs_gpPosterior hm hx_meas hd_meas hxS hdD H hK
    hK_meas hK_bdd hfB hR (fun _ ↦ zero_lt_one) hδ0 hδ1 hε_meas hε_int hε_mgf
  rw [isWellCalibratedConstraintGP_def] at hbase ⊢
  refine hbase.trans (measureReal_mono (fun ω hω k x i hx ↦ ?_) (measure_ne_top P _))
  have hB_nn : 0 ≤ B i := (norm_nonneg (f i)).trans (hfB i)
  have hle := ProbabilityTheory.gpConfidenceBeta_one_le_gpSlackConfidenceBeta hB_nn (hR i).le
    (ProbabilityTheory.maxKernelInfoGain (K i) 1 (S ×ˢ D) k) (δ / m)
  exact (hω k x i hx).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle)
    (ProbabilityTheory.kernelRidgeStd_nonneg _ _ _ _))

/-- **End-to-end safe Bayesian dose optimization under the Chowdhury--Gopalan (`λ = 1`)
confidence schedule**: combining `isWellCalibratedConstraintGP_of_chowdhuryGopalan` with
Theorem 1 guarantees `0 ≤ f i (xSeq (k + 1) ω, d (k + 1) ω)` for all `k : ℕ` and `i : Fin m`
with probability at least `1 - δ`. -/
theorem rkhs_chowdhuryGopalan_safe_bayesian_opt_prob_ge
    {X Ω : Type*} [MeasurableSpace X] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {m n_d : ℕ} (hm : 0 < m)
    {S : Set X} {D : Set (EuclideanSpace ℝ (Fin n_d))} {x₀ : X}
    {A : ℕ → Ω → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {τ : ℕ → Ω → ℝ}
    {xSeq : ℕ → Ω → X} {d : ℕ → Ω → EuclideanSpace ℝ (Fin n_d)}
    (hx_meas : ∀ t, Measurable[ℱ t] (xSeq t))
    (hd_meas : ∀ t, Measurable[ℱ t] (d t))
    (hxS : ∀ t ω, xSeq t ω ∈ S)
    (hdD : ∀ t ω, d t ω ∈ D)
    (H : Fin m → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS ℝ (H i) (X × EuclideanSpace ℝ (Fin n_d)) ℝ]
    {K : Fin m → (X × EuclideanSpace ℝ (Fin n_d)) → (X × EuclideanSpace ℝ (Fin n_d)) → ℝ}
    (hK : ∀ i a b, RKHS.kernel (H i) a b 1 = K i a b)
    (hK_meas : ∀ i, Measurable (Function.uncurry (K i)))
    (hK_bdd : ∀ i, ∃ M, ∀ z ∈ S ×ˢ D, K i z z ≤ M)
    {f : ∀ i : Fin m, H i} {B R : Fin m → ℝ} {δ : ℝ}
    (hfB : ∀ i, ‖f i‖ ≤ B i) (hR : ∀ i, 0 < R i)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : Fin m → ℕ → Ω → ℝ}
    (hε_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (ε i t))
    (hε_int : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε i t ω)) P)
    (hε_mgf : ∀ (i : Fin m) (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε i t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R i ^ 2 * ξ ^ 2 / 2))
    (hx₀ : ∀ (k : ℕ) (ω : Ω), x₀ ∈ feasibleSet S (fun i z ↦ f i z) (d (k + 1) ω))
    (hseq : IsSafeBarrierDoseSequence S A
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeMean (K i) 1
        (ProbabilityTheory.seqPrefix (fun t ω' ↦ (xSeq t ω', d t ω')) k ω)
        (fun j ↦ f i (xSeq j.1 ω, d j.1 ω) + ε i j.1 ω) z)
      (fun i k ω z ↦ ProbabilityTheory.kernelRidgeStd (K i) 1
        (ProbabilityTheory.seqPrefix (fun t ω' ↦ (xSeq t ω', d t ω')) k ω) z)
      (fun i k _ ↦ ProbabilityTheory.gpSlackConfidenceBeta (B i) (R i)
        (ProbabilityTheory.maxKernelInfoGain (K i) 1 (S ×ˢ D) (k - 1)) (δ / m))
      τ x₀ d xSeq) :
    1 - δ ≤ P.real {ω | ∀ (k : ℕ) (i : Fin m), 0 ≤ f i (xSeq (k + 1) ω, d (k + 1) ω)} :=
  prob_forall_feasible_of_isWellCalibratedConstraintGP
    (isWellCalibratedConstraintGP_of_chowdhuryGopalan hm hx_meas hd_meas hxS hdD H hK hK_meas
      hK_bdd hfB hR hδ0 hδ1 hε_meas hε_int hε_mgf)
    (fun _ _ _ ↦ by
      rw [ProbabilityTheory.gpSlackConfidenceBeta_def]
      exact sq_nonneg _)
    hx₀ hseq

end RKHSSafeBO

/-! ### 4. Personalized bolus insulin dose guidance and joint non-vacuity witness -/

section BolusGuidanceApplication

/-- **Safe personalized bolus insulin dose guidance guarantee (`arXiv:2210.16944v1`, Section 3)**:
starting from zero bolus insulin `x₀ = 0` on `S = Set.Icc 0 xMax` and context domain `D`, when the
postprandial hypoglycemia safety margin `hypoglycemiaSafetyMargin bg t_m t_f` agrees on `S ×ˢ D`
with an element `f` of the RKHS of `K` with norm at most `B`, with probability at least `1 - δ`
every administered bolus dose `xSeq (k + 1) ω` avoids postprandial hypoglycemia
(`hypoThreshold ≤ bg (xSeq (k + 1) ω) (d (k + 1) ω) t` for all `t ∈ [t_m, t_f]`) and achieves
`timeBelowRangePct = 0`. -/
theorem bolus_safe_bayesian_opt_prob_ge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {xMax t_m t_f : ℝ} (hxMax : 0 ≤ xMax) (hlt : t_m < t_f)
    {D : Set (EuclideanSpace ℝ (Fin 1))}
    {bg : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    {A : ℕ → Ω → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ}
    {τ : ℕ → Ω → ℝ}
    {xSeq : ℕ → Ω → ℝ} {d : ℕ → Ω → EuclideanSpace ℝ (Fin 1)}
    (hbg_cont : ∀ x d', ContinuousOn (bg x d') (Set.Icc t_m t_f))
    (hbg_zero : ∀ k ω t, t ∈ Set.Icc t_m t_f → hypoThreshold ≤ bg 0 (d (k + 1) ω) t)
    (hx_meas : ∀ t, Measurable[ℱ t] (xSeq t))
    (hd_meas : ∀ t, Measurable[ℱ t] (d t))
    (hxS : ∀ t ω, xSeq t ω ∈ Set.Icc (0 : ℝ) xMax)
    (hdD : ∀ t ω, d t ω ∈ D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (ℝ × EuclideanSpace ℝ (Fin 1)) ℝ]
    {K : (ℝ × EuclideanSpace ℝ (Fin 1)) → (ℝ × EuclideanSpace ℝ (Fin 1)) → ℝ}
    (hK : ∀ a b, RKHS.kernel H a b 1 = K a b)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∃ M, ∀ z ∈ Set.Icc (0 : ℝ) xMax ×ˢ D, K z z ≤ M)
    {f : H} (hf_eq : ∀ z ∈ Set.Icc (0 : ℝ) xMax ×ˢ D, f z = hypoglycemiaSafetyMargin bg t_m t_f z)
    {B R lam δ : ℝ} (hfB : ‖f‖ ≤ B) (hR : 0 < R) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : ℕ → Ω → ℝ}
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_int : ∀ (ξ : ℝ) (t : ℕ), Integrable (fun ω ↦ Real.exp (ξ * ε t ω)) P)
    (hε_mgf : ∀ (ξ : ℝ) (t : ℕ),
      P[fun ω ↦ Real.exp (ξ * ε t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (R ^ 2 * ξ ^ 2 / 2))
    (hseq : IsSafeBarrierDoseSequence (Set.Icc (0 : ℝ) xMax) A
      (fun (_ : Fin 1) k ω z ↦ ProbabilityTheory.kernelRidgeMean K lam
        (ProbabilityTheory.seqPrefix (fun t ω' ↦ (xSeq t ω', d t ω')) k ω)
        (fun j ↦ f (xSeq j.1 ω, d j.1 ω) + ε j.1 ω) z)
      (fun (_ : Fin 1) k ω z ↦ ProbabilityTheory.kernelRidgeStd K lam
        (ProbabilityTheory.seqPrefix (fun t ω' ↦ (xSeq t ω', d t ω')) k ω) z)
      (fun (_ : Fin 1) k _ ↦ ProbabilityTheory.gpConfidenceBeta B R lam
        (ProbabilityTheory.maxKernelInfoGain K lam (Set.Icc (0 : ℝ) xMax ×ˢ D) (k - 1))
        (δ / (1 : ℕ)))
      τ 0 d xSeq) :
    1 - δ ≤ P.real {ω | ∀ (k : ℕ),
      (∀ t ∈ Set.Icc t_m t_f, hypoThreshold ≤ bg (xSeq (k + 1) ω) (d (k + 1) ω) t) ∧
      timeBelowRangePct (bg (xSeq (k + 1) ω) (d (k + 1) ω)) t_m t_f = 0} := by
  have hx₀ : ∀ (k : ℕ) (ω : Ω), (0 : ℝ) ∈
      feasibleSet (Set.Icc (0 : ℝ) xMax) (fun (_ : Fin 1) z ↦ f z) (d (k + 1) ω) := by
    intro k ω
    refine ⟨⟨le_rfl, hxMax⟩, fun _ ↦ ?_⟩
    change 0 ≤ f (0, d (k + 1) ω)
    rw [hf_eq _ ⟨⟨le_rfl, hxMax⟩, hdD (k + 1) ω⟩,
      nonneg_hypoglycemiaSafetyMargin_iff hlt.le (hbg_cont 0 (d (k + 1) ω))]
    intro t ht
    exact not_lt.mpr (hbg_zero k ω t ht)
  have hprob := rkhs_safe_bayesian_opt_prob_ge (m := 1) Nat.zero_lt_one (A := A) (τ := τ)
    hx_meas hd_meas hxS hdD
    (fun _ ↦ H) (fun _ ↦ hK) (fun _ ↦ hK_meas) (fun _ ↦ hK_bdd) (f := fun _ ↦ f)
    (B := fun _ ↦ B) (R := fun _ ↦ R) (lam := fun _ ↦ lam) (fun _ ↦ hfB) (fun _ ↦ hR)
    (fun _ ↦ hlam) hδ0 hδ1 (ε := fun _ ↦ ε) (fun _ ↦ hε_meas) (fun _ ↦ hε_int)
    (fun _ ↦ hε_mgf) hx₀ hseq
  refine hprob.trans (measureReal_mono (fun ω hω k ↦ ?_) (measure_ne_top P _))
  have hmarg : 0 ≤ hypoglycemiaSafetyMargin bg t_m t_f (xSeq (k + 1) ω, d (k + 1) ω) := by
    have hmem : (xSeq (k + 1) ω, d (k + 1) ω) ∈ Set.Icc (0 : ℝ) xMax ×ˢ D :=
      ⟨hxS (k + 1) ω, hdD (k + 1) ω⟩
    simpa [hf_eq _ hmem] using hω k 0
  have hno_hypo := (nonneg_hypoglycemiaSafetyMargin_iff hlt.le
    (hbg_cont (xSeq (k + 1) ω) (d (k + 1) ω))).mp hmarg
  refine ⟨fun t ht ↦ not_lt.mp (hno_hypo t ht),
    timeBelowRangePct_eq_zero_of_nonneg_hypoglycemiaSafetyMargin hlt
      (hbg_cont (xSeq (k + 1) ω) (d (k + 1) ω)) hmarg⟩

private noncomputable def bolusLinearKernelOp :
    Matrix (ℝ × EuclideanSpace ℝ (Fin 1)) (ℝ × EuclideanSpace ℝ (Fin 1)) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun z₁ z₂ ↦ (1 + z₁.1 * z₂.1 + z₁.2 0 * z₂.2 0) • ContinuousLinearMap.id ℝ ℝ

private lemma posSemidef_bolusLinearKernelOp : bolusLinearKernelOp.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel' (𝕜 := ℝ) (V := ℝ)]
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [bolusLinearKernelOp, mul_comm]
  · have hquad : (vv.sum fun a w ↦ vv.sum fun b w' ↦ ⟪bolusLinearKernelOp b a w, w'⟫_ℝ) =
        (vv.sum fun _ w ↦ w) ^ 2 + (vv.sum fun a w ↦ a.1 * w) ^ 2 +
          (vv.sum fun a w ↦ a.2 0 * w) ^ 2 := by
      simp only [bolusLinearKernelOp, Matrix.of_apply, smul_apply, ContinuousLinearMap.id_apply,
        RCLike.inner_apply, conj_trivial, sq, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by ring
    rw [RCLike.re_to_real, hquad]
    positivity

private noncomputable def bolusWitnessDoseRec
    (K : (ℝ × EuclideanSpace ℝ (Fin 1)) → (ℝ × EuclideanSpace ℝ (Fin 1)) → ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (B : ℝ)
    (d₀ : EuclideanSpace ℝ (Fin 1)) : (t : ℕ) → (Fin t → Bool) → ℝ
  | 0, _ => 0
  | k + 1, bs =>
    let zPrev : Fin k → ℝ × EuclideanSpace ℝ (Fin 1) := fun j ↦
      (bolusWitnessDoseRec K f B d₀ j.1
        (fun i : Fin j.1 ↦ bs (i.castLT (i.2.trans (Nat.lt_succ_of_lt j.2)))), d₀)
    let yPrev : Fin k → ℝ := fun j ↦ f (zPrev j) + (if bs j.castSucc then 1 else -1)
    selectSafeBarrierDose (Set.Icc (0 : ℝ) 10) (fun z ↦ -z.1)
      (fun (_ : Fin 1) z ↦ ProbabilityTheory.kernelRidgeMean K 1 zPrev yPrev z)
      (fun (_ : Fin 1) z ↦ ProbabilityTheory.kernelRidgeStd K 1 zPrev z)
      (fun (_ : Fin 1) ↦ ProbabilityTheory.gpConfidenceBeta B 1 1
        (ProbabilityTheory.maxKernelInfoGain K 1 (Set.Icc (0 : ℝ) 10 ×ˢ {d₀}) k)
        ((1 / 2) / (1 : ℕ)))
      1 0 d₀

private noncomputable def bolusWitnessKernel
    (z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + z₁.1 * z₂.1 + z₁.2 0 * z₂.2 0

private noncomputable def bolusWitnessContext : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (50 : ℝ))

private noncomputable def bolusWitnessMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)

private local instance instIsProbabilityMeasure_bolusWitnessMeasure :
    IsProbabilityMeasure bolusWitnessMeasure :=
  inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)))

private def bolusWitnessCoord (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω t

private noncomputable def bolusWitnessNoise (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if 0 ≤ bolusWitnessCoord (t + 1) ω then 1 else -1

private lemma stronglyMeasurable_bolusWitnessCoord (t : ℕ) :
    StronglyMeasurable (bolusWitnessCoord t) :=
  (measurable_pi_apply t).stronglyMeasurable

private lemma bolusWitnessNoise_law (t : ℕ) :
    bolusWitnessMeasure.map (bolusWitnessNoise t) = TauCeti.Probability.rademacherMeasure := by
  have hcomp : bolusWitnessNoise t =
      (fun r : ℝ ↦ if 0 ≤ r then (1 : ℝ) else -1) ∘ bolusWitnessCoord (t + 1) := rfl
  have hstep : Measurable fun r : ℝ ↦ if 0 ≤ r then (1 : ℝ) else -1 :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  rw [hcomp, ← Measure.map_map hstep (measurable_pi_apply (t + 1))]
  have heval : bolusWitnessMeasure.map (bolusWitnessCoord (t + 1)) =
      TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) (t + 1)
  rw [heval]
  have hae : (fun r : ℝ ↦ if 0 ≤ r then (1 : ℝ) else -1) =ᵐ[TauCeti.Probability.rademacherMeasure]
      id := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (by simp : TauCeti.Probability.rademacherMeasure.map id = _)] with r hr
    rcases hr with rfl | rfl
    · norm_num
    · norm_num
  rw [Measure.map_congr hae, Measure.map_id]

private lemma bolusWitnessNoise_properties (t : ℕ) :
    let ℱ := Filtration.natural bolusWitnessCoord stronglyMeasurable_bolusWitnessCoord
    StronglyMeasurable[ℱ (t + 1)] (bolusWitnessNoise t) ∧
      (∀ ξ : ℝ, Integrable (fun ω ↦ Real.exp (ξ * bolusWitnessNoise t ω)) bolusWitnessMeasure) ∧
      (∀ ξ : ℝ, bolusWitnessMeasure[fun ω ↦ Real.exp (ξ * bolusWitnessNoise t ω) | ℱ t]
        ≤ᵐ[bolusWitnessMeasure] fun _ ↦ Real.exp ((1 : ℝ) ^ 2 * ξ ^ 2 / 2)) := by
  dsimp only
  set ℱ := Filtration.natural bolusWitnessCoord stronglyMeasurable_bolusWitnessCoord
  have hstep : Measurable fun r : ℝ ↦ if 0 ≤ r then (1 : ℝ) else -1 :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hmeas : StronglyMeasurable[ℱ (t + 1)] (bolusWitnessNoise t) :=
    (hstep.comp (Filtration.stronglyAdapted_natural
      stronglyMeasurable_bolusWitnessCoord (t + 1)).measurable).stronglyMeasurable
  have hint : ∀ ξ : ℝ,
      Integrable (fun ω ↦ Real.exp (ξ * bolusWitnessNoise t ω)) bolusWitnessMeasure := by
    intro ξ
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (ξ * x))
        (bolusWitnessMeasure.map (bolusWitnessNoise t)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    refine (integrable_map_measure hsm ((hmeas.mono (ℱ.le (t + 1))).aemeasurable)).mp ?_
    rw [bolusWitnessNoise_law t]
    exact TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure ξ
  refine ⟨hmeas, hint, fun ξ ↦ ?_⟩
  have hindep : iIndepFun bolusWitnessCoord bolusWitnessMeasure :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hcomp_ind :
      Indep (MeasurableSpace.comap (bolusWitnessCoord (t + 1)) inferInstance)
        (ℱ t) bolusWitnessMeasure :=
    ProbabilityTheory.iIndepFun.indep_comap_natural_of_lt
      stronglyMeasurable_bolusWitnessCoord hindep (Nat.lt_succ_self t)
  have hsm :
      StronglyMeasurable[MeasurableSpace.comap (bolusWitnessCoord (t + 1)) inferInstance]
        (fun ω ↦ Real.exp (ξ * bolusWitnessNoise t ω)) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hstep.comp
        (comap_measurable (bolusWitnessCoord (t + 1)))))).stronglyMeasurable
  have hcond := condExp_indep_eq (measurable_pi_apply (t + 1)).comap_le (ℱ.le t) hsm hcomp_ind
  have hsubg : HasSubgaussianMGF (id : ℝ → ℝ) 1 TauCeti.Probability.rademacherMeasure := by
    have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (by simp : TauCeti.Probability.rademacherMeasure.map id = _)] with x hx
      rcases hx with rfl | rfl
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩
    have h0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero aemeasurable_id hae
      TauCeti.Probability.integral_id_rademacherMeasure
    convert h0 using 2
    ext
    norm_num
  have hint_eq : ∫ ω, Real.exp (ξ * bolusWitnessNoise t ω) ∂bolusWitnessMeasure =
      mgf id TauCeti.Probability.rademacherMeasure ξ := by
    rw [mgf, ← bolusWitnessNoise_law t,
      integral_map ((hmeas.mono (ℱ.le (t + 1))).aemeasurable) (by fun_prop)]
    rfl
  filter_upwards [hcond] with ω hω
  rw [hω, hint_eq]
  simpa using hsubg.mgf_le ξ

private noncomputable def bolusWitnessContextSeq :
    ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ ↦ bolusWitnessContext

private noncomputable def bolusWitnessDoseSeq
    (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (B : ℝ) (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  bolusWitnessDoseRec bolusWitnessKernel f B bolusWitnessContext t
    (fun j : Fin t ↦ decide (0 ≤ bolusWitnessCoord (j.1 + 1) ω))

private lemma isSafeBarrierDoseSequence_bolusWitness
    (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (B : ℝ) :
    IsSafeBarrierDoseSequence (Set.Icc (0 : ℝ) 10) (fun _ _ z ↦ -z.1)
        (fun (_ : Fin 1) k ω z ↦ ProbabilityTheory.kernelRidgeMean bolusWitnessKernel 1
          (ProbabilityTheory.seqPrefix
            (fun s ω' ↦ (bolusWitnessDoseSeq f B s ω', bolusWitnessContextSeq s ω')) k ω)
          (fun j ↦
            f (bolusWitnessDoseSeq f B j.1 ω, bolusWitnessContextSeq j.1 ω) +
              bolusWitnessNoise j.1 ω) z)
        (fun (_ : Fin 1) k ω z ↦ ProbabilityTheory.kernelRidgeStd bolusWitnessKernel 1
          (ProbabilityTheory.seqPrefix
            (fun s ω' ↦ (bolusWitnessDoseSeq f B s ω', bolusWitnessContextSeq s ω')) k ω) z)
        (fun (_ : Fin 1) k _ ↦ ProbabilityTheory.gpConfidenceBeta B 1 1
          (ProbabilityTheory.maxKernelInfoGain bolusWitnessKernel 1
            (Set.Icc (0 : ℝ) 10 ×ˢ {bolusWitnessContext}) (k - 1)) ((1 / 2) / (1 : ℕ)))
        (fun _ _ ↦ 1) 0 bolusWitnessContextSeq (bolusWitnessDoseSeq f B) ∧
      (∀ t ω, bolusWitnessDoseSeq f B t ω ∈ Set.Icc (0 : ℝ) 10) := by
  let A : ℕ → (ℕ → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ z ↦ -z.1
  let τ : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 1
  let μFn : Fin 1 → ℕ → (ℕ → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun (_ : Fin 1) k ω z ↦ ProbabilityTheory.kernelRidgeMean bolusWitnessKernel 1
      (ProbabilityTheory.seqPrefix
        (fun s ω' ↦ (bolusWitnessDoseSeq f B s ω', bolusWitnessContextSeq s ω')) k ω)
      (fun j ↦
        f (bolusWitnessDoseSeq f B j.1 ω, bolusWitnessContextSeq j.1 ω) +
          bolusWitnessNoise j.1 ω) z
  let σFn : Fin 1 → ℕ → (ℕ → ℝ) → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun (_ : Fin 1) k ω z ↦ ProbabilityTheory.kernelRidgeStd bolusWitnessKernel 1
      (ProbabilityTheory.seqPrefix
        (fun s ω' ↦ (bolusWitnessDoseSeq f B s ω', bolusWitnessContextSeq s ω')) k ω) z
  let βFn : Fin 1 → ℕ → (ℕ → ℝ) → ℝ :=
    fun (_ : Fin 1) k _ ↦ ProbabilityTheory.gpConfidenceBeta B 1 1
      (ProbabilityTheory.maxKernelInfoGain bolusWitnessKernel 1
        (Set.Icc (0 : ℝ) 10 ×ˢ {bolusWitnessContext}) (k - 1)) ((1 / 2) / (1 : ℕ))
  have hx_eq_safe : ∀ (t : ℕ) (ω : ℕ → ℝ),
      bolusWitnessDoseSeq f B t ω =
        safeBarrierDoseSeq (Set.Icc (0 : ℝ) 10) A μFn σFn βFn τ 0 bolusWitnessContextSeq t ω := by
    intro t ω
    cases t with
    | zero => simp [bolusWitnessDoseSeq, bolusWitnessDoseRec]
    | succ k =>
      simp only [bolusWitnessDoseSeq, bolusWitnessDoseRec, safeBarrierDoseSeq_succ,
        bolusWitnessContextSeq, A, τ, μFn, σFn, βFn]
      refine congr_arg₂ (fun μ' σ' ↦ selectSafeBarrierDose (Set.Icc (0 : ℝ) 10)
        (fun z ↦ -z.1) μ' σ'
        (fun (_ : Fin 1) ↦ ProbabilityTheory.gpConfidenceBeta B 1 1
          (ProbabilityTheory.maxKernelInfoGain bolusWitnessKernel 1
            (Set.Icc (0 : ℝ) 10 ×ˢ {bolusWitnessContext}) k) ((1 / 2) / (1 : ℕ)))
        1 0 bolusWitnessContext) ?_ rfl
      ext _ z
      refine congr_arg (fun obs ↦ ProbabilityTheory.kernelRidgeMean bolusWitnessKernel 1
        (ProbabilityTheory.seqPrefix (fun s ω'' ↦
          (bolusWitnessDoseRec bolusWitnessKernel f B bolusWitnessContext s
            (fun j ↦ decide (0 ≤ bolusWitnessCoord (j.1 + 1) ω'')),
            bolusWitnessContext)) k ω) obs z) ?_
      funext j
      dsimp only [bolusWitnessNoise]
      by_cases h : 0 ≤ bolusWitnessCoord (j.1 + 1) ω
      · simp [h]
      · simp [h]
  have hK_diag_cont :
      Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ bolusWitnessKernel z z) := by
    dsimp only [bolusWitnessKernel]
    fun_prop
  have hK_cross_cont (z₀ : ℝ × EuclideanSpace ℝ (Fin 1)) :
      Continuous (fun z ↦ bolusWitnessKernel z₀ z) := by
    dsimp only [bolusWitnessKernel]
    fun_prop
  have hbase := isSafeBarrierDoseSequence_safeBarrierDoseSeq (S := Set.Icc (0 : ℝ) 10) A
    μFn σFn βFn τ 0 bolusWitnessContextSeq isCompact_Icc
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ by
      dsimp only [A]
      fun_prop)
    (fun _ _ (_ : Fin 1) ↦
      (ProbabilityTheory.continuous_kernelRidgeMean bolusWitnessKernel 1 _ _
        fun _ ↦ hK_cross_cont _).continuousOn.comp
        ((continuous_id.prodMk continuous_const).continuousOn (s := Set.Icc (0 : ℝ) 10))
        (Set.mapsTo_univ _ _))
    (fun _ _ (_ : Fin 1) ↦
      (ProbabilityTheory.continuous_kernelRidgeStd bolusWitnessKernel 1 _ hK_diag_cont
        fun _ ↦ hK_cross_cont _).continuousOn.comp
        ((continuous_id.prodMk continuous_const).continuousOn (s := Set.Icc (0 : ℝ) 10))
        (Set.mapsTo_univ _ _))
  have hseq : IsSafeBarrierDoseSequence (Set.Icc (0 : ℝ) 10) A μFn σFn βFn τ 0
      bolusWitnessContextSeq (bolusWitnessDoseSeq f B) := by
    refine ⟨fun ω ↦ (hx_eq_safe 0 ω).trans (hbase.1 ω), fun k ω ↦ ?_⟩
    rw [hx_eq_safe (k + 1) ω]
    exact hbase.2 k ω
  refine ⟨hseq, fun t ω ↦ ?_⟩
  cases t with
  | zero => simp [bolusWitnessDoseSeq, bolusWitnessDoseRec]
  | succ k =>
    have hsel := hseq.2 k ω
    rcases Set.eq_empty_or_nonempty (strictRevealedSafeSet (Set.Icc (0 : ℝ) 10)
        (fun i ↦ μFn i k ω) (fun i ↦ σFn i k ω) (fun i ↦ βFn i (k + 1) ω)
        (bolusWitnessContextSeq (k + 1) ω)) with hemp | hne
    · rw [hsel.2 hemp]
      norm_num
    · exact strictRevealedSafeSet_subset (hsel.1 hne).1

private lemma exists_bolusWitness_rkhs_target :
    let : Fact bolusLinearKernelOp.PosSemidef := ⟨posSemidef_bolusLinearKernelOp⟩
    let H := RKHS.OfKernel bolusLinearKernelOp
    ∃ (f : H) (B : ℝ), ‖f‖ ≤ B ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 10 ×ˢ ({bolusWitnessContext} : Set _),
        f z = hypoglycemiaSafetyMargin
          (bolusPostprandialProfile 110 1 10 postprandialTentPulse) 0 4 z := by
  let : Fact bolusLinearKernelOp.PosSemidef := ⟨posSemidef_bolusLinearKernelOp⟩
  let H := RKHS.OfKernel bolusLinearKernelOp
  have hK (a b : ℝ × EuclideanSpace ℝ (Fin 1)) :
      RKHS.kernel H a b 1 = bolusWitnessKernel a b := by
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [bolusLinearKernelOp, bolusWitnessKernel]
  let bg := bolusPostprandialProfile 110 1 10 postprandialTentPulse
  let e0 : EuclideanSpace ℝ (Fin 1) := 0
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let f : H := (49 : ℝ) • RKHS.kerFun H (0, e0) 1 - (10 : ℝ) • RKHS.kerFun H (1, e0) 1 +
    (1 : ℝ) • RKHS.kerFun H (0, e1) 1
  have hpk : ∃ t_pk ∈ Set.Icc (0 : ℝ) 4, postprandialTentPulse t_pk = 1 :=
    ⟨2, by norm_num, by norm_num [postprandialTentPulse_def]⟩
  have hpulse_le : ∀ t ∈ Set.Icc (0 : ℝ) 4, postprandialTentPulse t ≤ 1 := fun t _ ↦ by
    rw [postprandialTentPulse_def]
    exact max_le (by norm_num) (by linarith [abs_nonneg (t - 2)])
  refine ⟨f, ‖f‖, le_rfl, fun z hz ↦ ?_⟩
  have hval : f z = 40 + z.2 0 - 10 * z.1 := by
    dsimp only [f]
    rw [RKHS.coe_add, Pi.add_apply, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, RKHS.coe_smul,
      RKHS.coe_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, RKHS.kerFun_apply, RKHS.kerFun_apply, RKHS.kerFun_apply, hK, hK, hK]
    simp [bolusWitnessKernel, e0, e1]
    ring
  rw [hval, hypoglycemiaSafetyMargin_bolusPostprandialProfile (by norm_num) hz.1.1 hpulse_le hpk,
    bolusNadirMargin_def, hypoThreshold_def]
  ring

private lemma measurable_bolusWitnessKernel :
    Measurable (Function.uncurry bolusWitnessKernel) := by
  have hcont : Continuous
      (fun p : (ℝ × EuclideanSpace ℝ (Fin 1)) × (ℝ × EuclideanSpace ℝ (Fin 1)) ↦
        bolusWitnessKernel p.1 p.2) := by
    dsimp only [bolusWitnessKernel]
    fun_prop
  exact hcont.measurable

private lemma bolusWitnessKernel_bdd :
    ∃ M, ∀ z ∈ Set.Icc (0 : ℝ) 10 ×ˢ ({bolusWitnessContext} : Set _),
      bolusWitnessKernel z z ≤ M :=
  ⟨2601, fun z hz ↦ by
    rcases hz with ⟨⟨hz0, hz10⟩, hzd⟩
    rw [Set.mem_singleton_iff] at hzd
    have hd0_val : bolusWitnessContext 0 = 50 := rfl
    dsimp only [bolusWitnessKernel]
    rw [hzd, hd0_val]
    nlinarith⟩

private lemma continuousOn_bolusWitness_bg
    (x : ℝ) (d' : EuclideanSpace ℝ (Fin 1)) :
    ContinuousOn (bolusPostprandialProfile 110 1 10 postprandialTentPulse x d') (Set.Icc 0 4) := by
  refine continuousOn_bolusPostprandialProfile ?_ x d'
  rw [show postprandialTentPulse = fun t ↦ max 0 (1 - |t - 2| / 2) from
    funext postprandialTentPulse_def]
  fun_prop

private lemma bolusWitness_bg_zero_safe (k : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    hypoThreshold ≤
      bolusPostprandialProfile 110 1 10 postprandialTentPulse 0
        (bolusWitnessContextSeq (k + 1) ω) t := by
  have hd0_nn : (0 : ℝ) ≤ bolusWitnessContextSeq (k + 1) ω 0 := by
    change (0 : ℝ) ≤ 50
    norm_num
  have hnot := not_isHypoglycemia_bolusPostprandialProfile_zero (bgBase := 110) (mealGain := 1)
    (insSens := 10) (insPulse := postprandialTentPulse)
    (d := bolusWitnessContextSeq (k + 1) ω)
    (by norm_num [hypoThreshold_def]) zero_le_one hd0_nn t
  exact not_lt.mp ((isHypoglycemia_iff _).not.mp hnot)

private lemma bolusWitness_prob_ge
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (ℝ × EuclideanSpace ℝ (Fin 1)) ℝ]
    (hK : ∀ a b : ℝ × EuclideanSpace ℝ (Fin 1), RKHS.kernel H a b 1 = bolusWitnessKernel a b)
    (f : H) (B : ℝ) (hfB : ‖f‖ ≤ B)
    (hf_eq : ∀ z ∈ Set.Icc (0 : ℝ) 10 ×ˢ ({bolusWitnessContext} : Set _),
      f z = hypoglycemiaSafetyMargin
        (bolusPostprandialProfile 110 1 10 postprandialTentPulse) 0 4 z) :
    (∀ t ω, bolusWitnessDoseSeq (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B t ω ∈
        Set.Icc (0 : ℝ) 10) ∧
      1 - (1 / 2 : ℝ) ≤ bolusWitnessMeasure.real
        {ω | ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 4 →
          hypoThreshold ≤ bolusPostprandialProfile 110 1 10 postprandialTentPulse
            (bolusWitnessDoseSeq (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B (k + 1) ω)
            (bolusWitnessContextSeq (k + 1) ω) t} := by
  let ℱ := Filtration.natural bolusWitnessCoord stronglyMeasurable_bolusWitnessCoord
  have hx_meas :
      ∀ t, Measurable[ℱ t] (bolusWitnessDoseSeq (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B t) := by
    intro t
    have hproj : Measurable[ℱ t]
        (fun (ω : ℕ → ℝ) (j : Fin t) ↦ decide (0 ≤ bolusWitnessCoord (j.1 + 1) ω)) := by
      refine @Measurable.of_eval (ℕ → ℝ) (Fin t) (fun _ ↦ Bool) (ℱ t) (fun _ ↦ inferInstance) _
        fun j ↦ ?_
      have hcoord_j : Measurable[ℱ t] (bolusWitnessCoord (j.1 + 1)) :=
        ((Filtration.stronglyAdapted_natural
          stronglyMeasurable_bolusWitnessCoord (j.1 + 1)).measurable).mono
          (ℱ.mono (Nat.succ_le_of_lt j.2)) le_rfl
      have hite : Measurable[ℱ t]
          (fun ω : ℕ → ℝ ↦ if 0 ≤ bolusWitnessCoord (j.1 + 1) ω then true else false) :=
        Measurable.ite (measurableSet_Ici.preimage hcoord_j) measurable_const measurable_const
      convert hite using 1
      ext ω
      by_cases h : 0 ≤ bolusWitnessCoord (j.1 + 1) ω
      · simp [h]
      · simp [h]
    exact (measurable_of_finite
      (bolusWitnessDoseRec bolusWitnessKernel
        (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B bolusWitnessContext t)).comp hproj
  rcases isSafeBarrierDoseSequence_bolusWitness (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B with
    ⟨hseq, hxS⟩
  have hbolus := bolus_safe_bayesian_opt_prob_ge
    (A := fun _ _ z ↦ -z.1) (τ := fun _ _ ↦ 1)
    (xSeq := bolusWitnessDoseSeq (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B)
    (d := bolusWitnessContextSeq) (K := bolusWitnessKernel) (f := f) (ε := bolusWitnessNoise)
    (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) < 4) (D := {bolusWitnessContext}) continuousOn_bolusWitness_bg
    (fun k ω t _ ↦ bolusWitness_bg_zero_safe k ω t) hx_meas
    (fun _ ↦ measurable_const) hxS (fun _ _ ↦ Set.mem_singleton _) H hK
    measurable_bolusWitnessKernel bolusWitnessKernel_bdd hf_eq
    (B := B) (R := 1) (lam := 1) (δ := 1 / 2) hfB zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) (fun t ↦ (bolusWitnessNoise_properties t).1)
    (fun ξ t ↦ (bolusWitnessNoise_properties t).2.1 ξ)
    (fun ξ t ↦ (bolusWitnessNoise_properties t).2.2 ξ) hseq
  refine ⟨hxS, ?_⟩
  exact hbolus.trans
    (measureReal_mono (fun ω hω k t ht ↦ (hω k).1 t ht) (measure_ne_top bolusWitnessMeasure _))

/-- **Joint non-vacuity witness for personalized safe Bayesian bolus optimization**:
on `S = Set.Icc (0 : ℝ) 10`, postprandial horizon `[0, 4]`, clinical bolus glucose profile
`bg := bolusPostprandialProfile 110 1 10 postprandialTentPulse`, meal context `d_t = 50` g CHO,
and an infinite-product Rademacher noise probability space, the affine safety margin
`hypoglycemiaSafetyMargin bg 0 4 z = 40 + z.2 0 - 10 * z.1` lies in the RKHS of
`K(z₁, z₂) = 1 + z₁.1 * z₂.1 + z₁.2 0 * z₂.2 0`, `safeBarrierDoseSeq` yields a genuine
`IsSafeBarrierDoseSequence` in `S`, and with probability at least `1 / 2` every administered
bolus dose avoids hypoglycemia (`70 ≤ bg (xSeq (k + 1) ω) (d (k + 1) ω) t`) for all `k : ℕ`. -/
theorem exists_safe_bayesian_opt_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (xSeq : ℕ → Ω → ℝ) (d : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ t ω, xSeq t ω ∈ Set.Icc (0 : ℝ) 10) ∧
      (∀ t ω, d t ω 0 = 50) ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω | ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 4 →
        hypoThreshold ≤ bolusPostprandialProfile 110 1 10 postprandialTentPulse
          (xSeq (k + 1) ω) (d (k + 1) ω) t} := by
  let : Fact bolusLinearKernelOp.PosSemidef := ⟨posSemidef_bolusLinearKernelOp⟩
  let H := RKHS.OfKernel bolusLinearKernelOp
  have hK (a b : ℝ × EuclideanSpace ℝ (Fin 1)) :
      RKHS.kernel H a b 1 = bolusWitnessKernel a b := by
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [bolusLinearKernelOp, bolusWitnessKernel]
  rcases exists_bolusWitness_rkhs_target with ⟨f, B, hfB, hf_eq⟩
  rcases bolusWitness_prob_ge H hK f B hfB hf_eq with ⟨hxS, hprob⟩
  exact ⟨ℕ → ℝ, inferInstance,
    Filtration.natural bolusWitnessCoord stronglyMeasurable_bolusWitnessCoord,
    bolusWitnessMeasure, inferInstance,
    bolusWitnessDoseSeq (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) B,
    bolusWitnessContextSeq, hxS, fun _ _ ↦ rfl, hprob⟩

end BolusGuidanceApplication

end Papers.arxiv_2210_16944
