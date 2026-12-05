module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudarshan Adiga, Ravi Tandon, "Unsupervised
   Change Detection using DRE-CUSUM", arXiv:2201.11678 (v1), https://arxiv.org/abs/2201.11678.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11678.Mixture
public import Mathlib.Probability.Independence.Basic

/-!
# Change-Point Processes, CUSUM Statistics, and Accuracy Definitions

This module defines the single-change-point discrete-time stochastic process model, conventional
CUSUM and maximum-likelihood suffix statistics, the DR-CUSUM and plug-in DRE-CUSUM statistics and
their canonical measurable finite-horizon maximizers, and the $(\alpha, \beta)$-accuracy predicate.

## Main declarations

* `Papers.arxiv_2201_11678.argmaxSeq`, `Papers.arxiv_2201_11678.argmaxIcc`: smallest-index
  maximizer over $\{1, \dots, n\}$ and its measurability.
* `Papers.arxiv_2201_11678.cusumStat`, `Papers.arxiv_2201_11678.mlLogLikelihoodSum`:
  conventional CUSUM statistic and maximum-likelihood suffix log-likelihood ratio sum.
* `Papers.arxiv_2201_11678.drCusumStat`, `Papers.arxiv_2201_11678.drCusumPreStat`:
  density-ratio CUSUM cumulative sum $S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)$ over
  $\{1, \dots, t\}$ and its pre-index counterpart over $\{1, \dots, t - 1\}$.
* `Papers.arxiv_2201_11678.drCusumEstimator`, `Papers.arxiv_2201_11678.IsDRCusumMaximizer`:
  canonical measurable maximizer on $\{1, \dots, n\}$ and the general maximizer predicate for
  $\hat{T}_{\mathrm{DR-CUSUM}}$.
* `Papers.arxiv_2201_11678.dreCusumStat`, `Papers.arxiv_2201_11678.dreCusumEstimator`,
  `Papers.arxiv_2201_11678.IsDRECusumMaximizer`: plug-in density-ratio estimator CUSUM statistic
  and change-point estimator.
* `Papers.arxiv_2201_11678.IsAlphaBetaAccurate`: $(\alpha, \beta)$-accuracy predicate.
* `Papers.arxiv_2201_11678.HasSingleChangePoint`: mutually independent time series
  $X_1, \dots, X_n$ with pre-change law $P_1$ on $\{1, \dots, T^* - 1\}$ and post-change law $P_2$
  on $\{T^*, \dots, n\}$.

## Source correspondence

* Source: `arXiv:2201.11678v1` (`main.tex`).
* Conventional CUSUM & ML formulation: `main.tex:79-86`, `eq: max-likelihood` (`main.tex:146-149`).
* Single change-point problem formulation & DR-CUSUM statistic: `main.tex:140-160`.
* DR-CUSUM estimator (`drCusumEstimator`, `IsDRCusumMaximizer`): `eq: meta-algorithm`
  (`main.tex:251-254`).
* Definition 2 (`IsAlphaBetaAccurate`): `main.tex:256-261`.
* DRE-CUSUM statistic and estimator (`dreCusumStat`, `dreCusumEstimator`):
  `eq: DRE-CUSUM-dre` (`main.tex:301-304`) and `eq: DRE-CUSUM-estimate` (`main.tex:307-310`).
-/

public section

namespace Papers.arxiv_2201_11678

open MeasureTheory InformationTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section PointwiseArgmax

variable {Ω : Type*}

/-- Smallest-index maximizer of a real sequence $g : \mathbb{N} \to \mathbb{R}$ over
$\{1, \dots, n\}$ (defaulting to $0$ when $n = 0$). -/
noncomputable def argmaxSeq (g : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
      if g (argmaxSeq g (k + 1)) < g (k + 2) then k + 2 else argmaxSeq g (k + 1)

/-- Pointwise smallest-index maximizer of a family $f : \mathbb{N} \to \Omega \to \mathbb{R}$ over
$\{1, \dots, n\}$. -/
noncomputable def argmaxIcc (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  argmaxSeq (fun t ↦ f t ω) n

lemma argmaxIcc_def (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    argmaxIcc f n ω = argmaxSeq (fun t ↦ f t ω) n := by
  rfl

lemma argmaxSeq_mem_Icc (g : ℕ → ℝ) :
    ∀ {n : ℕ}, 1 ≤ n → argmaxSeq g n ∈ Finset.Icc 1 n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [argmaxSeq]
  | k + 2, _ => by
      have ih := Finset.mem_Icc.mp (argmaxSeq_mem_Icc g (Nat.succ_pos k))
      have ih1 : 1 ≤ argmaxSeq g (k + 1) := ih.1
      have ih2 : argmaxSeq g (k + 1) ≤ k + 1 := ih.2
      simp only [argmaxSeq]
      split_ifs <;> simp only [Finset.mem_Icc] <;> omega

lemma le_argmaxSeq (g : ℕ → ℝ) :
    ∀ {n t : ℕ}, t ∈ Finset.Icc 1 n → g t ≤ g (argmaxSeq g n)
  | 0, t, ht => by simp at ht
  | 1, t, ht => by
      have ht1 : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
      subst ht1; simp [argmaxSeq]
  | k + 2, t, ht => by
      simp only [Finset.mem_Icc] at ht
      simp only [argmaxSeq]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · split_ifs with h
        · exact le_rfl
        · exact le_of_not_gt h
      · have hmem : t ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨ht.1, by omega⟩
        have ih := le_argmaxSeq g hmem
        split_ifs with h
        · exact ih.trans h.le
        · exact ih

theorem argmaxIcc_mem_Icc (f : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    argmaxIcc f n ω ∈ Finset.Icc 1 n :=
  argmaxSeq_mem_Icc (fun t ↦ f t ω) hn

theorem le_argmaxIcc (f : ℕ → Ω → ℝ) {n t : ℕ} (ht : t ∈ Finset.Icc 1 n) (ω : Ω) :
    f t ω ≤ f (argmaxIcc f n ω) ω :=
  le_argmaxSeq (fun t ↦ f t ω) ht

end PointwiseArgmax

section PointwiseCusumStats

variable {Ω α : Type*} [MeasurableSpace α]

/-- Conventional oracle cumulative sum statistic
$S_k = \sum_{t = 1}^{k} \log \frac{dP_2}{dP_1}(X_t)$ when $P_1$ and $P_2$ are known. -/
noncomputable def cusumStat (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Icc 1 k, llr P₂ P₁ (X t ω)

lemma cusumStat_def (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) :
    cusumStat P₁ P₂ X k ω = ∑ t ∈ Finset.Icc 1 k, llr P₂ P₁ (X t ω) := by
  rfl

@[simp]
lemma cusumStat_apply (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) :
    cusumStat P₁ P₂ X k ω = ∑ t ∈ Finset.Icc 1 k, llr P₂ P₁ (X t ω) := by
  rfl

/-- Suffix log-likelihood ratio sum $\sum_{i = t}^{n} \log \frac{dP_2}{dP_1}(X_i)$ maximized by the
oracle maximum-likelihood change-point estimator $\hat{T}_{\mathrm{ML}}$. -/
noncomputable def mlLogLikelihoodSum (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc t n, llr P₂ P₁ (X i ω)

lemma mlLogLikelihoodSum_def (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n t : ℕ) (ω : Ω) :
    mlLogLikelihoodSum P₁ P₂ X n t ω = ∑ i ∈ Finset.Icc t n, llr P₂ P₁ (X i ω) := by
  rfl

@[simp]
lemma mlLogLikelihoodSum_apply (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n t : ℕ) (ω : Ω) :
    mlLogLikelihoodSum P₁ P₂ X n t ω = ∑ i ∈ Finset.Icc t n, llr P₂ P₁ (X i ω) := by
  rfl

/-- Density-ratio CUSUM statistic
$S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t) = \sum_{j = 1}^{t} \log
\frac{dP_{\mathrm{left}}}{dP_{\mathrm{right}}}(X_j)$. -/
noncomputable def drCusumStat (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit t : ℕ)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t,
    llr (leftSplitMeasure P₁ P₂ Tstar Tsplit) (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω)

lemma drCusumStat_def (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit t : ℕ) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit t ω =
      ∑ j ∈ Finset.Icc 1 t,
        llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
          (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) := by
  rfl

@[simp]
lemma drCusumStat_zero (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit 0 ω = 0 := by
  simp [drCusumStat_def]

lemma drCusumStat_succ (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit t : ℕ) (ω : Ω) :
    drCusumStat P₁ P₂ X n Tstar Tsplit (t + 1) ω =
      drCusumStat P₁ P₂ X n Tstar Tsplit t ω +
        llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
          (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X (t + 1) ω) := by
  rw [drCusumStat_def, drCusumStat_def, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le t))]

/-- Pre-index density-ratio cumulative sum $\sum_{j = 1}^{t - 1} \log
\frac{dP_{\mathrm{left}}}{dP_{\mathrm{right}}}(X_j)$ over $\{1, \dots, t - 1\}$. -/
noncomputable def drCusumPreStat (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit t : ℕ)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Ico 1 t,
    llr (leftSplitMeasure P₁ P₂ Tstar Tsplit) (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω)

lemma drCusumPreStat_def (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit t : ℕ) (ω : Ω) :
    drCusumPreStat P₁ P₂ X n Tstar Tsplit t ω =
      ∑ j ∈ Finset.Ico 1 t,
        llr (leftSplitMeasure P₁ P₂ Tstar Tsplit)
          (rightSplitMeasure P₁ P₂ n Tstar Tsplit) (X j ω) := by
  rfl

lemma drCusumPreStat_succ_eq_drCusumStat (P₁ P₂ : Measure α) (X : ℕ → Ω → α)
    (n Tstar Tsplit t : ℕ) (ω : Ω) :
    drCusumPreStat P₁ P₂ X n Tstar Tsplit (t + 1) ω = drCusumStat P₁ P₂ X n Tstar Tsplit t ω := by
  rw [drCusumPreStat_def, drCusumStat_def]
  congr 1

/-- Predicate stating that $\hat{T} : \Omega \to \mathbb{N}$ maximizes
$t \mapsto S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)(\omega)$ over $\{1, \dots, n\}$ for every sample
path $\omega$. -/
def IsDRCusumMaximizer (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ)
    (That : Ω → ℕ) : Prop :=
  ∀ ω, That ω ∈ Finset.Icc 1 n ∧
    ∀ t ∈ Finset.Icc 1 n,
      drCusumStat P₁ P₂ X n Tstar Tsplit t ω ≤ drCusumStat P₁ P₂ X n Tstar Tsplit (That ω) ω

lemma isDRCusumMaximizer_iff (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ)
    (That : Ω → ℕ) :
    IsDRCusumMaximizer P₁ P₂ X n Tstar Tsplit That ↔
      ∀ ω, That ω ∈ Finset.Icc 1 n ∧
        ∀ t ∈ Finset.Icc 1 n,
          drCusumStat P₁ P₂ X n Tstar Tsplit t ω ≤
            drCusumStat P₁ P₂ X n Tstar Tsplit (That ω) ω := by
  rfl

/-- Canonical measurable DR-CUSUM change-point estimator
$\hat{T}_{\mathrm{DR-CUSUM}}(\omega) = \mathrm{argmax}_{t \in \{1, \dots, n\}}
S_{\mathrm{DR}}^{T_{\mathrm{split}}}(t)(\omega)$ selecting the smallest maximizing index. -/
noncomputable def drCusumEstimator (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ)
    (ω : Ω) : ℕ :=
  argmaxIcc (drCusumStat P₁ P₂ X n Tstar Tsplit) n ω

lemma drCusumEstimator_def (P₁ P₂ : Measure α) (X : ℕ → Ω → α) (n Tstar Tsplit : ℕ) (ω : Ω) :
    drCusumEstimator P₁ P₂ X n Tstar Tsplit ω =
      argmaxIcc (drCusumStat P₁ P₂ X n Tstar Tsplit) n ω := by
  rfl

theorem drCusumEstimator_isDRCusumMaximizer (P₁ P₂ : Measure α) (X : ℕ → Ω → α)
    {n : ℕ} (hn : 1 ≤ n) (Tstar Tsplit : ℕ) :
    IsDRCusumMaximizer P₁ P₂ X n Tstar Tsplit (drCusumEstimator P₁ P₂ X n Tstar Tsplit) :=
  fun ω ↦ ⟨argmaxIcc_mem_Icc _ hn ω, fun _ ht ↦ le_argmaxIcc _ ht ω⟩

end PointwiseCusumStats

section PointwiseDRECusum

variable {Ω α : Type*}

/-- Plug-in density-ratio estimator CUSUM statistic
$S_{\mathrm{DRE}}^{T_{\mathrm{split}}}(t) = \sum_{j = 1}^{t} \log \hat{w}(X_j)$. -/
noncomputable def dreCusumStat (what : α → ℝ) (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 t, Real.log (what (X j ω))

lemma dreCusumStat_def (what : α → ℝ) (X : ℕ → Ω → α) (t : ℕ) (ω : Ω) :
    dreCusumStat what X t ω = ∑ j ∈ Finset.Icc 1 t, Real.log (what (X j ω)) := by
  rfl

@[simp]
lemma dreCusumStat_zero (what : α → ℝ) (X : ℕ → Ω → α) (ω : Ω) :
    dreCusumStat what X 0 ω = 0 := by
  simp [dreCusumStat_def]

/-- Predicate stating that $\hat{T} : \Omega \to \mathbb{N}$ maximizes
$t \mapsto S_{\mathrm{DRE}}^{T_{\mathrm{split}}}(t)(\omega)$ over $\{1, \dots, n\}$ for every
sample path $\omega$. -/
def IsDRECusumMaximizer (what : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (That : Ω → ℕ) : Prop :=
  ∀ ω, That ω ∈ Finset.Icc 1 n ∧
    ∀ t ∈ Finset.Icc 1 n, dreCusumStat what X t ω ≤ dreCusumStat what X (That ω) ω

lemma isDRECusumMaximizer_iff (what : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (That : Ω → ℕ) :
    IsDRECusumMaximizer what X n That ↔
      ∀ ω, That ω ∈ Finset.Icc 1 n ∧
        ∀ t ∈ Finset.Icc 1 n, dreCusumStat what X t ω ≤ dreCusumStat what X (That ω) ω := by
  rfl

/-- Canonical measurable plug-in DRE-CUSUM change-point estimator
$\hat{T}_{\mathrm{DRE-CUSUM}}(\omega) = \mathrm{argmax}_{t \in \{1, \dots, n\}}
S_{\mathrm{DRE}}^{T_{\mathrm{split}}}(t)(\omega)$. -/
noncomputable def dreCusumEstimator (what : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℕ :=
  argmaxIcc (dreCusumStat what X) n ω

lemma dreCusumEstimator_def (what : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    dreCusumEstimator what X n ω = argmaxIcc (dreCusumStat what X) n ω := by
  rfl

theorem dreCusumEstimator_isDRECusumMaximizer (what : α → ℝ) (X : ℕ → Ω → α)
    {n : ℕ} (hn : 1 ≤ n) :
    IsDRECusumMaximizer what X n (dreCusumEstimator what X n) :=
  fun ω ↦ ⟨argmaxIcc_mem_Icc _ hn ω, fun _ ht ↦ le_argmaxIcc _ ht ω⟩

end PointwiseDRECusum

section MeasurableSampleSpace

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_argmaxIcc {f : ℕ → Ω → ℝ} :
    ∀ {n : ℕ}, (∀ t ∈ Finset.Icc 1 n, Measurable (f t)) → Measurable (argmaxIcc f n)
  | 0, _ => measurable_const
  | 1, _ => measurable_const
  | k + 2, hf => by
      have hf_prev : ∀ t ∈ Finset.Icc 1 (k + 1), Measurable (f t) := fun t ht ↦
        hf t (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩)
      have hm_meas : Measurable (argmaxIcc f (k + 1)) := measurable_argmaxIcc hf_prev
      have h_eval_meas : Measurable (fun ω ↦ f (argmaxIcc f (k + 1) ω) ω) := by
        have h_eq : (fun ω ↦ f (argmaxIcc f (k + 1) ω) ω) =
            fun ω ↦ ∑ j ∈ Finset.Icc 1 (k + 1),
              if argmaxIcc f (k + 1) ω = j then f j ω else 0 := by
          ext ω
          have hmem := argmaxIcc_mem_Icc f (Nat.succ_pos k) ω
          rw [Finset.sum_ite_eq (Finset.Icc 1 (k + 1)) (argmaxIcc f (k + 1) ω) (fun j ↦ f j ω),
            ite_eq_left hmem]
        rw [h_eq]
        refine Finset.measurable_sum _ fun j hj ↦ ?_
        exact Measurable.ite (hm_meas (measurableSet_singleton j)) (hf_prev j hj) measurable_const
      have h_last_meas : Measurable (f (k + 2)) :=
        hf (k + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hset : MeasurableSet {ω | f (argmaxIcc f (k + 1) ω) ω < f (k + 2) ω} :=
        measurableSet_lt h_eval_meas h_last_meas
      exact Measurable.ite hset measurable_const hm_meas

/-- A change-point estimator $\hat{T}$ is $(\alpha, \beta)$-accurate for true change point $T^*$
under $\mu$ if
$\mu_{\mathbb{R}}(\{\omega \mid |\hat{T}(\omega) - T^*| < \alpha\}) \ge 1 - \beta$. -/
def IsAlphaBetaAccurate (μ : Measure Ω) (That : Ω → ℕ) (Tstar : ℕ) (α β : ℝ) : Prop :=
  1 - β ≤ μ.real {ω | |((That ω : ℝ) - (Tstar : ℝ))| < α}

@[simp]
lemma isAlphaBetaAccurate_iff (μ : Measure Ω) (That : Ω → ℕ) (Tstar : ℕ) (α β : ℝ) :
    IsAlphaBetaAccurate μ That Tstar α β ↔
      1 - β ≤ μ.real {ω | |((That ω : ℝ) - (Tstar : ℝ))| < α} := by
  rfl

end MeasurableSampleSpace

section ChangePointProcess

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A finite-horizon discrete-time process $X_1, \dots, X_n$ on $(\Omega, \mu)$ has a single
change point at $T^*$ from pre-change distribution $P_1$ to post-change distribution $P_2$ if $\mu$
is a probability measure, the coordinates on $\{1, \dots, n\}$ are measurable and mutually
independent, $X_t \sim P_1$ for $1 \le t < T^*$, and $X_t \sim P_2$ for $T^* \le t \le n$. -/
structure HasSingleChangePoint (X : ℕ → Ω → α) (P₁ P₂ : Measure α) (n Tstar : ℕ)
    (μ : Measure Ω) : Prop where
  /-- The underlying sample space measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Each observation $X_t$ for $t \in \{1, \dots, n\}$ is measurable. -/
  measurable_obs : ∀ t ∈ Finset.Icc 1 n, Measurable (X t)
  /-- Observations across $\{1, \dots, n\}$ are mutually independent under $\mu$. -/
  indep_obs : iIndepFun (fun i : Finset.Icc 1 n ↦ X i.1) μ
  /-- Pre-change observations $X_t$ ($1 \le t < T^*$) have marginal distribution $P_1$. -/
  map_eq_left : ∀ t ∈ Finset.Ico 1 Tstar, Measure.map (X t) μ = P₁
  /-- Post-change observations $X_t$ ($T^* \le t \le n$) have marginal distribution $P_2$. -/
  map_eq_right : ∀ t ∈ Finset.Icc Tstar n, Measure.map (X t) μ = P₂

lemma hasSingleChangePoint_iff (X : ℕ → Ω → α) (P₁ P₂ : Measure α) (n Tstar : ℕ)
    (μ : Measure Ω) :
    HasSingleChangePoint X P₁ P₂ n Tstar μ ↔
      IsProbabilityMeasure μ ∧
        (∀ t ∈ Finset.Icc 1 n, Measurable (X t)) ∧
        iIndepFun (fun i : Finset.Icc 1 n ↦ X i.1) μ ∧
        (∀ t ∈ Finset.Ico 1 Tstar, Measure.map (X t) μ = P₁) ∧
        (∀ t ∈ Finset.Icc Tstar n, Measure.map (X t) μ = P₂) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- When $1 < T^*$ and $1 \le n$ (so $X_1$ is pre-change), $P_1$ is automatically a probability
measure. -/
theorem HasSingleChangePoint.isProbabilityMeasure_left
    {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}
    (h : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT : 1 < Tstar) (hn : 1 ≤ n) :
    IsProbabilityMeasure P₁ := by
  have := h.isProbabilityMeasure
  rw [← h.map_eq_left 1 (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩)]
  exact ⟨by rw [Measure.map_apply (h.measurable_obs 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- When $1 \le T^* \le n$ (so $X_{T^*}$ is post-change), $P_2$ is automatically a probability
measure. -/
theorem HasSingleChangePoint.isProbabilityMeasure_right
    {X : ℕ → Ω → α} {P₁ P₂ : Measure α} {n Tstar : ℕ} {μ : Measure Ω}
    (h : HasSingleChangePoint X P₁ P₂ n Tstar μ) (hT1 : 1 ≤ Tstar) (hTn : Tstar ≤ n) :
    IsProbabilityMeasure P₂ := by
  have := h.isProbabilityMeasure
  rw [← h.map_eq_right Tstar (Finset.mem_Icc.mpr ⟨le_rfl, hTn⟩)]
  exact ⟨by rw [Measure.map_apply (h.measurable_obs Tstar (Finset.mem_Icc.mpr ⟨hT1, hTn⟩))
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem measurable_drCusumStat (P₁ P₂ : Measure α) {X : ℕ → Ω → α} {n : ℕ}
    (hX : ∀ t ∈ Finset.Icc 1 n, Measurable (X t)) (Tstar Tsplit : ℕ)
    {t : ℕ} (ht : t ≤ n) :
    Measurable (drCusumStat P₁ P₂ X n Tstar Tsplit t) := by
  unfold drCusumStat
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hj_mem : j ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans ht⟩
  exact (measurable_llr _ _).comp (hX j hj_mem)

theorem measurable_drCusumEstimator (P₁ P₂ : Measure α) {X : ℕ → Ω → α} {n : ℕ}
    (hX : ∀ t ∈ Finset.Icc 1 n, Measurable (X t)) (Tstar Tsplit : ℕ) :
    Measurable (drCusumEstimator P₁ P₂ X n Tstar Tsplit) :=
  measurable_argmaxIcc fun _ ht ↦
    measurable_drCusumStat P₁ P₂ hX Tstar Tsplit (Finset.mem_Icc.mp ht).2

theorem measurable_dreCusumEstimator {what : α → ℝ} (hw : Measurable what) {X : ℕ → Ω → α}
    {n : ℕ} (hX : ∀ t ∈ Finset.Icc 1 n, Measurable (X t)) :
    Measurable (dreCusumEstimator what X n) := by
  refine measurable_argmaxIcc fun t ht ↦ ?_
  unfold dreCusumStat
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hj_mem : j ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp ht).2⟩
  exact Real.measurable_log.comp (hw.comp (hX j hj_mem))

end ChangePointProcess

end Papers.arxiv_2201_11678
