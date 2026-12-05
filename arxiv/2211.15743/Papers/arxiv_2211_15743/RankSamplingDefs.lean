module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Li, Ruoming Jin, Zhenming Liu, Bin
   Ren, Jing Gao, Zhi Liu, "Towards Reliable Item Sampling for Recommendation Evaluation",
   arXiv:2211.15743 (v3), https://arxiv.org/abs/2211.15743. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Definitions for Item-Sampling Recommendation Evaluation

Core definitions and algebraic identities for item-sampling top-$K$ evaluation, empirical
and conditional rank distributions, the MSE bias-variance surrogate $\mathcal{L}_1 +
\mathcal{L}_2$, and the bias-variance baseline $\mathcal{L}_{BV}$.

## Main declarations

- `Papers.arxiv_2211_15743.empRankDist`: empirical global rank distribution $P(R)$.
- `Papers.arxiv_2211_15743.globalMetric`, `topKMetric`, `recallAtK`: global evaluation metrics.
- `Papers.arxiv_2211_15743.rankParam`, `condRankProb`, `condRankSimplex`: conditional
  binomial rank distribution $P(r \mid R) = \mathrm{Bin}(r-1; n-1, (R-1)/(N-1))$.
- `Papers.arxiv_2211_15743.empSampledDist`, `sampledTopKMetric`, `sampledRecallAtK`,
  `expectedSampledDist`, `sampledEstimator`.
- `Papers.arxiv_2211_15743.condRankEmpDist`, `biasLoss`, `condVar`, `strataVarianceLoss`,
  `unweightedVarianceLoss`, `totalLoss`, `bvLoss`.

## Source correspondence

- `arXiv:2211.15743v3`, Section 2 (`sec:problem`, `arxiv_text/overview.tex`), equations
  `(eq:metric_0)`, `(eq:topk_metric)`, `(eq:recall_topk_metric)`, `(eq:empirical_m)`.
- Appendix B (`sec:note`, Table `tab:notations`) and Appendix A (`sec:app_related`,
  `(eq:metric_1)`) in `arxiv_text/appendix.tex`.
- Section 3 (`sec:newestimator`, `arxiv_text/estimator.tex`), equations `(eq:t_et)`, `(eq:L1)`,
  `(eq:L2)`, `(eq:new_loss)`, and Section 3.2 (`(eq:eq_bv)`).

## Formalization notes

- None in this definitions module; see `Papers/arxiv_2211_15743/README.md`
  (`## Formalization Notes`) for discrepancies in the variance reduction and convexity remarks
  analyzed in downstream modules.
-/

public section

namespace Papers.arxiv_2211_15743

open MeasureTheory ProbabilityTheory Convexity
open scoped unitInterval NNReal

noncomputable section

section Metrics

/-- Empirical global rank distribution $P(R)$ over `M` test users and `N` items,
using 0-based `Fin N` indices for 1-based ranks `1, ..., N`. -/
def empRankDist {M N : ℕ} (R : Fin M → Fin N) (k : Fin N) : ℝ :=
  ((Finset.univ.filter fun u ↦ R u = k).card : ℝ) / (M : ℝ)

/-- Unfolding lemma for `empRankDist`. -/
theorem empRankDist_def {M N : ℕ} (R : Fin M → Fin N) (k : Fin N) :
    empRankDist R k = ((Finset.univ.filter fun u ↦ R u = k).card : ℝ) / (M : ℝ) :=
  (rfl)

/-- Every empirical rank probability is nonnegative. -/
@[simp]
theorem empRankDist_nonneg {M N : ℕ} (R : Fin M → Fin N) (k : Fin N) :
    0 ≤ empRankDist R k := by
  rw [empRankDist_def]
  positivity

/-- The empirical rank distribution sums to `1` when `1 ≤ M`. -/
theorem sum_empRankDist_eq_one {M N : ℕ} (hM : 1 ≤ M) (R : Fin M → Fin N) :
    ∑ k : Fin N, empRankDist R k = 1 := by
  simp only [empRankDist_def, ← Finset.sum_div]
  have hcard : ∑ k : Fin N, (Finset.univ.filter fun u ↦ R u = k).card = M := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun k : Fin N ↦ Finset.univ.filter fun u ↦ R u = k) =
          Finset.univ := by
        ext u
        simp
      rw [huniv, Finset.card_fin]
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun u ha hb ↦ hab (by simp_all)
  have hcardR : (∑ k : Fin N, ((Finset.univ.filter fun u ↦ R u = k).card : ℝ)) = (M : ℝ) := by
    exact_mod_cast hcard
  rw [hcardR]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact div_self hM0

/-- Every empirical rank probability is at most `1`. -/
theorem empRankDist_le_one {M N : ℕ} (R : Fin M → Fin N) (k : Fin N) :
    empRankDist R k ≤ 1 := by
  rw [empRankDist_def]
  by_cases hM : M = 0
  · subst hM; simp
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM))]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)

/-- Global evaluation metric $T = \frac{1}{M}\sum_{u=1}^M \mathcal{M}(R_u)$. -/
def globalMetric {M N : ℕ} (metric : Fin N → ℝ) (R : Fin M → Fin N) : ℝ :=
  (1 / (M : ℝ)) * ∑ u : Fin M, metric (R u)

/-- Unfolding lemma for `globalMetric`. -/
theorem globalMetric_def {M N : ℕ} (metric : Fin N → ℝ) (R : Fin M → Fin N) :
    globalMetric metric R = (1 / (M : ℝ)) * ∑ u : Fin M, metric (R u) :=
  (rfl)

/-- Top-$K$ evaluation metric $T = \frac{1}{M}\sum_{u=1}^M \mathbf{1}_{R_u \le K}\mathcal{M}(R_u)$,
with 1-based rank `(R u).val + 1`. -/
def topKMetric {M N : ℕ} (K : ℕ) (metric : Fin N → ℝ) (R : Fin M → Fin N) : ℝ :=
  (1 / (M : ℝ)) * ∑ u : Fin M, if (R u).val + 1 ≤ K then metric (R u) else 0

/-- Unfolding lemma for `topKMetric`. -/
theorem topKMetric_def {M N : ℕ} (K : ℕ) (metric : Fin N → ℝ) (R : Fin M → Fin N) :
    topKMetric K metric R =
      (1 / (M : ℝ)) * ∑ u : Fin M, if (R u).val + 1 ≤ K then metric (R u) else 0 :=
  (rfl)

/-- Top-$K$ recall `Recall@K`. -/
def recallAtK {M N : ℕ} (K : ℕ) (R : Fin M → Fin N) : ℝ :=
  topKMetric K (fun _ ↦ 1) R

/-- Unfolding lemma for `recallAtK`. -/
theorem recallAtK_def {M N : ℕ} (K : ℕ) (R : Fin M → Fin N) :
    recallAtK K R = topKMetric K (fun _ ↦ 1) R :=
  (rfl)

/-- Global metric expressed as an expectation over the empirical rank distribution. -/
theorem globalMetric_eq_sum_empRankDist {M N : ℕ} (metric : Fin N → ℝ) (R : Fin M → Fin N) :
    globalMetric metric R = ∑ k : Fin N, empRankDist R k * metric k := by
  rw [globalMetric_def]
  have hpart :
      ∑ u : Fin M, metric (R u) =
        ∑ k : Fin N, ((Finset.univ.filter fun u ↦ R u = k).card : ℝ) * metric k := by
    calc
      ∑ u : Fin M, metric (R u) =
          ∑ k : Fin N, ∑ u ∈ Finset.univ.filter (fun u ↦ R u = k), metric (R u) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext u; simp
        · intro a _ b _ hab
          exact Finset.disjoint_left.2 fun u ha hb ↦ hab (by simp_all)
      _ = ∑ k : Fin N, ∑ _u ∈ Finset.univ.filter (fun u ↦ R u = k), metric k := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [hu]
      _ = ∑ k : Fin N, ((Finset.univ.filter fun u ↦ R u = k).card : ℝ) * metric k := by
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [empRankDist_def]
  ring

/-- Top-$K$ metric expressed via the empirical rank distribution (`eq:metric_1`). -/
theorem topKMetric_eq_sum_empRankDist {M N : ℕ} (K : ℕ) (metric : Fin N → ℝ)
    (R : Fin M → Fin N) :
    topKMetric K metric R =
      ∑ k : Fin N, if k.val + 1 ≤ K then empRankDist R k * metric k else 0 := by
  have h := globalMetric_eq_sum_empRankDist
    (fun k : Fin N ↦ if k.val + 1 ≤ K then metric k else 0) R
  rw [globalMetric_def] at h
  rw [topKMetric_def, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

end Metrics

section ConditionalBinomial

/-- Binomial success parameter $\theta_R = (R - 1)/(N - 1) \in [0, 1]$ for 0-based `R : Fin N`
when `2 ≤ N`. -/
def rankParam (N : ℕ) (hN : 2 ≤ N) (R : Fin N) : I :=
  ⟨(R.val : ℝ) / ((N - 1 : ℕ) : ℝ), by
    have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    constructor
    · positivity
    · rw [div_le_one hden]
      exact_mod_cast (Nat.le_sub_one_of_lt R.isLt)⟩

/-- Value of `rankParam` coerced to `ℝ`. -/
@[simp]
theorem rankParam_coe {N : ℕ} (hN : 2 ≤ N) (R : Fin N) :
    (rankParam N hN R : ℝ) = (R.val : ℝ) / ((N - 1 : ℕ) : ℝ) :=
  (rfl)

/-- `rankParam` is strictly positive and strictly below `1` for interior ranks
`0 < R.val` and `R.val + 1 < N`. -/
theorem rankParam_interior {N : ℕ} {hN : 2 ≤ N} {R : Fin N}
    (h0 : 0 < R.val) (h1 : R.val + 1 < N) :
    0 < (rankParam N hN R : ℝ) ∧ (rankParam N hN R : ℝ) < 1 := by
  have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  rw [rankParam_coe]
  constructor
  · exact div_pos (Nat.cast_pos.2 h0) hden
  · rw [div_lt_one hden]
    exact_mod_cast (by omega : R.val < N - 1)

/-- Conditional sampling rank distribution $P(r \mid R) = \mathrm{Bin}(r-1; n-1, \theta_R)$
modeled directly via `ProbabilityTheory.binomial`. -/
def condRankProb {N n : ℕ} (hN : 2 ≤ N) (R : Fin N) (r : Fin n) : ℝ :=
  (binomial (n - 1) (rankParam N hN R)).real {r.val}

/-- Unfolding lemma for `condRankProb`. -/
theorem condRankProb_def {N n : ℕ} (hN : 2 ≤ N) (R : Fin N) (r : Fin n) :
    condRankProb hN R r = (binomial (n - 1) (rankParam N hN R)).real {r.val} :=
  (rfl)

/-- Explicit binomial PMF formula for `condRankProb`. -/
theorem condRankProb_eq {N n : ℕ} (hN : 2 ≤ N) (R : Fin N) (r : Fin n) :
    condRankProb hN R r =
      ((n - 1).choose r.val : ℝ) * (rankParam N hN R : ℝ) ^ r.val *
        (1 - (rankParam N hN R : ℝ)) ^ (n - 1 - r.val) := by
  rw [condRankProb_def, binomial_real_singleton]

/-- `condRankProb` is nonnegative. -/
@[simp]
theorem condRankProb_nonneg {N n : ℕ} (hN : 2 ≤ N) (R : Fin N) (r : Fin n) :
    0 ≤ condRankProb hN R r := by
  rw [condRankProb_def]
  exact measureReal_nonneg

/-- `condRankProb` sums to `1` over `r : Fin n` when `1 ≤ n`. -/
theorem sum_condRankProb_eq_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (R : Fin N) :
    ∑ r : Fin n, condRankProb hN R r = 1 := by
  simp only [condRankProb_eq]
  have hbinom := add_pow (rankParam N hN R : ℝ) (1 - (rankParam N hN R : ℝ)) (n - 1)
  have h1 : (rankParam N hN R : ℝ) + (1 - (rankParam N hN R : ℝ)) = 1 := by ring
  rw [h1, one_pow, Finset.sum_range] at hbinom
  have hsub : n - 1 + 1 = n := by omega
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr hsub
  rw [← e.sum_comp]
  conv_rhs => rw [hbinom]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [e]
  ring

/-- Every sampled rank has positive conditional probability when `0 < R.val` and
`R.val + 1 < N`. -/
theorem condRankProb_pos_of_interior {N n : ℕ} (hN : 2 ≤ N) (R : Fin N) (r : Fin n)
    (h0 : 0 < R.val) (h1 : R.val + 1 < N) :
    0 < condRankProb hN R r := by
  rw [condRankProb_eq]
  obtain ⟨hp0, hp1⟩ := rankParam_interior (hN := hN) h0 h1
  have hchoose : 0 < (n - 1).choose r.val := Nat.choose_pos (Nat.le_sub_one_of_lt r.isLt)
  have hsub : 0 < 1 - (rankParam N hN R : ℝ) := sub_pos.2 hp1
  positivity

/-- Conditional sampling rank distribution bundled as a canonical `Convexity.StdSimplex`. -/
def condRankSimplex (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) (R : Fin N) :
    StdSimplex NNReal (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm
    fun r ↦ ⟨condRankProb hN R r, condRankProb_nonneg hN R r⟩
  nonneg r := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    exact sum_condRankProb_eq_one hN hn R

/-- Evaluation of `condRankSimplex` weights in `ℝ`. -/
@[simp]
theorem condRankSimplex_weights_apply (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n)
    (R : Fin N) (r : Fin n) :
    ((condRankSimplex N n hN hn R).weights r : ℝ) = condRankProb hN R r :=
  (rfl)

end ConditionalBinomial

section EstimatorsAndLosses

/-- Empirical sampled rank distribution $\tilde{P}(r)$ over `M` users and sample size `n`. -/
def empSampledDist {M n : ℕ} (r : Fin M → Fin n) (j : Fin n) : ℝ :=
  ((Finset.univ.filter fun u ↦ r u = j).card : ℝ) / (M : ℝ)

/-- Unfolding lemma for `empSampledDist`. -/
theorem empSampledDist_def {M n : ℕ} (r : Fin M → Fin n) (j : Fin n) :
    empSampledDist r j = ((Finset.univ.filter fun u ↦ r u = j).card : ℝ) / (M : ℝ) :=
  (rfl)

/-- Sampled top-$K$ evaluation metric $T_S$ (`eq:empirical_m`). -/
def sampledTopKMetric {M n : ℕ} (K : ℕ) (metric : Fin n → ℝ) (r : Fin M → Fin n) : ℝ :=
  topKMetric K metric r

/-- Unfolding lemma for `sampledTopKMetric`. -/
theorem sampledTopKMetric_def {M n : ℕ} (K : ℕ) (metric : Fin n → ℝ) (r : Fin M → Fin n) :
    sampledTopKMetric K metric r = topKMetric K metric r :=
  (rfl)

/-- Sampled top-$K$ recall `Recall_S@K` (`sec:problem`). -/
def sampledRecallAtK {M n : ℕ} (K : ℕ) (r : Fin M → Fin n) : ℝ :=
  sampledTopKMetric K (fun _ ↦ 1) r

/-- Unfolding lemma for `sampledRecallAtK`. -/
theorem sampledRecallAtK_def {M n : ℕ} (K : ℕ) (r : Fin M → Fin n) :
    sampledRecallAtK K r = sampledTopKMetric K (fun _ ↦ 1) r :=
  (rfl)

/-- Expected sampled rank distribution $P(r) = \sum_{R=1}^N P(r \mid R) P(R)$. -/
def expectedSampledDist {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) (j : Fin n) : ℝ :=
  ∑ R : Fin N, condRankProb hN R j * P R

/-- Unfolding lemma for `expectedSampledDist`. -/
theorem expectedSampledDist_def {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) (j : Fin n) :
    expectedSampledDist hN P j = ∑ R : Fin N, condRankProb hN R j * P R :=
  (rfl)

/-- `expectedSampledDist` is nonnegative whenever `P` is entrywise nonnegative. -/
theorem expectedSampledDist_nonneg {N n : ℕ} (hN : 2 ≤ N) {P : Fin N → ℝ}
    (hP : ∀ k, 0 ≤ P k) (j : Fin n) : 0 ≤ expectedSampledDist hN P j := by
  rw [expectedSampledDist_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (condRankProb_nonneg hN k j) (hP k)

/-- `expectedSampledDist` sums to `1` over `j : Fin n` when `1 ≤ n` and `∑ k, P k = 1`. -/
theorem sum_expectedSampledDist_eq_one {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {P : Fin N → ℝ} (hP : ∑ k : Fin N, P k = 1) :
    ∑ j : Fin n, expectedSampledDist hN P j = 1 := by
  simp_rw [expectedSampledDist_def]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin N, ∑ j : Fin n, condRankProb hN k j * P k = P k := fun k ↦ by
    rw [← Finset.sum_mul, sum_condRankProb_eq_one hN hn k, one_mul]
  simp_rw [hterm, hP]

/-- Sampled metric estimator $\widehat{T} = \frac{1}{M}\sum_{u=1}^M \widehat{\mathcal{M}}(r_u)$. -/
def sampledEstimator {M n : ℕ} (r : Fin M → Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ u : Fin M, x (r u)

/-- Unfolding lemma for `sampledEstimator`. -/
theorem sampledEstimator_def {M n : ℕ} (r : Fin M → Fin n) (x : Fin n → ℝ) :
    sampledEstimator r x = (1 / (M : ℝ)) * ∑ u : Fin M, x (r u) :=
  (rfl)

/-- Equivalence $\widehat{T} = \sum_{r=1}^n \tilde{P}(r)\widehat{\mathcal{M}}(r)$. -/
theorem sampledEstimator_eq_sum_empSampledDist {M n : ℕ} (r : Fin M → Fin n) (x : Fin n → ℝ) :
    sampledEstimator r x = ∑ j : Fin n, empSampledDist r j * x j :=
  globalMetric_eq_sum_empRankDist x r

/-- Any `sampledTopKMetric` is a `sampledEstimator` with truncated weight function. -/
theorem sampledTopKMetric_eq_sampledEstimator {M n : ℕ} (K : ℕ) (metric : Fin n → ℝ)
    (r : Fin M → Fin n) :
    sampledTopKMetric K metric r =
      sampledEstimator r (fun j ↦ if j.val + 1 ≤ K then metric j else 0) :=
  (rfl)

/-- `sampledRecallAtK` equals `sampledEstimator` with cutoff indicator weight `1_{r ≤ K}`. -/
theorem sampledRecallAtK_eq_sampledEstimator {M n : ℕ} (K : ℕ) (r : Fin M → Fin n) :
    sampledRecallAtK K r =
      sampledEstimator r (fun j ↦ if j.val + 1 ≤ K then 1 else 0) :=
  (rfl)

/-- Conditional empirical sampling rank distribution $\tilde{P}(r \mid R)$ given global
rank $R$, returning `0` when no test user has global rank $R$. -/
def condRankEmpDist {M N n : ℕ} (R : Fin M → Fin N) (r : Fin M → Fin n)
    (k : Fin N) (j : Fin n) : ℝ :=
  let strata := Finset.univ.filter fun u ↦ R u = k
  if strata.card = 0 then 0
  else ((strata.filter fun u ↦ r u = j).card : ℝ) / (strata.card : ℝ)

/-- Unfolding lemma for `condRankEmpDist`. -/
theorem condRankEmpDist_def {M N n : ℕ} (R : Fin M → Fin N) (r : Fin M → Fin n)
    (k : Fin N) (j : Fin n) :
    condRankEmpDist R r k j =
      let strata := Finset.univ.filter fun u ↦ R u = k
      if strata.card = 0 then 0
      else ((strata.filter fun u ↦ r u = j).card : ℝ) / (strata.card : ℝ) :=
  (rfl)

/-- Stratification identity $\tilde{P}(r) = \sum_{R=1}^N P(R)\tilde{P}(r \mid R)$. -/
theorem empSampledDist_eq_sum_empRankDist_mul_condRankEmpDist {M N n : ℕ}
    (R : Fin M → Fin N) (r : Fin M → Fin n) (j : Fin n) :
    empSampledDist r j = ∑ k : Fin N, empRankDist R k * condRankEmpDist R r k j := by
  rw [empSampledDist_def]
  have hterm : ∀ k : Fin N,
      empRankDist R k * condRankEmpDist R r k j =
        (((Finset.univ.filter fun u ↦ R u = k).filter fun u ↦ r u = j).card : ℝ) /
          (M : ℝ) := by
    intro k
    rw [empRankDist_def, condRankEmpDist_def]
    dsimp only
    split_ifs with h0
    · have hempty : Finset.univ.filter (fun u ↦ R u = k) = ∅ := Finset.card_eq_zero.1 h0
      simp [hempty]
    · have hcard0 : ((Finset.univ.filter fun u ↦ R u = k).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 h0
      field_simp [hcard0]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  norm_cast
  have hpart :
      Finset.univ.filter (fun u ↦ r u = j) =
        Finset.univ.biUnion fun k : Fin N ↦
          (Finset.univ.filter fun u ↦ R u = k).filter fun u ↦ r u = j := by
    ext u
    simp
  rw [hpart, Finset.card_biUnion]
  intro a _ b _ hab
  exact Finset.disjoint_left.2 fun u ha hb ↦ hab (by simp_all)

/-- Bias surrogate term $\mathcal{L}_1 = \sum_{R=1}^N P(R)(\mathbb{E}[\widehat{\mathcal{M}}(r)
\mid R] - \mathcal{M}(R))^2$ (`eq:L1`). -/
def biasLoss {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin N, P k * (∑ j : Fin n, condRankProb hN k j * x j - b k) ^ 2

/-- Unfolding lemma for `biasLoss`. -/
theorem biasLoss_def {N n : ℕ} (hN : 2 ≤ N) (P : Fin N → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) :
    biasLoss hN P b x =
      ∑ k : Fin N, P k * (∑ j : Fin n, condRankProb hN k j * x j - b k) ^ 2 :=
  (rfl)

/-- Conditional variance $\mathrm{Var}(\widehat{\mathcal{M}}(r) \mid R) =
\sum_r \widehat{\mathcal{M}}(r)^2 P(r \mid R) - (\sum_r \widehat{\mathcal{M}}(r) P(r \mid R))^2$. -/
def condVar {N n : ℕ} (hN : 2 ≤ N) (k : Fin N) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j ^ 2 * condRankProb hN k j -
    (∑ j : Fin n, x j * condRankProb hN k j) ^ 2

/-- Unfolding lemma for `condVar`. -/
theorem condVar_def {N n : ℕ} (hN : 2 ≤ N) (k : Fin N) (x : Fin n → ℝ) :
    condVar hN k x =
      ∑ j : Fin n, x j ^ 2 * condRankProb hN k j -
        (∑ j : Fin n, x j * condRankProb hN k j) ^ 2 :=
  (rfl)

/-- Centered squared-deviation form of `condVar` when `1 ≤ n`. -/
theorem condVar_eq_sum_sq_sub {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (k : Fin N) (x : Fin n → ℝ) :
    condVar hN k x =
      ∑ j : Fin n, condRankProb hN k j *
        (x j - ∑ j' : Fin n, x j' * condRankProb hN k j') ^ 2 := by
  set μ : ℝ := ∑ j' : Fin n, x j' * condRankProb hN k j'
  have hsum1 : ∑ j : Fin n, condRankProb hN k j = 1 := sum_condRankProb_eq_one hN hn k
  have hsum2 : ∑ j : Fin n, condRankProb hN k j * x j = μ := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  calc
    condVar hN k x = ∑ j : Fin n, x j ^ 2 * condRankProb hN k j - μ ^ 2 := rfl
    _ = ∑ j : Fin n, condRankProb hN k j * x j ^ 2 - 2 * μ * μ + μ ^ 2 * 1 := by
      have hcomm : ∑ j : Fin n, x j ^ 2 * condRankProb hN k j =
          ∑ j : Fin n, condRankProb hN k j * x j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]; ring
    _ = ∑ j : Fin n, condRankProb hN k j * (x j ^ 2 - 2 * μ * x j + μ ^ 2) := by
      have hmid :
          ∑ j : Fin n, condRankProb hN k j * (2 * μ * x j) =
            2 * μ * ∑ j : Fin n, condRankProb hN k j * x j := by
        symm
        rw [Finset.mul_sum (a := 2 * μ)]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hlast :
          ∑ j : Fin n, condRankProb hN k j * μ ^ 2 =
            μ ^ 2 * ∑ j : Fin n, condRankProb hN k j := by
        symm
        rw [Finset.mul_sum (a := μ ^ 2)]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdist :
          ∑ j : Fin n, condRankProb hN k j * (x j ^ 2 - 2 * μ * x j + μ ^ 2) =
            ∑ j : Fin n, condRankProb hN k j * x j ^ 2 -
              2 * μ * (∑ j : Fin n, condRankProb hN k j * x j) +
                μ ^ 2 * (∑ j : Fin n, condRankProb hN k j) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hmid, hlast]
      rw [hdist, hsum2, hsum1]
    _ = ∑ j : Fin n, condRankProb hN k j * (x j - μ) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `condVar` is nonnegative when `1 ≤ n`. -/
@[simp]
theorem condVar_nonneg {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (k : Fin N) (x : Fin n → ℝ) :
    0 ≤ condVar hN k x := by
  rw [condVar_eq_sum_sq_sub hN hn k x]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (condRankProb_nonneg hN k j) (sq_nonneg _)

/-- For an interior global rank `0 < k.val` and `k.val + 1 < N`, `condVar hN k x = 0` iff `x`
is constant across all sampled ranks. -/
theorem condVar_eq_zero_iff_const_of_interior {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n)
    {k : Fin N} (h0 : 0 < k.val) (h1 : k.val + 1 < N) (x : Fin n → ℝ) :
    condVar hN k x = 0 ↔ ∀ j₁ j₂ : Fin n, x j₁ = x j₂ := by
  rw [condVar_eq_sum_sq_sub hN hn k x]
  set μ : ℝ := ∑ j' : Fin n, x j' * condRankProb hN k j'
  have hterm : ∀ j : Fin n, 0 ≤ condRankProb hN k j * (x j - μ) ^ 2 := fun j ↦
    mul_nonneg (condRankProb_nonneg hN k j) (sq_nonneg _)
  constructor
  · intro hzero j₁ j₂
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).1 hzero
    have hj₁ : x j₁ = μ := by
      have := mul_eq_zero.1 (hall j₁ (Finset.mem_univ j₁))
      rcases this with hp | hs
      · exact absurd hp (condRankProb_pos_of_interior hN k j₁ h0 h1).ne'
      · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hs)
    have hj₂ : x j₂ = μ := by
      have := mul_eq_zero.1 (hall j₂ (Finset.mem_univ j₂))
      rcases this with hp | hs
      · exact absurd hp (condRankProb_pos_of_interior hN k j₂ h0 h1).ne'
      · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hs)
    exact hj₁.trans hj₂.symm
  · intro hconst
    obtain ⟨j₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hμ : μ = x j₀ := by
      have hrew : ∀ j : Fin n, x j * condRankProb hN k j = x j₀ * condRankProb hN k j :=
        fun j ↦ by rw [hconst j j₀]
      dsimp only [μ]
      simp_rw [hrew, ← Finset.mul_sum, sum_condRankProb_eq_one hN hn k, mul_one]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hμ, hconst j j₀, sub_self, sq, mul_zero, mul_zero]

/-- Exact strata-restricted variance term $\frac{1}{M}\sum_{R : P(R) > 0}
\mathrm{Var}(\widehat{\mathcal{M}}(r) \mid R)$, omitting global ranks with `P(R) = 0`. -/
def strataVarianceLoss (M : ℕ) {N n : ℕ} (hN : 2 ≤ N)
    (P : Fin N → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin N, if 0 < P k then (1 / (M : ℝ)) * condVar hN k x else 0

/-- Unfolding lemma for `strataVarianceLoss`. -/
theorem strataVarianceLoss_def (M : ℕ) {N n : ℕ} (hN : 2 ≤ N)
    (P : Fin N → ℝ) (x : Fin n → ℝ) :
    strataVarianceLoss M hN P x =
      ∑ k : Fin N, if 0 < P k then (1 / (M : ℝ)) * condVar hN k x else 0 :=
  (rfl)

/-- Unweighted variance surrogate $\mathcal{L}_2 = \frac{1}{M}\sum_{R=1}^N
\mathrm{Var}(\widehat{\mathcal{M}}(r) \mid R)$ (`eq:L2`, `eq:new_loss`). -/
def unweightedVarianceLoss (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin N, (1 / (M : ℝ)) * condVar hN k x

/-- Unfolding lemma for `unweightedVarianceLoss`. -/
theorem unweightedVarianceLoss_def (M : ℕ) {N n : ℕ} (hN : 2 ≤ N) (x : Fin n → ℝ) :
    unweightedVarianceLoss M hN x = ∑ k : Fin N, (1 / (M : ℝ)) * condVar hN k x :=
  (rfl)

/-- `strataVarianceLoss` equals `unweightedVarianceLoss` when `0 < P k` for every `k`. -/
theorem strataVarianceLoss_eq_unweightedVarianceLoss {M N n : ℕ} (hN : 2 ≤ N)
    {P : Fin N → ℝ} (hP : ∀ k, 0 < P k) (x : Fin n → ℝ) :
    strataVarianceLoss M hN P x = unweightedVarianceLoss M hN x := by
  rw [strataVarianceLoss_def, unweightedVarianceLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [hP k]

/-- Unconditionally, `strataVarianceLoss ≤ unweightedVarianceLoss` when `1 ≤ n`. -/
theorem strataVarianceLoss_le_unweightedVarianceLoss (M : ℕ) {N n : ℕ} (hN : 2 ≤ N)
    (hn : 1 ≤ n) (P : Fin N → ℝ) (x : Fin n → ℝ) :
    strataVarianceLoss M hN P x ≤ unweightedVarianceLoss M hN x := by
  rw [strataVarianceLoss_def, unweightedVarianceLoss_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (condVar_nonneg hN hn k x)

/-- Total loss surrogate $\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$ (`eq:new_loss`). -/
def totalLoss (M : ℕ) {N n : ℕ} (hN : 2 ≤ N)
    (P : Fin N → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) : ℝ :=
  biasLoss hN P b x + unweightedVarianceLoss M hN x

/-- Unfolding lemma for `totalLoss`. -/
theorem totalLoss_def (M : ℕ) {N n : ℕ} (hN : 2 ≤ N)
    (P : Fin N → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) :
    totalLoss M hN P b x = biasLoss hN P b x + unweightedVarianceLoss M hN x :=
  (rfl)

/-- Krichene–Rendle Bias-Variance (BV) objective $\mathcal{L}_{BV}$ (`eq:eq_bv`). -/
def bvLoss {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ)
    (P : Fin N → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) : ℝ :=
  biasLoss hN P b x + γ * ∑ k : Fin N, P k * condVar hN k x

/-- Unfolding lemma for `bvLoss`. -/
theorem bvLoss_def {N n : ℕ} (hN : 2 ≤ N) (γ : ℝ)
    (P : Fin N → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) :
    bvLoss hN γ P b x = biasLoss hN P b x + γ * ∑ k : Fin N, P k * condVar hN k x :=
  (rfl)

end EstimatorsAndLosses

end

end Papers.arxiv_2211_15743
