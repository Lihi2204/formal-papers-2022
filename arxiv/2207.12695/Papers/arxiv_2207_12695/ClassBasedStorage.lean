module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2207_12695.SingleBlockLST
public import Papers.arxiv_2207_12695.TwoBlockLST
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Class-Based Storage Policies, Piecewise-Linear CDFs, and Analytical Aisle Transforms

This module formalizes the general $Q$-class continuous warehouse storage policy, its per-aisle
selection probabilities and piecewise-linear conditional pick-location cumulative distribution
functions, the 2-class specialization, the class-by-class closed-form evaluation of the per-aisle
Laplace-Stieltjes transform integral, the mirrored 2-block storage policy construction, and the
Section 4 3-class benchmark from Section 3.3 and Section 4 of Engels, Adan, Boxma, and Resing,
*Exact results for the order picking time distribution under return routing*.

## Main declarations

* `Papers.arxiv_2207_12695.ClassBasedLayout`,
  `Papers.arxiv_2207_12695.ClassBasedLayout.classSpace`,
  `Papers.arxiv_2207_12695.ClassBasedLayout.sum_classSpace`: general $Q$-class storage
  layout over `k` aisles with class demand probabilities $\tilde{p}_q$, monotone per-aisle boundary
  cutoffs $u_q^{(i)}$, and positive total class spaces $f_q > 0$ summing to $k$.
* `Papers.arxiv_2207_12695.ClassBasedLayout.toStoragePolicy`,
  `Papers.arxiv_2207_12695.ClassBasedLayout.toStoragePolicy_locCDF_of_mem_Icc`: induced
  single-block `StoragePolicy (Fin k)` and general $Q$-class piecewise-linear CDF formula on each
  class subinterval $[u_{q-1}^{(i)}, u_q^{(i)}]$.
* `Papers.arxiv_2207_12695.twoClassLayout`,
  `Papers.arxiv_2207_12695.twoClassLayout_prob`,
  `Papers.arxiv_2207_12695.twoClassLayout_locCDF`: 2-class storage layout and its explicit
  per-aisle selection probability and two-branch conditional CDF formulas.
* `Papers.arxiv_2207_12695.ClassBasedLayout.aisleExpSlope`,
  `Papers.arxiv_2207_12695.ClassBasedLayout.aisleExpIntercept`,
  `Papers.arxiv_2207_12695.ClassBasedLayout.classIntervalIntegral`,
  `Papers.arxiv_2207_12695.classBased_aisleIntegral_eq_sum`,
  `Papers.arxiv_2207_12695.singleBlockAisleSubLST_classBased`: closed-form class-by-class
  exponential integral decomposition of the per-aisle Laplace-Stieltjes transform.
* `Papers.arxiv_2207_12695.mirroredTwoBlockPolicy`,
  `Papers.arxiv_2207_12695.twoBlockSubAisleLST_mirrored_eq_singleBlock`,
  `Papers.arxiv_2207_12695.section4ThreeClassLayout`,
  `Papers.arxiv_2207_12695.lst_singleBlockTotalTime_section4ThreeClass`,
  `Papers.arxiv_2207_12695.lst_twoBlockTotalTime_section4ThreeClass`: mirrored 2-block
  storage policy and Section 4 concrete 15-aisle 3-class benchmark ($50/30/20\%$ demand,
  $20/30/50\%$ space) instantiating both the single-block and 2-block total picking time LSTs.

## Source correspondence

* General $Q$-class and 2-class storage policy definitions and analytical integral splitting:
  , , .
* Mirrored 2-block class-based layout and 15-aisle 3-class numerical illustration:
  .

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### General $Q$-class warehouse storage layout -/

section ClassBasedLayout

/-- A continuous class-based storage layout with `k` aisles and `Q` demand classes: items of class
`q` arrive with probability `classProb q` ($\tilde{p}_q$) and are stored uniformly across the
per-aisle intervals `(upperBound q.castSucc i, upperBound q.succ i]` of total warehouse space
$f_q = \sum_i (u_q^{(i)} - u_{q-1}^{(i)}) > 0$. -/
@[ext]
structure ClassBasedLayout (k Q : ℕ) where
  /-- Strictly positive number of aisles. -/
  hk : 0 < k
  /-- Strictly positive number of demand classes. -/
  hQ : 0 < Q
  /-- Probability $\tilde{p}_q$ that an arbitrary item in an order belongs to class `q`. -/
  classProb : Fin Q → ℝ
  /-- Demand class probabilities are nonnegative. -/
  classProb_nonneg : ∀ q, 0 ≤ classProb q
  /-- Demand class probabilities sum to `1`. -/
  sum_classProb : ∑ q, classProb q = 1
  /-- Monotone class boundary cutoffs $u_q^{(i)}$ (`q : Fin (Q + 1)`, `i : Fin k`). -/
  upperBound : Fin (Q + 1) → Fin k → ℝ
  /-- Left boundary $u_0^{(i)} = 0$ in every aisle. -/
  upperBound_zero : ∀ i, upperBound 0 i = 0
  /-- Right boundary $u_Q^{(i)} = 1$ in every aisle. -/
  upperBound_last : ∀ i, upperBound (Fin.last Q) i = 1
  /-- Within each aisle, class boundary cutoffs are monotone nondecreasing in the class index. -/
  upperBound_mono : ∀ i, Monotone (fun q ↦ upperBound q i)
  /-- Each demand class occupies strictly positive total space across the warehouse. -/
  classSpace_pos : ∀ q : Fin Q,
    0 < ∑ i : Fin k, (upperBound q.succ i - upperBound q.castSucc i)

variable {k Q : ℕ}

/-- Total fractional aisle space $f_q = \sum_{i=1}^k (u_q^{(i)} - u_{q-1}^{(i)})$ allocated to
demand class `q`. -/
def ClassBasedLayout.classSpace (C : ClassBasedLayout k Q) (q : Fin Q) : ℝ :=
  ∑ i : Fin k, (C.upperBound q.succ i - C.upperBound q.castSucc i)

theorem ClassBasedLayout.classSpace_def (C : ClassBasedLayout k Q) (q : Fin Q) :
    C.classSpace q = ∑ i : Fin k, (C.upperBound q.succ i - C.upperBound q.castSucc i) := by rfl

/-- Total space `C.classSpace q` of every demand class `q` is strictly positive. -/
theorem ClassBasedLayout.classSpace_pos' (C : ClassBasedLayout k Q) (q : Fin Q) :
    0 < C.classSpace q := by exact C.classSpace_pos q

/-- Every cutoff `C.upperBound q i` is nonnegative. -/
theorem ClassBasedLayout.upperBound_nonneg (C : ClassBasedLayout k Q) (q : Fin (Q + 1))
    (i : Fin k) : 0 ≤ C.upperBound q i := by
  rw [← C.upperBound_zero i]
  exact C.upperBound_mono i (Fin.zero_le q)

/-- Every cutoff `C.upperBound q i` is at most `1`. -/
theorem ClassBasedLayout.upperBound_le_one (C : ClassBasedLayout k Q) (q : Fin (Q + 1))
    (i : Fin k) : C.upperBound q i ≤ 1 := by
  rw [← C.upperBound_last i]
  exact C.upperBound_mono i (Fin.le_last q)

/-- For each class `q` and aisle `i`, $u_{q-1}^{(i)} \le u_q^{(i)}$. -/
theorem ClassBasedLayout.upperBound_castSucc_le_succ (C : ClassBasedLayout k Q) (q : Fin Q)
    (i : Fin k) : C.upperBound q.castSucc i ≤ C.upperBound q.succ i := by
  exact C.upperBound_mono i (Fin.castSucc_le_succ q)

/-- Within any single aisle `i`, the class interval lengths $u_q^{(i)} - u_{q-1}^{(i)}$ telescope
to `1`. -/
theorem ClassBasedLayout.sum_upperBound_diff (C : ClassBasedLayout k Q) (i : Fin k) :
    ∑ q : Fin Q, (C.upperBound q.succ i - C.upperBound q.castSucc i) = 1 := by
  let g : ℕ → ℝ := fun n ↦ if hn : n < Q + 1 then C.upperBound ⟨n, hn⟩ i else 0
  have hterm (q : Fin Q) :
      C.upperBound q.succ i - C.upperBound q.castSucc i = g ((q : ℕ) + 1) - g (q : ℕ) := by
    have h1 : (q : ℕ) + 1 < Q + 1 := Nat.succ_lt_succ q.isLt
    have h0 : (q : ℕ) < Q + 1 := Nat.lt_succ_of_lt q.isLt
    simp only [g, h1, h0, ↓reduceDIte]
    rfl
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ g (n + 1) - g n), Finset.sum_range_sub g Q]
  have hQ_lt : Q < Q + 1 := Nat.lt_succ_self Q
  have h0_lt : 0 < Q + 1 := Nat.zero_lt_succ Q
  simp only [g, hQ_lt, h0_lt, ↓reduceDIte]
  have hlast : (⟨Q, hQ_lt⟩ : Fin (Q + 1)) = Fin.last Q := rfl
  have hzero : (⟨0, h0_lt⟩ : Fin (Q + 1)) = 0 := rfl
  rw [hlast, hzero, C.upperBound_last i, C.upperBound_zero i, sub_zero]

/-- Summing total class spaces $f_q$ across all $Q$ classes yields the total aisle space `k`. -/
theorem ClassBasedLayout.sum_classSpace (C : ClassBasedLayout k Q) :
    ∑ q : Fin Q, C.classSpace q = k := by
  simp_rw [ClassBasedLayout.classSpace_def]
  rw [Finset.sum_comm]
  simp_rw [C.sum_upperBound_diff]
  simp

private lemma uniformMeasure_zero_one_Icc_cb :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Icc 0 1) = 1 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]
  norm_num

private lemma sum_smul_restrict_Ioc_apply (C : ClassBasedLayout k Q) (i : Fin k)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (∑ q : Fin Q, ENNReal.ofReal (C.classProb q / C.classSpace q) •
        volume.restrict (Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i))) s =
      ∑ q : Fin Q, ENNReal.ofReal (C.classProb q / C.classSpace q) *
        volume (s ∩ Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i)) := by
  rw [sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs]

private lemma sum_smul_restrict_Ioc_full (C : ClassBasedLayout k Q) (i : Fin k)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : ∀ q : Fin Q, Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i) ⊆ s) :
    (∑ q : Fin Q, ENNReal.ofReal (C.classProb q / C.classSpace q) •
        volume.restrict (Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i))) s =
      ENNReal.ofReal (∑ q : Fin Q,
        C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) /
          C.classSpace q) := by
  rw [sum_smul_restrict_Ioc_apply C i hs]
  have hterm (q : Fin Q) :
      ENNReal.ofReal (C.classProb q / C.classSpace q) *
          volume (s ∩ Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i)) =
        ENNReal.ofReal (C.classProb q *
          (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q) := by
    rw [Set.inter_eq_right.mpr (hsub q), Real.volume_Ioc,
      ← ENNReal.ofReal_mul (div_nonneg (C.classProb_nonneg q) (C.classSpace_pos' q).le)]
    congr 1; ring
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro q _
  exact div_nonneg (mul_nonneg (C.classProb_nonneg q)
    (sub_nonneg.mpr (C.upperBound_castSucc_le_succ q i))) (C.classSpace_pos' q).le

/-- Single-block `StoragePolicy (Fin k)` induced by a `ClassBasedLayout`: aisle `i` has selection
probability $p_i = \sum_q \tilde{p}_q (u_q^{(i)} - u_{q-1}^{(i)}) / f_q$, and conditional pick
depth law proportional to Lebesgue measure weighted by $\tilde{p}_q / f_q$ on each class interval
`(u_{q-1}^{(i)}, u_q^{(i)}]` when $p_i > 0$ (defaulting to `uniformMeasure 0 1` when $p_i = 0$). -/
noncomputable def ClassBasedLayout.toStoragePolicy (C : ClassBasedLayout k Q) :
    StoragePolicy (Fin k) where
  prob i := ∑ q : Fin Q,
    C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q
  locLaw i :=
    if 0 < ∑ q : Fin Q,
        C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q then
      (ENNReal.ofReal (∑ q : Fin Q,
        C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q))⁻¹ •
        ∑ q : Fin Q, ENNReal.ofReal (C.classProb q / C.classSpace q) •
          volume.restrict (Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i))
    else
      TauCeti.Probability.uniformMeasure 0 1
  prob_nonneg i := Finset.sum_nonneg fun q _ ↦
    div_nonneg (mul_nonneg (C.classProb_nonneg q)
      (sub_nonneg.mpr (C.upperBound_castSucc_le_succ q i))) (C.classSpace_pos q).le
  sum_prob := by
    rw [Finset.sum_comm]
    have hq (q : Fin Q) :
        (∑ i : Fin k,
          C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q) =
          C.classProb q := by
      have hfactor : (∑ i : Fin k,
          C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q) =
          (C.classProb q / C.classSpace q) *
            ∑ i : Fin k, (C.upperBound q.succ i - C.upperBound q.castSucc i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, ← C.classSpace_def, div_mul_cancel₀ _ (C.classSpace_pos' q).ne']
    simp_rw [hq]
    exact C.sum_classProb
  isProb_locLaw i := by
    split_ifs with hi
    · refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul,
        sum_smul_restrict_Ioc_full C i MeasurableSet.univ (fun _ _ _ ↦ Set.mem_univ _),
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top]
    · infer_instance
  locLaw_Icc i := by
    split_ifs with hi
    · rw [smul_apply, smul_eq_mul,
        sum_smul_restrict_Ioc_full C i isClosed_Icc.measurableSet fun q y hy ↦
          ⟨(C.upperBound_nonneg q.castSucc i).trans hy.1.le,
            hy.2.trans (C.upperBound_le_one q.succ i)⟩,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top]
    · exact uniformMeasure_zero_one_Icc_cb

@[simp, grind =]
theorem ClassBasedLayout.toStoragePolicy_prob (C : ClassBasedLayout k Q) (i : Fin k) :
    C.toStoragePolicy.prob i =
      ∑ q : Fin Q,
        C.classProb q * (C.upperBound q.succ i - C.upperBound q.castSucc i) / C.classSpace q := by
  rfl

/-- Within-aisle conditional location measure assigned to aisle `i` by a `ClassBasedLayout`:
when $p_i > 0$, it is the normalized mixture of Lebesgue restrictions across class intervals
$(u_{q-1}^{(i)}, u_q^{(i)}]$, defaulting to the uniform measure on $[0, 1]$ when $p_i = 0$. -/
theorem ClassBasedLayout.toStoragePolicy_locLaw (C : ClassBasedLayout k Q) (i : Fin k) :
    C.toStoragePolicy.locLaw i =
      if 0 < C.toStoragePolicy.prob i then
        (ENNReal.ofReal (C.toStoragePolicy.prob i))⁻¹ •
          ∑ q : Fin Q, ENNReal.ofReal (C.classProb q / C.classSpace q) •
            volume.restrict (Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i))
      else
        TauCeti.Probability.uniformMeasure 0 1 := by rfl

/-- Whenever all demand classes have strictly positive arrival probability $\tilde{p}_q > 0$, every
aisle `i` has strictly positive selection probability $p_i > 0$. -/
theorem ClassBasedLayout.toStoragePolicy_prob_pos_of_classProb_pos (C : ClassBasedLayout k Q)
    (hpos : ∀ q, 0 < C.classProb q) (i : Fin k) :
    0 < C.toStoragePolicy.prob i := by
  rw [C.toStoragePolicy_prob]
  have hex : ∃ q : Fin Q, 0 < C.upperBound q.succ i - C.upperBound q.castSucc i := by
    by_contra! hall
    have h0 : ∀ q : Fin Q, C.upperBound q.succ i - C.upperBound q.castSucc i = 0 := fun q ↦
      le_antisymm (hall q) (sub_nonneg.mpr (C.upperBound_castSucc_le_succ q i))
    have hsum := C.sum_upperBound_diff i
    simp [h0] at hsum
  obtain ⟨q, hq⟩ := hex
  exact Finset.sum_pos' (fun r _ ↦ div_nonneg (mul_nonneg (C.classProb_nonneg r)
    (sub_nonneg.mpr (C.upperBound_castSucc_le_succ r i))) (C.classSpace_pos r).le)
    ⟨q, Finset.mem_univ q, div_pos (mul_pos (hpos q) hq) (C.classSpace_pos q)⟩

/-- Piecewise-linear conditional pick-location CDF under `C.toStoragePolicy`: for any aisle `i`
with $p_i > 0$ and any $x \in [u_{q-1}^{(i)}, u_q^{(i)}]$,
$$F_i(x)
  = \frac{1}{p_i}\Biggl(
      \sum_{r < q} \frac{\tilde{p}_r (u_r^{(i)} - u_{r-1}^{(i)})}{f_r}
      + \frac{\tilde{p}_q (x - u_{q-1}^{(i)})}{f_q}
    \Biggr).$$ -/
theorem ClassBasedLayout.toStoragePolicy_locCDF_of_mem_Icc (C : ClassBasedLayout k Q)
    (q : Fin Q) (i : Fin k) (hi : 0 < C.toStoragePolicy.prob i)
    {x : ℝ} (hx : x ∈ Set.Icc (C.upperBound q.castSucc i) (C.upperBound q.succ i)) :
    C.toStoragePolicy.locCDF i x =
      ((∑ r ∈ Finset.Iio q,
          C.classProb r * (C.upperBound r.succ i - C.upperBound r.castSucc i) / C.classSpace r) +
        C.classProb q * (x - C.upperBound q.castSucc i) / C.classSpace q) /
      C.toStoragePolicy.prob i := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  rw [StoragePolicy.locCDF_eq_real, measureReal_def, C.toStoragePolicy_locLaw, ite_eq_left hi,
    smul_apply, smul_eq_mul, sum_smul_restrict_Ioc_apply C i measurableSet_Iic]
  let term (r : Fin Q) : ℝ≥0∞ :=
    ENNReal.ofReal (C.classProb r / C.classSpace r) *
      volume (Set.Iic x ∩ Set.Ioc (C.upperBound r.castSucc i) (C.upperBound r.succ i))
  have hgt_zero (r : Fin Q) (hqr : q < r) : term r = 0 := by
    have hle_cut : C.upperBound q.succ i ≤ C.upperBound r.castSucc i :=
      C.upperBound_mono i (Fin.succ_le_castSucc_iff.mpr hqr)
    have hempty : Set.Iic x ∩ Set.Ioc (C.upperBound r.castSucc i) (C.upperBound r.succ i) = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hyx hy_gt _; linarith
    simp [term, hempty]
  have hlt_eq (r : Fin Q) (hrq : r < q) :
      term r = ENNReal.ofReal
        (C.classProb r * (C.upperBound r.succ i - C.upperBound r.castSucc i) / C.classSpace r) := by
    have hle_cut : C.upperBound r.succ i ≤ C.upperBound q.castSucc i :=
      C.upperBound_mono i (Fin.succ_le_castSucc_iff.mpr hrq)
    have hsub : Set.Ioc (C.upperBound r.castSucc i) (C.upperBound r.succ i) ⊆ Set.Iic x :=
      fun y hy ↦ hy.2.trans (hle_cut.trans hx_lo)
    dsimp [term]
    rw [Set.inter_eq_right.mpr hsub, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (div_nonneg (C.classProb_nonneg r) (C.classSpace_pos' r).le)]
    congr 1; ring
  have heq_q : term q =
      ENNReal.ofReal (C.classProb q * (x - C.upperBound q.castSucc i) / C.classSpace q) := by
    have hinter : Set.Iic x ∩ Set.Ioc (C.upperBound q.castSucc i) (C.upperBound q.succ i) =
        Set.Ioc (C.upperBound q.castSucc i) x := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx_hi⟩⟩
    dsimp [term]
    rw [hinter, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (div_nonneg (C.classProb_nonneg q) (C.classSpace_pos' q).le)]
    congr 1; ring
  have hsum_split : (∑ r : Fin Q, term r) = (∑ r ∈ Finset.Iio q, term r) + term q := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert q (Finset.Iio q))) fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_Iio, not_or, not_lt] at hr
      exact hgt_zero r (lt_of_le_of_ne hr.2 (Ne.symm hr.1))]
    rw [Finset.sum_insert Finset.notMem_Iio_self, add_comm]
  change ((ENNReal.ofReal (C.toStoragePolicy.prob i))⁻¹ * ∑ r : Fin Q, term r).toReal = _
  have hsum_nn : ∀ r ∈ Finset.Iio q,
      0 ≤ C.classProb r * (C.upperBound r.succ i - C.upperBound r.castSucc i) / C.classSpace r :=
    fun r _ ↦ div_nonneg (mul_nonneg (C.classProb_nonneg r)
      (sub_nonneg.mpr (C.upperBound_castSucc_le_succ r i))) (C.classSpace_pos' r).le
  have hq_nn : 0 ≤ C.classProb q * (x - C.upperBound q.castSucc i) / C.classSpace q :=
    div_nonneg (mul_nonneg (C.classProb_nonneg q) (sub_nonneg.mpr hx_lo)) (C.classSpace_pos' q).le
  rw [hsum_split, Finset.sum_congr rfl fun r hr ↦ hlt_eq r (Finset.mem_Iio.mp hr), heq_q,
    ← ENNReal.ofReal_sum_of_nonneg hsum_nn,
    ← ENNReal.ofReal_add (Finset.sum_nonneg hsum_nn) hq_nn,
    ← ENNReal.ofReal_inv_of_pos hi, ← ENNReal.ofReal_mul (inv_nonneg.mpr hi.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hi.le)
      (add_nonneg (Finset.sum_nonneg hsum_nn) hq_nn)), inv_mul_eq_div]

end ClassBasedLayout

/-! ### 2-class storage layout specialization -/

section TwoClassSpecialization

/-- Two-class warehouse storage layout over `k` aisles with demand probabilities `p1`, `p2`
(`p1 + p2 = 1`) and class-1 upper cutoff vector `u1 : Fin k → ℝ` (`0 ≤ u1 i ≤ 1`,
`0 < ∑ i, u1 i`, `0 < ∑ i, (1 - u1 i)`). -/
def twoClassLayout {k : ℕ} (hk : 0 < k) (p1 p2 : ℝ) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hsum : p1 + p2 = 1) (u1 : Fin k → ℝ) (hu0 : ∀ i, 0 ≤ u1 i) (hu1 : ∀ i, u1 i ≤ 1)
    (hf1 : 0 < ∑ i, u1 i) (hf2 : 0 < ∑ i, (1 - u1 i)) : ClassBasedLayout k 2 where
  hk := hk
  hQ := by decide
  classProb := ![p1, p2]
  classProb_nonneg q := by fin_cases q <;> assumption
  sum_classProb := by rw [Fin.sum_univ_two]; exact hsum
  upperBound := ![fun _ ↦ 0, u1, fun _ ↦ 1]
  upperBound_zero _ := rfl
  upperBound_last _ := rfl
  upperBound_mono i a b hab := by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact hu0 i
    · exact zero_le_one
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact hu1 i
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl
  classSpace_pos q := by
    fin_cases q
    · simpa [sub_zero] using hf1
    · exact hf2

@[simp]
theorem twoClassLayout_classSpace_zero {k : ℕ} (hk : 0 < k) (p1 p2 : ℝ)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p1 + p2 = 1) (u1 : Fin k → ℝ)
    (hu0 : ∀ i, 0 ≤ u1 i) (hu1 : ∀ i, u1 i ≤ 1)
    (hf1 : 0 < ∑ i, u1 i) (hf2 : 0 < ∑ i, (1 - u1 i)) :
    (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).classSpace 0 = ∑ i, u1 i := by
  simp [ClassBasedLayout.classSpace_def, twoClassLayout]

@[simp]
theorem twoClassLayout_classSpace_one {k : ℕ} (hk : 0 < k) (p1 p2 : ℝ)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p1 + p2 = 1) (u1 : Fin k → ℝ)
    (hu0 : ∀ i, 0 ≤ u1 i) (hu1 : ∀ i, u1 i ≤ 1)
    (hf1 : 0 < ∑ i, u1 i) (hf2 : 0 < ∑ i, (1 - u1 i)) :
    (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).classSpace 1 = ∑ i, (1 - u1 i) := by
  simp [ClassBasedLayout.classSpace_def, twoClassLayout]

/-- Per-aisle selection probability $p_i = \tilde{p}_1 (u_1^{(i)} / f_1) +
\tilde{p}_2 ((1 - u_1^{(i)}) / f_2)$ under the 2-class storage policy. -/
theorem twoClassLayout_prob {k : ℕ} (hk : 0 < k) (p1 p2 : ℝ)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p1 + p2 = 1) (u1 : Fin k → ℝ)
    (hu0 : ∀ i, 0 ≤ u1 i) (hu1 : ∀ i, u1 i ≤ 1)
    (hf1 : 0 < ∑ i, u1 i) (hf2 : 0 < ∑ i, (1 - u1 i)) (i : Fin k) :
    (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).toStoragePolicy.prob i =
      p1 * (u1 i / ∑ j, u1 j) + p2 * ((1 - u1 i) / ∑ j, (1 - u1 j)) := by
  rw [ClassBasedLayout.toStoragePolicy_prob, Fin.sum_univ_two,
    twoClassLayout_classSpace_zero, twoClassLayout_classSpace_one]
  simp only [twoClassLayout, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two,
    Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_zero]
  ring

/-- Two-branch piecewise-linear conditional CDF $F_i(x)$ on `[0, 1]` under the 2-class storage
policy. -/
theorem twoClassLayout_locCDF {k : ℕ} (hk : 0 < k) (p1 p2 : ℝ)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hsum : p1 + p2 = 1) (u1 : Fin k → ℝ)
    (hu0 : ∀ i, 0 ≤ u1 i) (hu1 : ∀ i, u1 i ≤ 1)
    (hf1 : 0 < ∑ i, u1 i) (hf2 : 0 < ∑ i, (1 - u1 i)) (i : Fin k)
    (hi : 0 < (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).toStoragePolicy.prob i)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).toStoragePolicy.locCDF i x =
      if x < u1 i then
        (p1 / (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).toStoragePolicy.prob i) *
          (x / ∑ j, u1 j)
      else
        (p1 / (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).toStoragePolicy.prob i) *
          (u1 i / ∑ j, u1 j) +
        (p2 / (twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2).toStoragePolicy.prob i) *
          ((x - u1 i) / ∑ j, (1 - u1 j)) := by
  let C := twoClassLayout hk p1 p2 hp1 hp2 hsum u1 hu0 hu1 hf1 hf2
  change C.toStoragePolicy.locCDF i x = _
  split_ifs with hlt
  · have hx0 : x ∈ Set.Icc (C.upperBound (0 : Fin 2).castSucc i)
        (C.upperBound (0 : Fin 2).succ i) := ⟨hx.1, hlt.le⟩
    rw [C.toStoragePolicy_locCDF_of_mem_Icc 0 i hi hx0]
    have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := rfl
    rw [hIio0, Finset.sum_empty, zero_add]
    dsimp [C]
    rw [twoClassLayout_classSpace_zero]
    simp only [twoClassLayout, Matrix.cons_val_zero, sub_zero]
    ring
  · have hx1 : x ∈ Set.Icc (C.upperBound (1 : Fin 2).castSucc i)
        (C.upperBound (1 : Fin 2).succ i) := ⟨not_lt.mp hlt, hx.2⟩
    rw [C.toStoragePolicy_locCDF_of_mem_Icc 1 i hi hx1]
    have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by ext r; fin_cases r <;> decide
    rw [hIio1, Finset.sum_singleton]
    dsimp [C]
    rw [twoClassLayout_classSpace_zero, twoClassLayout_classSpace_one]
    simp only [twoClassLayout, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    ring

end TwoClassSpecialization

/-! ### Analytical class-by-class exponential integral decomposition -/

section AnalyticalIntegral

variable {k Q : ℕ}

/-- Linear slope $b_q = \lambda \Phi_P(s) (\tilde{p}_q / f_q) - 2 l s / v$ of the affine exponent
inside the per-aisle LST integral on class `q`'s subinterval. -/
noncomputable def ClassBasedLayout.aisleExpSlope (C : ClassBasedLayout k Q)
    (l v lam : ℝ) (μP : Measure ℝ) (q : Fin Q) (s : ℝ) : ℝ :=
  lam * laplaceStieltjes μP s * (C.classProb q / C.classSpace q) - 2 * l * s / v

theorem ClassBasedLayout.aisleExpSlope_def (C : ClassBasedLayout k Q)
    (l v lam : ℝ) (μP : Measure ℝ) (q : Fin Q) (s : ℝ) :
    C.aisleExpSlope l v lam μP q s =
      lam * laplaceStieltjes μP s * (C.classProb q / C.classSpace q) - 2 * l * s / v := by rfl

/-- Constant intercept $a_q^{(i)}$ of the affine exponent inside the per-aisle LST integral on
class `q`'s subinterval in aisle `i`. -/
noncomputable def ClassBasedLayout.aisleExpIntercept (C : ClassBasedLayout k Q)
    (lam : ℝ) (μP : Measure ℝ) (q : Fin Q) (i : Fin k) (s : ℝ) : ℝ :=
  lam * laplaceStieltjes μP s *
    ((∑ r ∈ Finset.Iio q,
        C.classProb r * (C.upperBound r.succ i - C.upperBound r.castSucc i) / C.classSpace r) -
      C.classProb q * C.upperBound q.castSucc i / C.classSpace q)

theorem ClassBasedLayout.aisleExpIntercept_def (C : ClassBasedLayout k Q)
    (lam : ℝ) (μP : Measure ℝ) (q : Fin Q) (i : Fin k) (s : ℝ) :
    C.aisleExpIntercept lam μP q i s =
      lam * laplaceStieltjes μP s *
        ((∑ r ∈ Finset.Iio q,
            C.classProb r * (C.upperBound r.succ i - C.upperBound r.castSucc i) / C.classSpace r) -
          C.classProb q * C.upperBound q.castSucc i / C.classSpace q) := by rfl

/-- Closed-form antiderivative evaluation of $\int_{u_{q-1}^{(i)}}^{u_q^{(i)}} \exp(a_q^{(i)} +
b_q x)\, dx$ for class `q` in aisle `i`. -/
noncomputable def ClassBasedLayout.classIntervalIntegral (C : ClassBasedLayout k Q)
    (l v lam : ℝ) (μP : Measure ℝ) (q : Fin Q) (i : Fin k) (s : ℝ) : ℝ :=
  if C.aisleExpSlope l v lam μP q s = 0 then
    Real.exp (C.aisleExpIntercept lam μP q i s) *
      (C.upperBound q.succ i - C.upperBound q.castSucc i)
  else
    (Real.exp (C.aisleExpIntercept lam μP q i s +
        C.aisleExpSlope l v lam μP q s * C.upperBound q.succ i) -
      Real.exp (C.aisleExpIntercept lam μP q i s +
        C.aisleExpSlope l v lam μP q s * C.upperBound q.castSucc i)) /
      C.aisleExpSlope l v lam μP q s

theorem ClassBasedLayout.classIntervalIntegral_def (C : ClassBasedLayout k Q)
    (l v lam : ℝ) (μP : Measure ℝ) (q : Fin Q) (i : Fin k) (s : ℝ) :
    C.classIntervalIntegral l v lam μP q i s =
      if C.aisleExpSlope l v lam μP q s = 0 then
        Real.exp (C.aisleExpIntercept lam μP q i s) *
          (C.upperBound q.succ i - C.upperBound q.castSucc i)
      else
        (Real.exp (C.aisleExpIntercept lam μP q i s +
            C.aisleExpSlope l v lam μP q s * C.upperBound q.succ i) -
          Real.exp (C.aisleExpIntercept lam μP q i s +
            C.aisleExpSlope l v lam μP q s * C.upperBound q.castSucc i)) /
          C.aisleExpSlope l v lam μP q s := by rfl

private lemma intervalIntegral_exp_affine (a b u0 u1 : ℝ) :
    ∫ x in u0..u1, Real.exp (a + b * x) =
      if b = 0 then Real.exp a * (u1 - u0)
      else (Real.exp (a + b * u1) - Real.exp (a + b * u0)) / b := by
  split_ifs with hb
  · simp [hb, mul_comm (u1 - u0)]
  · have hderiv : ∀ x ∈ Set.uIcc u0 u1,
        HasDerivAt (fun t ↦ Real.exp (a + b * t) / b) (Real.exp (a + b * x)) x := fun x _ ↦ by
      have hd1 : HasDerivAt (fun t ↦ a + b * t) b x := by
        simpa using ((hasDerivAt_id x).const_mul b).const_add a
      convert hd1.exp.div_const b using 1
      exact (mul_div_cancel_right₀ _ hb).symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable u0 u1)]
    ring

/-- Analytical class-by-class decomposition of the `[0, 1]` integral appearing in
`singleBlockAisleSubLST`: for any `C : ClassBasedLayout k Q` and aisle `i` with $p_i > 0$,
splitting `[0, 1]` across the $Q$ class subintervals $[u_{q-1}^{(i)}, u_q^{(i)}]$ reduces the
integral to a finite sum of closed-form exponential expressions. -/
theorem classBased_aisleIntegral_eq_sum (C : ClassBasedLayout k Q)
    (l v lam : ℝ) (μP : Measure ℝ) (i : Fin k) (hi : 0 < C.toStoragePolicy.prob i) (s : ℝ) :
    (∫ x in (0 : ℝ)..1,
        Real.exp (-(2 * l * s / v) * x +
          lam * C.toStoragePolicy.prob i * laplaceStieltjes μP s *
            C.toStoragePolicy.locCDF i x)) =
      ∑ q : Fin Q, C.classIntervalIntegral l v lam μP q i s := by
  let f : ℝ → ℝ := fun x ↦
    Real.exp (-(2 * l * s / v) * x +
      lam * C.toStoragePolicy.prob i * laplaceStieltjes μP s * C.toStoragePolicy.locCDF i x)
  have hpiece_eq (q : Fin Q) :
      ∀ x ∈ Set.uIcc (C.upperBound q.castSucc i) (C.upperBound q.succ i),
        f x = Real.exp (C.aisleExpIntercept lam μP q i s +
          C.aisleExpSlope l v lam μP q s * x) := by
    intro x hx
    rw [Set.uIcc_of_le (C.upperBound_castSucc_le_succ q i)] at hx
    dsimp [f]
    rw [C.toStoragePolicy_locCDF_of_mem_Icc q i hi hx, C.aisleExpIntercept_def,
      C.aisleExpSlope_def]
    congr 1
    have hp_ne : C.toStoragePolicy.prob i ≠ 0 := hi.ne'
    field_simp [hp_ne]
    ring
  have hpiece_intble (q : Fin Q) :
      IntervalIntegrable f volume (C.upperBound q.castSucc i) (C.upperBound q.succ i) := by
    have hcont : Continuous (fun x ↦ Real.exp (C.aisleExpIntercept lam μP q i s +
        C.aisleExpSlope l v lam μP q s * x)) := by fun_prop
    refine (hcont.intervalIntegrable _ _).congr ?_
    intro x hx
    exact (hpiece_eq q x (Set.uIoc_subset_uIcc hx)).symm
  let g : ℕ → ℝ := fun m ↦ if hm : m < Q + 1 then C.upperBound ⟨m, hm⟩ i else 1
  have hg_intble : ∀ m < Q, IntervalIntegrable f volume (g m) (g (m + 1)) := by
    intro m hm
    have hm0 : m < Q + 1 := Nat.lt_succ_of_lt hm
    have hm1 : m + 1 < Q + 1 := Nat.succ_lt_succ hm
    simp only [g, hm0, hm1, ↓reduceDIte]
    exact hpiece_intble ⟨m, hm⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hg_intble
  have hg0 : g 0 = 0 := by
    have h0 : 0 < Q + 1 := Nat.zero_lt_succ Q
    simp only [g, h0, ↓reduceDIte]; exact C.upperBound_zero i
  have hgQ : g Q = 1 := by
    have hQ1 : Q < Q + 1 := Nat.lt_succ_self Q
    simp only [g, hQ1, ↓reduceDIte]; exact C.upperBound_last i
  rw [hg0, hgQ] at hadj
  change ∫ x in (0 : ℝ)..1, f x = _
  rw [← hadj, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq0 : (q : ℕ) < Q + 1 := Nat.lt_succ_of_lt q.isLt
  have hq1 : (q : ℕ) + 1 < Q + 1 := Nat.succ_lt_succ q.isLt
  simp only [g, hq0, hq1, ↓reduceDIte]
  have hcast : (⟨(q : ℕ), hq0⟩ : Fin (Q + 1)) = q.castSucc := rfl
  have hsucc : (⟨(q : ℕ) + 1, hq1⟩ : Fin (Q + 1)) = q.succ := rfl
  rw [hcast, hsucc, intervalIntegral.integral_congr (hpiece_eq q),
    intervalIntegral_exp_affine, C.classIntervalIntegral_def]

/-- Closed-form evaluation of `singleBlockAisleSubLST` for a `ClassBasedLayout` in any aisle `i`
with $p_i > 0$. -/
theorem singleBlockAisleSubLST_classBased (C : ClassBasedLayout k Q)
    (l w_a v lam : ℝ) (μP : Measure ℝ) (i : Fin k) (hi : 0 < C.toStoragePolicy.prob i) (s : ℝ) :
    singleBlockAisleSubLST l w_a v lam C.toStoragePolicy μP i s =
      Real.exp (-lam * C.toStoragePolicy.prob i - 2 * w_a * s / v) *
        (Real.exp (lam * C.toStoragePolicy.prob i * laplaceStieltjes μP s - 2 * l * s / v) +
          (2 * l * s / v) * ∑ q : Fin Q, C.classIntervalIntegral l v lam μP q i s) := by
  rw [singleBlockAisleSubLST_def, classBased_aisleIntegral_eq_sum C l v lam μP i hi s]

end AnalyticalIntegral

/-! ### Mirrored 2-block storage policy and Section 4 3-class benchmark -/

section MirroredAndSection4

/-- Mirrored 2-block warehouse storage policy associated to a single-block policy
`S : StoragePolicy (Fin k)`: each sub-aisle `(i, j)` receives half of aisle `i`'s selection
probability ($p_{i,j} = p_i / 2$) and the same fractional distance distribution `S.locLaw i`
measured from the middle cross-aisle. -/
noncomputable def mirroredTwoBlockPolicy {k : ℕ} (S : StoragePolicy (Fin k)) :
    StoragePolicy (Fin k × Fin 2) where
  prob z := S.prob z.1 / 2
  locLaw z := S.locLaw z.1
  prob_nonneg z := div_nonneg (S.prob_nonneg z.1) zero_le_two
  sum_prob := by
    rw [Fintype.sum_prod_type]
    have hpair (i : Fin k) : ∑ b : Fin 2, S.prob i / 2 = S.prob i := by
      rw [Fin.sum_univ_two]; ring
    simp_rw [hpair]
    exact S.sum_prob
  isProb_locLaw z := S.isProb_locLaw z.1
  locLaw_Icc z := S.locLaw_Icc z.1

@[simp, grind =]
theorem mirroredTwoBlockPolicy_prob {k : ℕ} (S : StoragePolicy (Fin k)) (z : Fin k × Fin 2) :
    (mirroredTwoBlockPolicy S).prob z = S.prob z.1 / 2 := by rfl

@[simp, grind =]
theorem mirroredTwoBlockPolicy_locLaw {k : ℕ} (S : StoragePolicy (Fin k)) (z : Fin k × Fin 2) :
    (mirroredTwoBlockPolicy S).locLaw z = S.locLaw z.1 := by rfl

@[simp, grind =]
theorem mirroredTwoBlockPolicy_locCDF {k : ℕ} (S : StoragePolicy (Fin k)) (z : Fin k × Fin 2)
    (x : ℝ) : (mirroredTwoBlockPolicy S).locCDF z x = S.locCDF z.1 x := by
  rw [StoragePolicy.locCDF_def, StoragePolicy.locCDF_def, mirroredTwoBlockPolicy_locLaw]

/-- Under `mirroredTwoBlockPolicy S`, each sub-aisle transform `twoBlockSubAisleLST` coincides with
`singleBlockAisleSubLST` at half the aisle length $l / 2$, half the cross-aisle width $w_a / 2$,
and half the arrival rate $\lambda / 2$. -/
theorem twoBlockSubAisleLST_mirrored_eq_singleBlock {k : ℕ} (S : StoragePolicy (Fin k))
    (l w_a v lam : ℝ) (μP : Measure ℝ) (i : Fin k) (j : Fin 2) (s : ℝ) :
    twoBlockSubAisleLST l w_a v lam (mirroredTwoBlockPolicy S) μP i j s =
      singleBlockAisleSubLST (l / 2) (w_a / 2) v (lam / 2) S μP i s := by
  simp_rw [twoBlockSubAisleLST_def, singleBlockAisleSubLST_def, mirroredTwoBlockPolicy_prob,
    mirroredTwoBlockPolicy_locCDF]
  have h1 : -(lam / 2) * S.prob i - 2 * (w_a / 2) * s / v =
      -lam * (S.prob i / 2) - w_a * s / v := by ring
  have h2 : (lam / 2) * S.prob i * laplaceStieltjes μP s - 2 * (l / 2) * s / v =
      lam * (S.prob i / 2) * laplaceStieltjes μP s - l * s / v := by ring
  have h3 : 2 * (l / 2) * s / v = l * s / v := by ring
  have h4 : lam * (S.prob i / 2) = lam / 2 * S.prob i := by ring
  simp_rw [h1, h2, h3, h4]

/-- Concrete 15-aisle, 3-class staircase layout realizing Section 4's numerical benchmark
specification: $50\% / 30\% / 20\%$ class demand probabilities (`![1 / 2, 3 / 10, 1 / 5]`) and
$20\% / 30\% / 50\%$ warehouse space allocation (`classSpace = ![3, 9 / 2, 15 / 2]` out of `15`),
with monotone front-left-concentrated class cutoffs containing empty, partial, and full aisle
ranges. -/
noncomputable def section4ThreeClassLayout : ClassBasedLayout 15 3 where
  hk := by decide
  hQ := by decide
  classProb := ![1 / 2, 3 / 10, 1 / 5]
  classProb_nonneg q := by fin_cases q <;> norm_num
  sum_classProb := by simp [Fin.sum_univ_three]; norm_num
  upperBound :=
    ![fun _ ↦ 0,
      fun i ↦ if (i : ℕ) < 3 then 3 / 4 else if (i : ℕ) < 6 then 1 / 4 else 0,
      fun i ↦ if (i : ℕ) < 6 then 1 else if (i : ℕ) < 9 then 1 / 2 else 0,
      fun _ ↦ 1]
  upperBound_zero _ := rfl
  upperBound_last _ := rfl
  upperBound_mono i a b hab := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num
  classSpace_pos q := by
    fin_cases q <;> simp [Fin.sum_univ_castSucc] <;> norm_num

@[simp]
theorem section4ThreeClassLayout_classSpace_zero :
    section4ThreeClassLayout.classSpace 0 = 3 := by
  simp [ClassBasedLayout.classSpace_def, section4ThreeClassLayout, Fin.sum_univ_castSucc]
  norm_num

@[simp]
theorem section4ThreeClassLayout_classSpace_one :
    section4ThreeClassLayout.classSpace 1 = 9 / 2 := by
  simp [ClassBasedLayout.classSpace_def, section4ThreeClassLayout, Fin.sum_univ_castSucc]
  norm_num

@[simp]
theorem section4ThreeClassLayout_classSpace_two :
    section4ThreeClassLayout.classSpace 2 = 15 / 2 := by
  simp [ClassBasedLayout.classSpace_def, section4ThreeClassLayout, Fin.sum_univ_castSucc]
  norm_num

/-- Every aisle in `section4ThreeClassLayout` has strictly positive item selection probability. -/
theorem section4ThreeClassLayout_prob_pos (i : Fin 15) :
    0 < section4ThreeClassLayout.toStoragePolicy.prob i := by
  exact section4ThreeClassLayout.toStoragePolicy_prob_pos_of_classProb_pos
    (fun q ↦ by fin_cases q <;> simp [section4ThreeClassLayout]) i

private lemma expMeasure_one_fifth_Ici_cb : expMeasure (1 / 5) (Set.Ici 0) = 1 := by
  have _ : IsProbabilityMeasure (expMeasure (1 / 5)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  exact (mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mp
    ((TauCeti.Probability.ae_pos_expMeasure (1 / 5)).mono fun _ hx ↦ hx.le)

/-- Single-block total order picking time Laplace-Stieltjes transform on the Section 4 3-class
warehouse benchmark ($k = 15$, $Q = 3$, $l = 20$, $w_a = 5 / 2$, $v = 83 / 100$, $\lambda = 10$,
$\mu_P = \mathrm{Exp}(1/5)$). -/
theorem lst_singleBlockTotalTime_section4ThreeClass {s : ℝ} (hs : 0 ≤ s) :
    let S := section4ThreeClassLayout.toStoragePolicy
    let P := canonicalOrderMeasure 10 S (expMeasure (1 / 5))
    rvLST (singleBlockTotalTime 20 (5 / 2) (83 / 100)
        canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime) P s =
      Real.exp (-10) + ∑ i : Fin 15, Real.exp (-10 * ∑ m ∈ Finset.Ioi i, S.prob m) *
        (Real.exp (2 * (5 / 2) * s / (83 / 100)) *
            singleBlockAisleSubLST 20 (5 / 2) (83 / 100) 10 S (expMeasure (1 / 5)) i s -
          Real.exp (-10 * S.prob i)) *
        ∏ m ∈ Finset.Iio i,
          singleBlockAisleSubLST 20 (5 / 2) (83 / 100) 10 S (expMeasure (1 / 5)) m s := by
  intro S P
  have _ : IsProbabilityMeasure (expMeasure (1 / 5)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hproc : IsOrderArrivalProcess 10 S (expMeasure (1 / 5))
      canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime P :=
    isOrderArrivalProcess_canonical (by norm_num) S (expMeasure (1 / 5)) expMeasure_one_fifth_Ici_cb
  exact lst_singleBlockTotalTime hproc (by norm_num) (by norm_num) hs

/-- 2-block total order picking time Laplace-Stieltjes transform on the mirrored Section 4 3-class
warehouse benchmark ($k = 15$, $Q = 3$, $l = 20$, $w_a = 5 / 2$, $v = 83 / 100$, $\lambda = 10$,
$\mu_P = \mathrm{Exp}(1/5)$), expressed via the squared single-block class-based aisle transform at
$(l / 2, w_a / 2, \lambda / 2) = (10, 5 / 4, 5)$. -/
theorem lst_twoBlockTotalTime_section4ThreeClass {s : ℝ} (hs : 0 ≤ s) :
    let S := section4ThreeClassLayout.toStoragePolicy
    let S2 := mirroredTwoBlockPolicy S
    let P := canonicalOrderMeasure 10 S2 (expMeasure (1 / 5))
    rvLST (twoBlockTotalTime 20 (5 / 2) (83 / 100)
        canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime) P s =
      Real.exp (-10) + ∑ i : Fin 15,
        (Real.exp (2 * (5 / 2) * s / (83 / 100)) *
            (singleBlockAisleSubLST 10 (5 / 4) (83 / 100) 5 S (expMeasure (1 / 5)) i s) ^ 2 -
          Real.exp (-10 * S.prob i)) *
        Real.exp (-10 * ∑ m ∈ Finset.Ioi i, S.prob m) *
        ∏ m ∈ Finset.Iio i,
          (singleBlockAisleSubLST 10 (5 / 4) (83 / 100) 5 S (expMeasure (1 / 5)) m s) ^ 2 := by
  intro S S2 P
  have _ : IsProbabilityMeasure (expMeasure (1 / 5)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hproc : IsOrderArrivalProcess 10 S2 (expMeasure (1 / 5))
      canonicalOrderSize canonicalSubAisle canonicalDepth canonicalPickTime P :=
    isOrderArrivalProcess_canonical (by norm_num) S2 (expMeasure (1 / 5))
      expMeasure_one_fifth_Ici_cb
  rw [lst_twoBlockTotalTime hproc (by norm_num) (by norm_num) hs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp_sum (m : Fin 15) : S2.prob (m, 0) + S2.prob (m, 1) = S.prob m := by
    dsimp [S2]; rw [mirroredTwoBlockPolicy_prob, mirroredTwoBlockPolicy_prob]; ring
  have hsub (m : Fin 15) (j : Fin 2) :
      twoBlockSubAisleLST 20 (5 / 2) (83 / 100) 10 S2 (expMeasure (1 / 5)) m j s =
        singleBlockAisleSubLST 10 (5 / 4) (83 / 100) 5 S (expMeasure (1 / 5)) m s := by
    dsimp [S2]
    rw [twoBlockSubAisleLST_mirrored_eq_singleBlock]
    norm_num
  simp_rw [hp_sum, hsub, ← sq]
  ring

end MirroredAndSection4

end Papers.arxiv_2207_12695
