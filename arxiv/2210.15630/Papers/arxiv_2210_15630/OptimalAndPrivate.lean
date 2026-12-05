module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remy Scholler, Jean-Francois Couchot,
   Oumaima Alaoui-Ismaili, Denis Renaud, Eric Ballot, "In-stream Probabilistic Cardinality
   Estimation for Bloom Filters", arXiv:2210.15630, https://arxiv.org/abs/2210.15630. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_15630.CountingError
public import Papers.arxiv_2210_15630.FalsePositive
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Setting, Private Batch-Initialization Variant, and Joint Witnesses

This module formalizes Section 3.2.3 (optimal hash count `k_opt` and upper bound on expected
counting error, `main.tex:399-427`) and Section 4.3 (private batch-initialization variant and
monotonicity of counting gain in batch size `b`, `main.tex:570-588`) of Scholler, Couchot,
Alaoui-Ismaili, Renaud, and Ballot, *In-stream Probabilistic Cardinality Estimation for Bloom
Filters* (`arXiv:2210.15630`), together with the canonical product probability space and concrete
non-degenerate Bloom-filter joint-satisfiability witnesses.

## Main definitions

- `Papers.arxiv_2210_15630.inclusiveCountingErrorSum`: the inclusive sum
  `∑_{r=0}^{s_max} t_r / (1 - t_r)` written in `main.tex:406,421` (contrasted with
  `totalCountingErrorMean`, which stops at `s_max - 1` per `main.tex:246,302,380`).
- `Papers.arxiv_2210_15630.batchInitTotalCountingErrorMean`,
  `Papers.arxiv_2210_15630.batchInitTotalCountingErrorVar`, and
  `Papers.arxiv_2210_15630.batchInitCountingGain`: mean, variance, and precision gain for the
  private batch-initialization variant of Section 4.3 (`main.tex:583-587`).
- `Papers.arxiv_2210_15630.streamingJointMeasure`: canonical infinite product probability space
  realizing mutually independent pairs `(X_r, T_r) ~ jointErrorWaitingMeasure (p r) (t r)`.

## Main results

- `exists_optimalHashCount_approx` and `exists_optimalHashCount_exact`: existence of an optimal
  hash count `k_opt ∈ [1, m]` minimizing `E(N_{s_max}) - s_max` (`main.tex:405-408`).
- `totalCountingErrorMean_le_mul_max`, `totalCountingErrorMean_le_pred_mul_max`, and
  `inclusiveCountingErrorSum_le_mul_max`: expected counting error upper bounds (`main.tex:421`).
- `inclusiveCountingErrorSum_ne_totalCountingErrorMean` and
  `inclusiveCountingErrorSum_ne_totalCountingErrorMean_approx_witness`: formalization-note witness
  recording the off-by-one upper-index discrepancy between `main.tex:406,421` and
  `main.tex:246,302,380`.
- `integral_batchInitTotalCountingError`, `variance_batchInitTotalCountingError`,
  `batchInitTotalCountingErrorMean_le`, `batchInitTotalCountingErrorVar_le`, and
  `batchInitCountingGain_mono`: exact moments and error reduction for Section 4.3
  (`main.tex:583-587`).
- `joint_nonvacuity_approx_bloom_witness` and `joint_nonvacuity_exact_bloom_witness`: concrete
  non-degenerate joint-satisfiability witnesses on `m = 8, k = 2, s = 3` Bloom filters.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace Papers.arxiv_2210_15630

/-! ### Section 3.2.3: Optimal Setting and Upper Bounds on Expected Counting Error -/

/-- Existence of an optimal integer hash count `k_opt ∈ [1, m]` minimizing the mean counting error
`E(N_{s_max}) - s_max = E(S_{s_max})` under the exponential approximation `t̃_s`
(Section 3.2.3, `main.tex:405-408`). -/
theorem exists_optimalHashCount_approx {m : ℕ} (hm : 1 ≤ m) (s_max : ℕ) :
    ∃ k_opt ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      totalCountingErrorMean (approxFalsePositiveProb m k_opt) s_max ≤
        totalCountingErrorMean (approxFalsePositiveProb m k) s_max := by
  have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  exact Finset.exists_min_image (Finset.Icc 1 m)
    (fun k ↦ totalCountingErrorMean (approxFalsePositiveProb m k) s_max) hne

/-- Existence of an optimal integer hash count `k_opt ∈ [1, m]` minimizing the mean counting error
`E(N_{s_max}) - s_max = E(S_{s_max})` under the exact false-positive probability `t_s`
(Section 3.2.3, `main.tex:405-408`). -/
theorem exists_optimalHashCount_exact {m : ℕ} (hm : 1 ≤ m) (s_max : ℕ) :
    ∃ k_opt ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      totalCountingErrorMean (exactFalsePositiveProb m k_opt) s_max ≤
        totalCountingErrorMean (exactFalsePositiveProb m k) s_max := by
  have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  exact Finset.exists_min_image (Finset.Icc 1 m)
    (fun k ↦ totalCountingErrorMean (exactFalsePositiveProb m k) s_max) hne

/-- Sharper upper bound on expected counting error `E(S_{s_max}) = ∑_{r=1}^{s_max-1} t_r/(1-t_r)`
when `t` is monotone nondecreasing and `t (s_max - 1) < 1`:
`E(S_{s_max}) ≤ (s_max - 1) * t_{s_max - 1} / (1 - t_{s_max - 1})`. -/
theorem totalCountingErrorMean_le_pred_mul_max {t : ℕ → ℝ} {s_max : ℕ}
    (hs : 1 ≤ s_max) (hmono : Monotone t) (ht_lt : t (s_max - 1) < 1) :
    totalCountingErrorMean t s_max ≤
      ((s_max - 1 : ℕ) : ℝ) * countingErrorMean (t (s_max - 1)) := by
  rw [totalCountingErrorMean_eq_sum_Ico]
  calc
    ∑ r ∈ Finset.Ico 1 s_max, countingErrorMean (t r)
      ≤ ∑ _r ∈ Finset.Ico 1 s_max, countingErrorMean (t (s_max - 1)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hle : r ≤ s_max - 1 := by
          have := (Finset.mem_Ico.mp hr).2
          omega
        exact countingErrorMean_mono (hmono hle) ht_lt
    _ = ((s_max - 1 : ℕ) : ℝ) * countingErrorMean (t (s_max - 1)) := by
        simp [Nat.card_Ico]

/-- **Upper bound on expected total counting error** (Section 3.2.3, `main.tex:421-424`):
when `t` is monotone nondecreasing with `0 ≤ t s_max < 1`,
`E(S_{s_max}) ≤ s_max * t_{s_max} / (1 - t_{s_max})`. -/
theorem totalCountingErrorMean_le_mul_max {t : ℕ → ℝ} {s_max : ℕ}
    (hmono : Monotone t) (ht0 : 0 ≤ t s_max) (ht1 : t s_max < 1) :
    totalCountingErrorMean t s_max ≤ (s_max : ℝ) * countingErrorMean (t s_max) := by
  cases s_max with
  | zero => rw [totalCountingErrorMean_zero]; simp
  | succ s =>
    have hpred := totalCountingErrorMean_le_pred_mul_max (t := t) (s_max := s + 1)
      (Nat.succ_pos s) hmono (lt_of_le_of_lt (hmono (Nat.le_succ s)) ht1)
    have hle1 : countingErrorMean (t s) ≤ countingErrorMean (t (s + 1)) :=
      countingErrorMean_mono (hmono (Nat.le_succ s)) ht1
    have hnonneg : 0 ≤ countingErrorMean (t (s + 1)) := countingErrorMean_nonneg ht0 ht1
    have hs_cast : (((s + 1 - 1 : ℕ) : ℝ)) = (s : ℝ) := by simp
    rw [hs_cast, Nat.add_sub_cancel] at hpred
    calc
      totalCountingErrorMean t (s + 1)
        ≤ (s : ℝ) * countingErrorMean (t s) := hpred
      _ ≤ (s : ℝ) * countingErrorMean (t (s + 1)) :=
          mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg s)
      _ ≤ ((s + 1 : ℕ) : ℝ) * countingErrorMean (t (s + 1)) := by
          push_cast
          nlinarith

/-- Specialization of the expected counting error upper bound (`main.tex:421`) to the exponential
approximation `t̃_s` (`m ≥ 1, k ≥ 1`). -/
theorem totalCountingErrorMean_approx_le_mul_max {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (s_max : ℕ) :
    totalCountingErrorMean (approxFalsePositiveProb m k) s_max ≤
      (s_max : ℝ) * countingErrorMean (approxFalsePositiveProb m k s_max) :=
  totalCountingErrorMean_le_mul_max (approxFalsePositiveProb_strictMono hm hk).monotone
    (approxFalsePositiveProb_nonneg m k s_max) (approxFalsePositiveProb_lt_one hk)

/-- Specialization of the expected counting error upper bound (`main.tex:421`) to the exact
false-positive probability `t_s` (`m ≥ 2, k ≥ 1`). -/
theorem totalCountingErrorMean_exact_le_mul_max {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (s_max : ℕ) :
    totalCountingErrorMean (exactFalsePositiveProb m k) s_max ≤
      (s_max : ℝ) * countingErrorMean (exactFalsePositiveProb m k s_max) :=
  totalCountingErrorMean_le_mul_max (exactFalsePositiveProb_mono (by omega) hk)
    (exactFalsePositiveProb_nonneg m k s_max) (exactFalsePositiveProb_lt_one hm hk)

/-- The inclusive sum `∑_{r=0}^{s_max} t_r / (1 - t_r)` written in `main.tex:406,421` (which
includes the `r = s_max` term in addition to `E(S_{s_max}) = ∑_{r=0}^{s_max-1} t_r / (1 - t_r)`). -/
noncomputable def inclusiveCountingErrorSum (t : ℕ → ℝ) (s_max : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (s_max + 1), countingErrorMean (t r)

/-- The upper bound `∑_{r=0}^{s_max} t_r / (1 - t_r) ≤ s_max * t_{s_max} / (1 - t_{s_max})`
stated in `main.tex:421` holds verbatim whenever `t 0 = 0`, `t` is monotone nondecreasing, and
`t s_max < 1`. -/
theorem inclusiveCountingErrorSum_le_mul_max {t : ℕ → ℝ} {s_max : ℕ}
    (ht_zero : t 0 = 0) (hmono : Monotone t) (ht1 : t s_max < 1) :
    inclusiveCountingErrorSum t s_max ≤ (s_max : ℝ) * countingErrorMean (t s_max) := by
  unfold inclusiveCountingErrorSum
  have hsplit : Finset.range (s_max + 1) = insert 0 (Finset.Icc 1 s_max) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), ht_zero, countingErrorMean_zero, zero_add]
  calc
    ∑ r ∈ Finset.Icc 1 s_max, countingErrorMean (t r)
      ≤ ∑ _r ∈ Finset.Icc 1 s_max, countingErrorMean (t s_max) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        exact countingErrorMean_mono (hmono (Finset.mem_Icc.mp hr).2) ht1
    _ = (s_max : ℝ) * countingErrorMean (t s_max) := by
        simp [Nat.card_Icc]

/-- Exact off-by-one identity linking `inclusiveCountingErrorSum` (`main.tex:406,421`) and
`totalCountingErrorMean` (`main.tex:246,302,380`): when `t 0 = 0`, their difference is
`countingErrorMean (t s_max)`. -/
theorem inclusiveCountingErrorSum_sub_totalCountingErrorMean {t : ℕ → ℝ} (ht_zero : t 0 = 0)
    (s_max : ℕ) :
    inclusiveCountingErrorSum t s_max - totalCountingErrorMean t s_max =
      countingErrorMean (t s_max) := by
  unfold inclusiveCountingErrorSum
  rw [Finset.sum_range_succ, totalCountingErrorMean_eq_sum_range ht_zero]
  ring

/-- Formalization-note discrepancy theorem for `main.tex:406,421`: whenever `t 0 = 0` and
`0 < t s_max < 1`, the inclusive sum `∑_{r=0}^{s_max} t_r / (1 - t_r)` strictly exceeds
`E(S_{s_max}) = ∑_{r=1}^{s_max-1} t_r / (1 - t_r)`. -/
theorem inclusiveCountingErrorSum_ne_totalCountingErrorMean {t : ℕ → ℝ} (ht_zero : t 0 = 0)
    {s_max : ℕ} (ht0 : 0 < t s_max) (ht1 : t s_max < 1) :
    inclusiveCountingErrorSum t s_max ≠ totalCountingErrorMean t s_max := by
  have hdiff := inclusiveCountingErrorSum_sub_totalCountingErrorMean ht_zero s_max
  have hpos := countingErrorMean_pos ht0 ht1
  linarith

/-- Concrete Bloom-filter witness (`m = 8, k = 2, s_max = 2`) for the off-by-one upper-index
discrepancy in `main.tex:406,421`. -/
theorem inclusiveCountingErrorSum_ne_totalCountingErrorMean_approx_witness :
    inclusiveCountingErrorSum (approxFalsePositiveProb 8 2) 2 ≠
      totalCountingErrorMean (approxFalsePositiveProb 8 2) 2 :=
  inclusiveCountingErrorSum_ne_totalCountingErrorMean
    (approxFalsePositiveProb_zero (by norm_num))
    (approxFalsePositiveProb_pos (by norm_num) (by norm_num) (by norm_num))
    (approxFalsePositiveProb_lt_one (by norm_num))

/-! ### Section 4.3: Private Batch-Initialization Variant -/

/-- Expected counting error `E(S_s^{(b)}) = ∑_{r=b}^{s-1} t_r / (1 - t_r)` when an initial batch
of `b` unique elements is inserted into an empty filter before one-by-one streaming
(Section 4.3, `main.tex:583`). -/
noncomputable def batchInitTotalCountingErrorMean (t : ℕ → ℝ) (b s : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico b s, countingErrorMean (t r)

/-- Counting error variance `V(S_s^{(b)}) = ∑_{r=b}^{s-1} t_r / (1 - t_r) ^ 2` for the private
batch-initialization variant (Section 4.3, `main.tex:583`). -/
noncomputable def batchInitTotalCountingErrorVar (t : ℕ → ℝ) (b s : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico b s, countingErrorVar (t r)

/-- Precision gain `E(S_s) - E(S_s^{(b)})` achieved by batch-initializing the first `b` elements
(Section 4.3, `main.tex:585`). -/
noncomputable def batchInitCountingGain (t : ℕ → ℝ) (b s : ℕ) : ℝ :=
  totalCountingErrorMean t s - batchInitTotalCountingErrorMean t b s

private theorem sum_range_split_ico (f : ℕ → ℝ) (b s : ℕ) :
    ∑ r ∈ Finset.range s, f r =
      (∑ r ∈ Finset.range (min b s), f r) + ∑ r ∈ Finset.Ico b s, f r := by
  have hpart : Finset.range s = Finset.range (min b s) ∪ Finset.Ico b s := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (min b s)) (Finset.Ico b s) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have := Finset.mem_range.mp hr1
    have := (Finset.mem_Ico.mp hr2).1
    omega
  rw [hpart, Finset.sum_union hdisj]

/-- **Expected counting error with initial batch `b`** (Section 4.3, `main.tex:583`):
if `X_r = 0` almost surely for `r < b` (zero false positives on the initial batch into an empty
filter) and `X_r ~ geometricMeasure (1 - t_r)` for `b ≤ r < s`, then
`E(∑_{r=0}^{s-1} X_r) = ∑_{r=b}^{s-1} t_r / (1 - t_r)`. -/
theorem integral_batchInitTotalCountingError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {X : ℕ → Ω → ℕ} {b s : ℕ}
    (hbatch : ∀ r < b, X r =ᵐ[P] 0)
    (ht0 : ∀ r, b ≤ r → r < s → 0 ≤ t r) (ht1 : ∀ r, b ≤ r → r < s → t r < 1)
    (hX : ∀ r (hbr : b ≤ r) (hrs : r < s),
      HasLaw (X r) (geometricMeasure ⟨1 - t r,
        by constructor <;> linarith [ht0 r hbr hrs, ht1 r hbr hrs]⟩) P) :
    P[fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)] =
      batchInitTotalCountingErrorMean t b s := by
  have hcast :
      (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
        fun ω ↦ ∑ r ∈ Finset.range s, (X r ω : ℝ) := by
    funext ω
    rw [Nat.cast_sum]
  rw [hcast, integral_finsetSum]
  · rw [sum_range_split_ico (fun r ↦ P[fun ω ↦ (X r ω : ℝ)]) b s]
    have hzero : ∑ r ∈ Finset.range (min b s), P[fun ω ↦ (X r ω : ℝ)] = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrb : r < b := lt_of_lt_of_le (Finset.mem_range.mp hr) (min_le_left b s)
      have hae : (fun ω ↦ (X r ω : ℝ)) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hbatch r hrb] with ω hω
        simp [hω]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero, zero_add]
    unfold batchInitTotalCountingErrorMean
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hbr, hrs⟩ := Finset.mem_Ico.mp hr
    exact integral_countingError_of_geometric (ht0 r hbr hrs) (ht1 r hbr hrs) (hX r hbr hrs)
  · intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    by_cases hbr : b ≤ r
    · have : IsProbabilityMeasure P := (hX r hbr hrs).isProbabilityMeasure
      exact (memLp_cast_of_hasLaw_geometricMeasure (hX r hbr hrs)).integrable one_le_two
    · have hrb : r < b := Nat.lt_of_not_ge hbr
      have hae : (fun ω ↦ (X r ω : ℝ)) =ᵐ[P] 0 := by
        filter_upwards [hbatch r hrb] with ω hω
        simp [hω]
      exact (integrable_zero Ω ℝ P).congr hae.symm

/-- **Counting error variance with initial batch `b`** (Section 4.3, `main.tex:583`). -/
theorem variance_batchInitTotalCountingError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {X : ℕ → Ω → ℕ} {b s : ℕ}
    (hbatch : ∀ r < b, X r =ᵐ[P] 0)
    (ht0 : ∀ r, b ≤ r → r < s → 0 ≤ t r) (ht1 : ∀ r, b ≤ r → r < s → t r < 1)
    (hX : ∀ r (hbr : b ≤ r) (hrs : r < s),
      HasLaw (X r) (geometricMeasure ⟨1 - t r,
        by constructor <;> linarith [ht0 r hbr hrs, ht1 r hbr hrs]⟩) P)
    (hindep : iIndepFun X P) :
    variance (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P =
      batchInitTotalCountingErrorVar t b s := by
  have hcast :
      (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range s, fun ω ↦ (X r ω : ℝ) := by
    funext ω
    simp [Nat.cast_sum]
  rw [hcast, IndepFun.variance_sum]
  · rw [sum_range_split_ico (fun r ↦ variance (fun ω ↦ (X r ω : ℝ)) P) b s]
    have hzero : ∑ r ∈ Finset.range (min b s), variance (fun ω ↦ (X r ω : ℝ)) P = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrb : r < b := lt_of_lt_of_le (Finset.mem_range.mp hr) (min_le_left b s)
      have hae : (fun ω ↦ (X r ω : ℝ)) =ᵐ[P] 0 := by
        filter_upwards [hbatch r hrb] with ω hω
        simp [hω]
      rw [variance_congr hae, variance_zero]
    rw [hzero, zero_add]
    unfold batchInitTotalCountingErrorVar
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hbr, hrs⟩ := Finset.mem_Ico.mp hr
    exact variance_countingError_of_geometric (ht0 r hbr hrs) (ht1 r hbr hrs) (hX r hbr hrs)
  · intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    by_cases hbr : b ≤ r
    · exact memLp_cast_of_hasLaw_geometricMeasure (hX r hbr hrs)
    · have hrb : r < b := Nat.lt_of_not_ge hbr
      have hae : (fun ω ↦ (X r ω : ℝ)) =ᵐ[P] 0 := by
        filter_upwards [hbatch r hrb] with ω hω
        simp [hω]
      exact (MemLp.zero (p := 2) (μ := P)).ae_eq hae.symm
  · intro r _ r' _ hne
    exact (hindep.indepFun hne).comp (by fun_prop) (by fun_prop)

/-- Closed form of the batch-initialization precision gain:
`E(S_s) - E(S_s^{(b)}) = ∑_{r=1}^{min(b, s) - 1} t_r / (1 - t_r)` when `t 0 = 0`. -/
theorem batchInitCountingGain_eq {t : ℕ → ℝ} (ht_zero : t 0 = 0) (b s : ℕ) :
    batchInitCountingGain t b s =
      ∑ r ∈ Finset.Ico 1 (min b s), countingErrorMean (t r) := by
  unfold batchInitCountingGain batchInitTotalCountingErrorMean
  rw [totalCountingErrorMean_eq_sum_range ht_zero,
    sum_range_split_ico (fun r ↦ countingErrorMean (t r)) b s, add_sub_cancel_right]
  cases hmin : min b s with
  | zero => simp
  | succ m =>
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ht_zero, countingErrorMean_zero, zero_add]

/-- **Lower mean counting error under private batch initialization** (Section 4.3,
`main.tex:583,587`): `E(S_s^{(b)}) ≤ E(S_s)` whenever `t 0 = 0` and `0 ≤ t r < 1` for `r < s`. -/
theorem batchInitTotalCountingErrorMean_le {t : ℕ → ℝ} (ht_zero : t 0 = 0) {b s : ℕ}
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1) :
    batchInitTotalCountingErrorMean t b s ≤ totalCountingErrorMean t s := by
  have hgain : 0 ≤ batchInitCountingGain t b s := by
    rw [batchInitCountingGain_eq ht_zero b s]
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hrs : r < s := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (min_le_right b s)
    exact countingErrorMean_nonneg (ht0 r hrs) (ht1 r hrs)
  unfold batchInitCountingGain at hgain
  linarith

/-- **Lower variance under private batch initialization** (Section 4.3, `main.tex:583`):
`V(S_s^{(b)}) ≤ V(S_s)`. -/
theorem batchInitTotalCountingErrorVar_le {t : ℕ → ℝ} (ht_zero : t 0 = 0) {b s : ℕ}
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1) :
    batchInitTotalCountingErrorVar t b s ≤ totalCountingErrorVar t s := by
  rw [totalCountingErrorVar_eq_sum_range ht_zero]
  unfold batchInitTotalCountingErrorVar
  refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun r ↦ countingErrorVar (t r)) ?_ ?_
  · intro r hr
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
  · intro r hr _
    have hrs : r < s := Finset.mem_range.mp hr
    exact countingErrorVar_nonneg (ht0 r hrs) (ht1 r hrs)

/-- Strict mean error reduction when `2 ≤ b`, `2 ≤ s`, and `0 < t 1 < 1`. -/
theorem batchInitTotalCountingErrorMean_lt {t : ℕ → ℝ} (ht_zero : t 0 = 0) {b s : ℕ}
    (hb : 2 ≤ b) (hs : 2 ≤ s)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1) (ht1_pos : 0 < t 1) :
    batchInitTotalCountingErrorMean t b s < totalCountingErrorMean t s := by
  have hgain : 0 < batchInitCountingGain t b s := by
    rw [batchInitCountingGain_eq ht_zero b s]
    have hmem : 1 ∈ Finset.Ico 1 (min b s) := by
      rw [Finset.mem_Ico]
      omega
    calc
      0 < countingErrorMean (t 1) := countingErrorMean_pos ht1_pos (ht1 1 (by omega))
      _ ≤ ∑ r ∈ Finset.Ico 1 (min b s), countingErrorMean (t r) := by
          refine Finset.single_le_sum (f := fun r ↦ countingErrorMean (t r)) (fun r hr ↦ ?_) hmem
          have hrs : r < s := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (min_le_right b s)
          exact countingErrorMean_nonneg (ht0 r hrs) (ht1 r hrs)
  unfold batchInitCountingGain at hgain
  linarith

/-- **Counting precision gain increases with batch size `b`** (Section 4.3, `main.tex:585`):
for `b₁ ≤ b₂`, `batchInitCountingGain t b₁ s ≤ batchInitCountingGain t b₂ s`. -/
theorem batchInitCountingGain_mono {t : ℕ → ℝ} (ht_zero : t 0 = 0) {b₁ b₂ s : ℕ}
    (hb : b₁ ≤ b₂) (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1) :
    batchInitCountingGain t b₁ s ≤ batchInitCountingGain t b₂ s := by
  rw [batchInitCountingGain_eq ht_zero b₁ s, batchInitCountingGain_eq ht_zero b₂ s]
  refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun r ↦ countingErrorMean (t r)) ?_ ?_
  · intro r hr
    rw [Finset.mem_Ico] at hr ⊢
    exact ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_min_right s hb)⟩
  · intro r hr _
    have hrs : r < s := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (min_le_right b₂ s)
    exact countingErrorMean_nonneg (ht0 r hrs) (ht1 r hrs)

/-! ### Canonical Product Probability Space and Joint Non-Vacuity Witnesses -/

/-- Canonical infinite product probability measure realizing mutually independent per-step pairs
`(X_r, T_r) ~ jointErrorWaitingMeasure (p r) (t r)` across all filling states `r : ℕ`. -/
noncomputable def streamingJointMeasure (p t : ℕ → ℝ) : Measure (ℕ → ℕ × ℕ) :=
  Measure.infinitePi fun r ↦ jointErrorWaitingMeasure (p r) (t r)

/-- `streamingJointMeasure p t` is a probability measure whenever `0 < p r ≤ 1` and
`0 ≤ t r < 1` for every `r`. -/
theorem isProbabilityMeasure_streamingJointMeasure {p t : ℕ → ℝ}
    (hp0 : ∀ r, 0 < p r) (hp1 : ∀ r, p r ≤ 1) (ht0 : ∀ r, 0 ≤ t r) (ht1 : ∀ r, t r < 1) :
    IsProbabilityMeasure (streamingJointMeasure p t) := by
  have : ∀ r, IsProbabilityMeasure (jointErrorWaitingMeasure (p r) (t r)) := fun r ↦
    isProbabilityMeasure_jointErrorWaitingMeasure (hp0 r) (hp1 r) (ht0 r) (ht1 r)
  unfold streamingJointMeasure
  infer_instance

/-- Every coordinate `(X_r, T_r) = ω r` has exact joint law `jointErrorWaitingMeasure (p r) (t r)`.
-/
theorem hasLaw_streamingJoint_coord {p t : ℕ → ℝ}
    (hp0 : ∀ r, 0 < p r) (hp1 : ∀ r, p r ≤ 1) (ht0 : ∀ r, 0 ≤ t r) (ht1 : ∀ r, t r < 1) (r : ℕ) :
    HasLaw (fun ω : ℕ → ℕ × ℕ ↦ ω r) (jointErrorWaitingMeasure (p r) (t r))
      (streamingJointMeasure p t) := by
  have : ∀ i, IsProbabilityMeasure (jointErrorWaitingMeasure (p i) (t i)) := fun i ↦
    isProbabilityMeasure_jointErrorWaitingMeasure (hp0 i) (hp1 i) (ht0 i) (ht1 i)
  exact (measurePreserving_eval_infinitePi
    (fun i ↦ jointErrorWaitingMeasure (p i) (t i)) r).hasLaw

/-- The counting-error coordinates `X_r(ω) = (ω r).1` are mutually independent under
`streamingJointMeasure p t`. -/
theorem iIndepFun_streamingJoint_countingError {p t : ℕ → ℝ}
    (hp0 : ∀ r, 0 < p r) (hp1 : ∀ r, p r ≤ 1) (ht0 : ∀ r, 0 ≤ t r) (ht1 : ∀ r, t r < 1) :
    iIndepFun (fun r (ω : ℕ → ℕ × ℕ) ↦ (ω r).1) (streamingJointMeasure p t) := by
  have : ∀ i, IsProbabilityMeasure (jointErrorWaitingMeasure (p i) (t i)) := fun i ↦
    isProbabilityMeasure_jointErrorWaitingMeasure (hp0 i) (hp1 i) (ht0 i) (ht1 i)
  exact iIndepFun_infinitePi (P := fun i ↦ jointErrorWaitingMeasure (p i) (t i))
    (X := fun _ (z : ℕ × ℕ) ↦ z.1) (fun _ ↦ measurable_fst)

/-- **Joint non-vacuity witness (approximate false-positive model, `m = 8, k = 2, s = 3`)**:
on a non-degenerate Bloom filter matching Figures 1–3 of `main.tex` (`m = 8, k = 2`) with
nontrivial true-positive probabilities `p_r = 1 / (r + 1) ∈ (0, 1]` and `t_r = t̃_r`, the
canonical space `streamingJointMeasure p t` simultaneously satisfies every hypothesis of
`integral_correctedCounter_withTP` and `variance_correctedCounter_withTP` with strictly positive
mean error and variance. -/
theorem joint_nonvacuity_approx_bloom_witness :
    let p : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
    let t : ℕ → ℝ := approxFalsePositiveProb 8 2
    let P : Measure (ℕ → ℕ × ℕ) := streamingJointMeasure p t
    IsProbabilityMeasure P ∧
      P[fun ω ↦ ((3 + ∑ r ∈ Finset.range 3, (ω r).1 : ℕ) : ℝ)] =
        correctedCounterMean t 3 ∧
      variance (fun ω ↦ ((3 + ∑ r ∈ Finset.range 3, (ω r).1 : ℕ) : ℝ)) P =
        totalCountingErrorVar t 3 ∧
      0 < totalCountingErrorMean t 3 ∧
      0 < totalCountingErrorVar t 3 := by
  intro p t P
  have hp0 : ∀ r, 0 < p r := fun r ↦ by positivity
  have hp1 : ∀ r, p r ≤ 1 := fun r ↦ by
    change 1 / ((r : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have ht0 : ∀ r, 0 ≤ t r := fun r ↦ approxFalsePositiveProb_nonneg 8 2 r
  have ht1 : ∀ r, t r < 1 := fun r ↦ approxFalsePositiveProb_lt_one (by norm_num)
  have ht_zero : t 0 = 0 := approxFalsePositiveProb_zero (by norm_num)
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_streamingJointMeasure hp0 hp1 ht0 ht1
  have hcoord : ∀ r < 3,
      HasLaw (fun ω : ℕ → ℕ × ℕ ↦ ((ω r).1, (ω r).2)) (jointErrorWaitingMeasure (p r) (t r)) P :=
    fun r _ ↦ hasLaw_streamingJoint_coord hp0 hp1 ht0 ht1 r
  have hindep : iIndepFun (fun r (ω : ℕ → ℕ × ℕ) ↦ (ω r).1) P :=
    iIndepFun_streamingJoint_countingError hp0 hp1 ht0 ht1
  have hmean := integral_correctedCounter_withTP (s := 3) ht_zero (fun r _ ↦ hp0 r)
    (fun r _ ↦ hp1 r) (fun r _ ↦ ht0 r) (fun r _ ↦ ht1 r) hcoord
  have hvar := variance_correctedCounter_withTP (s := 3) ht_zero (fun r _ ↦ hp0 r)
    (fun r _ ↦ hp1 r) (fun r _ ↦ ht0 r) (fun r _ ↦ ht1 r) hcoord hindep
  have ht1_pos : 0 < t 1 := approxFalsePositiveProb_pos (by norm_num) (by norm_num) (by norm_num)
  have hmean_pos : 0 < totalCountingErrorMean t 3 := by
    rw [totalCountingErrorMean_eq_sum_Ico]
    calc
      0 < countingErrorMean (t 1) := countingErrorMean_pos ht1_pos (ht1 1)
      _ ≤ ∑ r ∈ Finset.Ico 1 3, countingErrorMean (t r) :=
          Finset.single_le_sum (fun r _ ↦ countingErrorMean_nonneg (ht0 r) (ht1 r))
            (Finset.mem_Ico.mpr (by omega))
  have hvar_pos : 0 < totalCountingErrorVar t 3 := by
    rw [totalCountingErrorVar_eq_sum_Ico]
    calc
      0 < countingErrorVar (t 1) := countingErrorVar_pos ht1_pos (ht1 1)
      _ ≤ ∑ r ∈ Finset.Ico 1 3, countingErrorVar (t r) :=
          Finset.single_le_sum (fun r _ ↦ countingErrorVar_nonneg (ht0 r) (ht1 r))
            (Finset.mem_Ico.mpr (by omega))
  exact ⟨hprob, hmean, hvar, hmean_pos, hvar_pos⟩

/-- **Joint non-vacuity witness (exact Stirling false-positive model, `m = 8, k = 2, s = 3`)**:
simultaneously inhabits all hypotheses of `integral_correctedCounter_withTP` and
`variance_correctedCounter_withTP` using the exact Stirling probability `t_r` of Equation
`\eqref{ExactFPProb}`. -/
theorem joint_nonvacuity_exact_bloom_witness :
    let p : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 1)
    let t : ℕ → ℝ := exactFalsePositiveProb 8 2
    let P : Measure (ℕ → ℕ × ℕ) := streamingJointMeasure p t
    IsProbabilityMeasure P ∧
      P[fun ω ↦ ((3 + ∑ r ∈ Finset.range 3, (ω r).1 : ℕ) : ℝ)] =
        correctedCounterMean t 3 ∧
      variance (fun ω ↦ ((3 + ∑ r ∈ Finset.range 3, (ω r).1 : ℕ) : ℝ)) P =
        totalCountingErrorVar t 3 ∧
      totalCountingErrorMean (approxFalsePositiveProb 8 2) 3 <
        totalCountingErrorMean t 3 := by
  intro p t P
  have hp0 : ∀ r, 0 < p r := fun r ↦ by positivity
  have hp1 : ∀ r, p r ≤ 1 := fun r ↦ by
    change 1 / ((r : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have ht0 : ∀ r, 0 ≤ t r := fun r ↦ exactFalsePositiveProb_nonneg 8 2 r
  have ht1 : ∀ r, t r < 1 := fun r ↦ exactFalsePositiveProb_lt_one (by norm_num) (by norm_num)
  have ht_zero : t 0 = 0 := exactFalsePositiveProb_zero 8 2
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_streamingJointMeasure hp0 hp1 ht0 ht1
  have hcoord : ∀ r < 3,
      HasLaw (fun ω : ℕ → ℕ × ℕ ↦ ((ω r).1, (ω r).2)) (jointErrorWaitingMeasure (p r) (t r)) P :=
    fun r _ ↦ hasLaw_streamingJoint_coord hp0 hp1 ht0 ht1 r
  have hindep : iIndepFun (fun r (ω : ℕ → ℕ × ℕ) ↦ (ω r).1) P :=
    iIndepFun_streamingJoint_countingError hp0 hp1 ht0 ht1
  have hmean := integral_correctedCounter_withTP (s := 3) ht_zero (fun r _ ↦ hp0 r)
    (fun r _ ↦ hp1 r) (fun r _ ↦ ht0 r) (fun r _ ↦ ht1 r) hcoord
  have hvar := variance_correctedCounter_withTP (s := 3) ht_zero (fun r _ ↦ hp0 r)
    (fun r _ ↦ hp1 r) (fun r _ ↦ ht0 r) (fun r _ ↦ ht1 r) hcoord hindep
  have hstrict : totalCountingErrorMean (approxFalsePositiveProb 8 2) 3 <
      totalCountingErrorMean t 3 := by
    rw [totalCountingErrorMean_eq_sum_Ico, totalCountingErrorMean_eq_sum_Ico]
    refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨1, Finset.mem_Ico.mpr (by omega), ?_⟩
    · exact countingErrorMean_mono
        (approxFalsePositiveProb_le_exactFalsePositiveProb (by norm_num) (by norm_num)) (ht1 r)
    · exact countingErrorMean_strictMono
        (approxFalsePositiveProb_lt_exactFalsePositiveProb (by norm_num) (by norm_num)
          (by norm_num)) (ht1 1)
  exact ⟨hprob, hmean, hvar, hstrict⟩

/-- **Deterministic underestimation witness (`m = 8, k = 2`, Figures 1–3)**: concrete stream of
three distinct elements where the third element collides with the union of the first two elements'
hash positions, causing a genuine false positive so `counter = 2 < 3 = distinct_card`. -/
theorem bloomFilter_strict_underestimation_witness :
    let hashes : Fin 2 → ℕ → Fin 8 := fun i x ↦
      if i = 0 then
        if x = 0 then ⟨1, by omega⟩ else if x = 1 then ⟨3, by omega⟩ else ⟨1, by omega⟩
      else
        if x = 0 then ⟨2, by omega⟩ else if x = 1 then ⟨5, by omega⟩ else ⟨5, by omega⟩
    let cbf := (CountingBloomFilter.empty hashes).processStream [0, 1, 2]
    cbf.counter = 2 ∧ ([0, 1, 2] : List ℕ).toFinset.card = 3 ∧
      cbf.counter < ([0, 1, 2] : List ℕ).toFinset.card := by
  intro hashes cbf
  have h0 : (BloomFilter.empty hashes).check 0 = false :=
    BloomFilter.check_empty_eq_false hashes (by norm_num) 0
  have hs0 : (CountingBloomFilter.empty hashes).step 0 =
      ⟨(BloomFilter.empty hashes).insert 0, 1⟩ := by
    rw [CountingBloomFilter.step_of_check_eq_false (by simpa using h0)]
    simp
  have h1 : ((BloomFilter.empty hashes).insert 0).check 1 = false := by
    rw [BloomFilter.check_eq_false_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hashes]
  have hs1 : (⟨(BloomFilter.empty hashes).insert 0, 1⟩ : CountingBloomFilter ℕ 8 2).step 1 =
      ⟨((BloomFilter.empty hashes).insert 0).insert 1, 2⟩ := by
    rw [CountingBloomFilter.step_of_check_eq_false h1]
  have h2 : (((BloomFilter.empty hashes).insert 0).insert 1).check 2 = true := by
    rw [BloomFilter.check_eq_true_iff]
    intro i
    fin_cases i <;> simp [hashes]
  have hs2 :
      (⟨((BloomFilter.empty hashes).insert 0).insert 1, 2⟩ : CountingBloomFilter ℕ 8 2).step 2 =
        ⟨((BloomFilter.empty hashes).insert 0).insert 1, 2⟩ :=
    CountingBloomFilter.step_of_check_eq_true h2
  have hcnt : cbf.counter = 2 := by
    simp only [cbf, CountingBloomFilter.processStream_cons, CountingBloomFilter.processStream_nil,
      hs0, hs1, hs2]
  have hcard : ([0, 1, 2] : List ℕ).toFinset.card = 3 := by decide
  exact ⟨hcnt, hcard, by omega⟩

end Papers.arxiv_2210_15630
