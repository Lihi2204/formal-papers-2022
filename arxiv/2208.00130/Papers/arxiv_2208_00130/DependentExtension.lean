module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00130.RioMaximalWLLN

/-!
# Dependent Extension of the Maximal WLLN (Theorem 7)

This module formalizes Section 3, Theorem 7 (`thm_extension`) of Lê Văn
Thành, *On weak laws of large numbers for maximal partial sums of pairwise independent random
variables* (`arXiv:2208.00130`):

* **Monotone-transformation variance bound (`HasMonotoneVarianceBound`)**: Equation (3.1),
  together with its verification for pairwise independent sequences
  (`hasMonotoneVarianceBound_of_pairwise_indepFun`) and stability under positive and negative parts
  (`HasMonotoneVarianceBound.posPart`, `HasMonotoneVarianceBound.negPart`).
* **Nonnegative clamped-truncation maximal WLLN (`thm_extension_nonneg`)**: adaptation of Lemma 6
  and Theorem 2 to the monotone clamped truncations `truncClamp` for nonnegative sequences.
* **General maximal WLLN under monotone variance bounds (`thm_extension`)**: full Theorem 7 via
  the decomposition `X_n = X_n⁺ - X_n⁻`.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open scoped ENNReal NNReal

/-! ## Equation (3.1): Monotone-Transformation Variance Bound -/

/-- **Equation (3.1) (`HasMonotoneVarianceBound`, Section 3,
lines 530–535)**: a sequence `{X_n}` has a monotone-transformation variance bound with constant `C`
if for every sequence `{f_i}` of nondecreasing functions `ℝ → ℝ` with finite second moments of
`f_i(X_i)`, `Var(∑_{i=k+1}^{k+ℓ} f_i(X_i)) ≤ C ∑_{i=k+1}^{k+ℓ} Var(f_i(X_i))` for all
`k ≥ 0` and `ℓ ≥ 1`. -/
def HasMonotoneVarianceBound {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (C : ℝ) : Prop :=
  ∀ (f : ℕ → ℝ → ℝ), (∀ i ≥ 1, Monotone (f i)) →
    (∀ i ≥ 1, MemLp (fun ω ↦ f i (X i ω)) 2 P) →
    ∀ k : ℕ, ∀ ℓ ≥ 1,
      variance (fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), f i (X i ω)) P ≤
        C * ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), variance (fun ω ↦ f i (X i ω)) P

theorem hasMonotoneVarianceBound_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (C : ℝ) :
    HasMonotoneVarianceBound X P C =
      (∀ (f : ℕ → ℝ → ℝ), (∀ i ≥ 1, Monotone (f i)) →
        (∀ i ≥ 1, MemLp (fun ω ↦ f i (X i ω)) 2 P) →
        ∀ k : ℕ, ∀ ℓ ≥ 1,
          variance (fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), f i (X i ω)) P ≤
            C * ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), variance (fun ω ↦ f i (X i ω)) P) := by
  unfold HasMonotoneVarianceBound; rfl

@[simp]
theorem hasMonotoneVarianceBound_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {C : ℝ} :
    HasMonotoneVarianceBound X P C ↔
      ∀ (f : ℕ → ℝ → ℝ), (∀ i ≥ 1, Monotone (f i)) →
        (∀ i ≥ 1, MemLp (fun ω ↦ f i (X i ω)) 2 P) →
        ∀ k : ℕ, ∀ ℓ ≥ 1,
          variance (fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), f i (X i ω)) P ≤
            C * ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), variance (fun ω ↦ f i (X i ω)) P := by
  rw [hasMonotoneVarianceBound_def]

theorem hasMonotoneVarianceBound_of_pairwise_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    HasMonotoneVarianceBound X P 1 := by
  intro f hf_mono hf_lp k ℓ _
  let s := Finset.Icc (k + 1) (k + ℓ)
  have hmem : ∀ i ∈ s, MemLp (fun ω ↦ f i (X i ω)) 2 P :=
    fun i hi ↦ hf_lp i (Nat.le_trans (Nat.le_add_left 1 k) (Finset.mem_Icc.mp hi).1)
  have hind_f : (↑s : Set ℕ).Pairwise fun i j ↦
      IndepFun (fun ω ↦ f i (X i ω)) (fun ω ↦ f j (X j ω)) P := fun i hi j hj hij ↦
    (hind hij).comp
      (hf_mono i (Nat.le_trans (Nat.le_add_left 1 k) (Finset.mem_Icc.mp hi).1)).measurable
      (hf_mono j (Nat.le_trans (Nat.le_add_left 1 k) (Finset.mem_Icc.mp hj).1)).measurable
  rw [show (fun ω ↦ ∑ i ∈ s, f i (X i ω)) = ∑ i ∈ s, (fun ω ↦ f i (X i ω)) by
    ext ω; simp [Finset.sum_apply], IndepFun.variance_sum hmem hind_f, one_mul]

theorem HasMonotoneVarianceBound.posPart {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {C : ℝ} (h : HasMonotoneVarianceBound X P C) :
    HasMonotoneVarianceBound (fun i ω ↦ max (X i ω) 0) P C :=
  fun f hf_mono hf_lp k ℓ hℓ ↦ h (fun i x ↦ f i (max x 0))
    (fun i hi _ _ hxy ↦ hf_mono i hi (max_le_max hxy le_rfl)) hf_lp k ℓ hℓ

theorem HasMonotoneVarianceBound.negPart {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {C : ℝ} (h : HasMonotoneVarianceBound X P C) :
    HasMonotoneVarianceBound (fun i ω ↦ max (-X i ω) 0) P C := by
  intro f hf_mono hf_lp k ℓ hℓ
  let g : ℕ → ℝ → ℝ := fun i x ↦ -f i (max (-x) 0)
  have hbound := h g (fun i hi _ _ hxy ↦ neg_le_neg (hf_mono i hi (max_le_max (neg_le_neg hxy)
    le_rfl))) (fun i hi ↦ (hf_lp i hi).neg) k ℓ hℓ
  have hvar_sum : variance (fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), g i (X i ω)) P =
      variance (fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), f i (max (-X i ω) 0)) P := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), g i (X i ω)) =
      -(fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), f i (max (-X i ω) 0)) by
      ext ω; simp [g, Finset.sum_neg_distrib], variance_neg]
  rw [← hvar_sum]
  refine hbound.trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    change variance (-(fun ω ↦ f i (max (-X i ω) 0))) P = _; rw [variance_neg]

theorem HasMonotoneVarianceBound.variance_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {C : ℝ} (h : HasMonotoneVarianceBound X P C)
    (f : ℕ → ℝ → ℝ) (hf_mono : ∀ i ≥ 1, Monotone (f i))
    (hf_lp : ∀ i ≥ 1, MemLp (fun ω ↦ f i (X i ω)) 2 P)
    (k : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    variance (∑ i ∈ Finset.Icc (k + 1) (k + ℓ), fun ω ↦ f i (X i ω)) P ≤
      max C 0 * ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), variance (fun ω ↦ f i (X i ω)) P := by
  rw [show (∑ i ∈ Finset.Icc (k + 1) (k + ℓ), fun ω ↦ f i (X i ω)) =
    fun ω ↦ ∑ i ∈ Finset.Icc (k + 1) (k + ℓ), f i (X i ω) by ext ω; simp [Finset.sum_apply]]
  exact (h f hf_mono hf_lp k ℓ hℓ).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _))

/-! ## Measure-Convergence and Nonnegative Clamped-Truncation Helpers -/

private theorem measureReal_biUnion_finset_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ℕ) (A : ℕ → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P (A i))
    (measure_biUnion_finset_le s A)).trans_eq (ENNReal.toReal_sum fun i _ ↦ measure_ne_top P _)

private theorem tendstoInMeasure_zero_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hfg : ∀ᶠ n in atTop, ∀ ω, |f n ω| ≤ g n ω)
    (hg : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hg ⊢
  refine fun ε hε ↦ squeeze_zero_norm' ?_ (hg ε hε)
  filter_upwards [hfg] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (fun ω hω ↦ (lt_of_lt_of_le hω (hn ω)).trans_le (le_abs_self _))
    (measure_ne_top P _)

private theorem tendstoInMeasure_zero_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)))
    (hg : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P (fun n ω ↦ f n ω + g n ω) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hf hg ⊢
  refine fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans (measureReal_union_le _ _)
  simp only [mem_ofPred, mem_union] at hω ⊢
  by_contra! h; linarith [(abs_add_le (f n ω) (g n ω)).trans (add_le_add h.1 h.2)]

private theorem tendstoInMeasure_zero_of_tendsto_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun n _ ↦ c n) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  refine fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.mp (by simpa using hc.abs :
    Tendsto (fun n ↦ |c n|) atTop (𝓝 0))).2 ε hε] with n hn
  simp [show {ω : Ω | ε < |c n|} = ∅ by ext; simp [hn.le]]

private noncomputable def dyadicClampPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (m j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 j, (truncClamp X b i (2 ^ m) ω - ∫ ω', truncClamp X b i (2 ^ m) ω' ∂P)

private noncomputable def maximalDyadicClampPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  finsetMaxAbs (Finset.Ico 1 (2 ^ n)) (fun j ↦ dyadicClampPartialSum X P b n j ω)

private noncomputable def clampDiffCentered {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (b : ℕ → ℝ) (i m : ℕ) (ω : Ω) : ℝ :=
  (truncClamp X b i (2 ^ m) ω - truncClamp X b i (2 ^ (m - 1)) ω) -
    ∫ ω', (truncClamp X b i (2 ^ m) ω' - truncClamp X b i (2 ^ (m - 1)) ω') ∂P

private theorem abs_truncClamp_le {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ) {i n : ℕ}
    (hb : 0 ≤ b n) (ω : Ω) : |truncClamp X b i n ω| ≤ b n := by
  rw [truncClamp_apply, abs_le]; exact ⟨le_max_left _ _, max_le (neg_le_self hb) (min_le_right _ _)⟩

private theorem truncClamp_eq_min_of_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ i ω, 0 ≤ X i ω) (b : ℕ → ℝ) {i n : ℕ} (hb : 0 ≤ b n) (ω : Ω) :
    truncClamp X b i n ω = min (X i ω) (b n) := by
  rw [truncClamp_apply, max_eq_right ((neg_nonpos.mpr hb).trans (le_min (hX i ω) hb))]

private theorem memLp_truncClamp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (b : ℕ → ℝ) {i : ℕ} (hX : Measurable (X i))
    {n : ℕ} (hb : 0 ≤ b n) (q : ℝ≥0∞) : MemLp (truncClamp X b i n) q P := by
  have hm : Measurable (truncClamp X b i n) := by
    rw [show truncClamp X b i n = fun ω ↦ max (-b n) (min (X i ω) (b n)) from
      funext (truncClamp_apply X b i n)]
    exact measurable_const.max (hX.min measurable_const)
  exact MemLp.of_bound hm.aestronglyMeasurable (b n) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_truncClamp_le X b hb ω)

private theorem integral_le_const_mul_tail {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {u : Ω → ℝ} {i : ℕ} {t M : ℝ}
    (hX_meas : Measurable (X i)) (hu_int : Integrable u P)
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hdom : IsStochasticallyDominated X P Y PY)
    (hu_le : ∀ ω, u ω ≤ {ω' | t < |X i ω'|}.indicator (fun _ ↦ M) ω) :
    ∫ ω, u ω ∂P ≤ M * PY.real {ω' | t < |Y ω'|} := by
  have hmeas : NullMeasurableSet {ω | t < |X i ω|} P :=
    hX_meas.aemeasurable.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
  calc ∫ ω, u ω ∂P
      ≤ ∫ ω, {ω' | t < |X i ω'|}.indicator (fun _ ↦ M) ω ∂P :=
        integral_mono hu_int ((integrable_const M).indicator₀ hmeas) hu_le
    _ = M * P.real {ω | t < |X i ω|} := by
        rw [integral_indicator₀ hmeas, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ M * PY.real {ω' | t < |Y ω'|} :=
        mul_le_mul_of_nonneg_left (isStochasticallyDominated_iff.mp hdom i t ht) hM

private theorem truncClamp_sub_truncInd_eq_of_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ i ω, 0 ≤ X i ω) (b : ℕ → ℝ) {i n : ℕ} (hb : 0 ≤ b n) (ω : Ω) :
    truncClamp X b i n ω - truncInd X b i n ω =
      {ω' | b n < |X i ω'|}.indicator (fun _ ↦ b n) ω := by
  rw [truncClamp_eq_min_of_nonneg hX b hb ω, truncInd_apply]
  have habs : |X i ω| = X i ω := abs_of_nonneg (hX i ω)
  split_ifs with hle
  · rw [min_eq_left (habs ▸ hle), sub_self, indicator_of_notMem (not_lt.mpr hle)]
  · rw [min_eq_right (le_of_not_ge (habs ▸ hle)), sub_zero, indicator_of_mem (lt_of_not_ge hle)]

private theorem truncClamp_sub_le_indicator {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ i ω, 0 ≤ X i ω) (b : ℕ → ℝ) {i n N : ℕ}
    (hbn : 0 ≤ b n) (hbnN : b n ≤ b N) (ω : Ω) :
    truncClamp X b i N ω - truncClamp X b i n ω ≤
      {ω' | b n < |X i ω'|}.indicator (fun _ ↦ b N) ω := by
  rw [truncClamp_eq_min_of_nonneg hX b (hbn.trans hbnN) ω, truncClamp_eq_min_of_nonneg hX b hbn ω]
  by_cases h : X i ω ≤ b n
  · rw [min_eq_left h, min_eq_left (h.trans hbnN), sub_self,
      indicator_of_notMem (by simp [abs_of_nonneg (hX i ω), h])]
  · rw [indicator_of_mem (by rw [mem_ofPred, abs_of_nonneg (hX i ω)]; exact lt_of_not_ge h)]
    linarith [min_le_right (X i ω) (b N), le_min (hX i ω) hbn]

private theorem integral_sq_truncClamp_sub_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    {Y : Ω' → ℝ} {b : ℕ → ℝ} {i n N : ℕ} (hbn : 0 ≤ b n) (hbnN : b n ≤ b N)
    (hdom : IsStochasticallyDominated X P Y PY) :
    ∫ ω, (truncClamp X b i N ω - truncClamp X b i n ω) ^ 2 ∂P ≤
      (b N) ^ 2 * PY.real {ω' | b n < |Y ω'|} := by
  refine integral_le_const_mul_tail (hX_meas i)
    ((memLp_truncClamp b (hX_meas i) (hbn.trans hbnN) 2).sub
      (memLp_truncClamp b (hX_meas i) hbn 2)).integrable_sq hbn (sq_nonneg _) hdom fun ω ↦ ?_
  have hnonneg : 0 ≤ truncClamp X b i N ω - truncClamp X b i n ω := by
    rw [truncClamp_eq_min_of_nonneg hX_nonneg b (hbn.trans hbnN) ω,
      truncClamp_eq_min_of_nonneg hX_nonneg b hbn ω]
    exact sub_nonneg.mpr (min_le_min le_rfl hbnN)
  have hle := truncClamp_sub_le_indicator hX_nonneg b (i := i) hbn hbnN ω
  by_cases hω : ω ∈ {ω' | b n < |X i ω'|}
  · rw [indicator_of_mem hω] at hle ⊢; nlinarith
  · rw [indicator_of_notMem hω] at hle ⊢; rw [le_antisymm hle hnonneg]; norm_num

private theorem integral_sq_truncClamp_dyadic_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    {Y : Ω' → ℝ} {b : ℕ → ℝ} {i : ℕ} (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY) (m : ℕ) :
    ∫ ω, (truncClamp X b i (2 ^ m) ω) ^ 2 ∂P ≤
      (b 1) ^ 2 +
        ∑ k ∈ Finset.Icc 1 m, (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} := by
  have hshell : ∀ ω, (truncClamp X b i (2 ^ m) ω) ^ 2 ≤ (b 1) ^ 2 + ∑ k ∈ Finset.Icc 1 m,
      {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω := by
    intro ω; induction m with
    | zero =>
      simp only [pow_zero, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
        (abs_truncClamp_le X b (i := i) (hb_pos 1 le_rfl).le ω) 2)
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.add_sub_cancel]
      by_cases h : |X i ω| ≤ b (2 ^ k)
      · have hle2 := hb_mono (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k))
        have hbk := (hb_pos (2 ^ k) Nat.one_le_two_pow).le
        rw [truncClamp_eq_min_of_nonneg hX_nonneg b (hbk.trans hle2) ω,
          min_eq_left (((le_abs_self _).trans h).trans hle2),
          ← min_eq_left ((le_abs_self _).trans h), ← truncClamp_eq_min_of_nonneg hX_nonneg b hbk ω]
        linarith [indicator_nonneg (s := {ω' | b (2 ^ k) < |X i ω'|})
          (fun _ _ ↦ sq_nonneg (b (2 ^ (k + 1)))) ω]
      · rw [indicator_of_mem (not_le.mp h)]
        have hsq : (truncClamp X b i (2 ^ (k + 1)) ω) ^ 2 ≤ (b (2 ^ (k + 1))) ^ 2 :=
          (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
            (abs_truncClamp_le X b (i := i)
              (hb_pos (2 ^ (k + 1)) Nat.one_le_two_pow).le ω) 2)
        have hrest : 0 ≤ (b 1) ^ 2 + ∑ r ∈ Finset.Icc 1 k,
            {ω' | b (2 ^ (r - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ r)) ^ 2) ω :=
          add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ ↦
            indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
        linarith
  have hmeas_set : ∀ k, NullMeasurableSet {ω | b (2 ^ (k - 1)) < |X i ω|} P := fun k ↦
    (hX_meas i).aemeasurable.nullMeasurable
      (isOpen_lt continuous_const continuous_abs).measurableSet
  have hind_int : ∀ k,
      Integrable ({ω | b (2 ^ (k - 1)) < |X i ω|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2)) P :=
    fun k ↦ (integrable_const ((b (2 ^ k)) ^ 2)).indicator₀ (hmeas_set k)
  calc ∫ ω, (truncClamp X b i (2 ^ m) ω) ^ 2 ∂P
      ≤ ∫ ω, ((b 1) ^ 2 + ∑ k ∈ Finset.Icc 1 m,
          {ω' | b (2 ^ (k - 1)) < |X i ω'|}.indicator (fun _ ↦ (b (2 ^ k)) ^ 2) ω) ∂P :=
        integral_mono (memLp_truncClamp b (hX_meas i)
          (hb_pos (2 ^ m) Nat.one_le_two_pow).le 2).integrable_sq
          ((integrable_const _).add (integrable_finsetSum _ fun k _ ↦ hind_int k)) hshell
    _ = (b 1) ^ 2 + ∑ k ∈ Finset.Icc 1 m,
          (b (2 ^ k)) ^ 2 * P.real {ω | b (2 ^ (k - 1)) < |X i ω|} := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ ↦ hind_int k),
          integral_const, probReal_univ, one_smul, integral_finsetSum _ fun k _ ↦ hind_int k]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [integral_indicator₀ (hmeas_set k), setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ (b 1) ^ 2 +
          ∑ k ∈ Finset.Icc 1 m, (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} :=
        add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (isStochasticallyDominated_iff.mp hdom i (b (2 ^ (k - 1)))
            (hb_pos (2 ^ (k - 1)) Nat.one_le_two_pow).le) (sq_nonneg _)) _

/-! ## Rio Dyadic Inequality and Variance Bounds for Clamped Truncations -/

private theorem rio_clamp_dyadic_max_bound {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    {Y : Ω' → ℝ} {b : ℕ → ℝ} (hb_mono : Monotone b) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY) (n : ℕ) (ω : Ω) :
    maximalDyadicClampPartialSum X P b n ω ≤
      (∑ m ∈ Finset.Icc 1 n, finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ (m - 1)),
          (truncClamp X b i (2 ^ (m - 1)) ω - ∫ ω', truncClamp X b i (2 ^ (m - 1)) ω' ∂P))) +
      (∑ m ∈ Finset.Icc 1 n, finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
          clampDiffCentered X P b i m ω)) +
      ∑ m ∈ Finset.Icc 1 n,
        (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
  rw [maximalDyadicClampPartialSum]
  refine (finsetMaxAbs_le_iff (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
      (hb_pos (2 ^ m) Nat.one_le_two_pow).le) measureReal_nonneg))).mpr fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨_, hjn⟩
  let D : ℕ → ℝ := fun m ↦
    dyadicClampPartialSum X P b m j ω - dyadicClampPartialSum X P b m ((j / 2 ^ m) * 2 ^ m) ω
  have htele : dyadicClampPartialSum X P b n j ω = ∑ m ∈ Finset.Icc 1 n, (D m - D (m - 1)) := by
    rw [sum_Icc_sub_pred D n]
    simp [D, Nat.div_eq_zero_iff.mpr (Or.inr hjn), dyadicClampPartialSum]
  rw [htele, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  let k := j / 2 ^ m
  have hk_mem : k ∈ Finset.range (2 ^ (n - m)) := Finset.mem_range.mpr
    (Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.add_sub_of_le hmn]))
  have hpow_m : 2 ^ m = 2 ^ (m - 1) * 2 := by conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
  have hdiv_eq : j / 2 ^ (m - 1) = 2 * k + (j / 2 ^ (m - 1)) % 2 := by
    have h1 := (Nat.div_add_mod (j / 2 ^ (m - 1)) 2).symm
    have h2 : (j / 2 ^ (m - 1)) / 2 = k := by dsimp [k]; rw [hpow_m, Nat.div_div_eq_div_mul]
    rwa [h2] at h1
  have hlevel : |dyadicClampPartialSum X P b (m - 1) ((j / 2 ^ (m - 1)) * 2 ^ (m - 1)) ω -
        dyadicClampPartialSum X P b (m - 1) (k * 2 ^ m) ω| ≤
      finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) (k' * 2 ^ m + 2 ^ (m - 1)),
          (truncClamp X b i (2 ^ (m - 1)) ω - ∫ ω', truncClamp X b i (2 ^ (m - 1)) ω' ∂P)) := by
    rcases show (j / 2 ^ (m - 1)) % 2 = 0 ∨ (j / 2 ^ (m - 1)) % 2 = 1 by omega with h0 | h1
    · rw [show (j / 2 ^ (m - 1)) * 2 ^ (m - 1) = k * 2 ^ m by
        rw [hdiv_eq, h0, add_zero, hpow_m]; ring, sub_self, abs_zero]
      exact finsetMaxAbs_nonneg _ _
    · rw [show (j / 2 ^ (m - 1)) * 2 ^ (m - 1) = k * 2 ^ m + 2 ^ (m - 1) by
        rw [hdiv_eq, h1, hpow_m]; ring, dyadicClampPartialSum, dyadicClampPartialSum,
        sum_Icc_sub_sum_Icc (Nat.le_add_right (k * 2 ^ m) (2 ^ (m - 1)))]
      exact abs_le_finsetMaxAbs
        (f := fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) (k' * 2 ^ m + 2 ^ (m - 1)),
          (truncClamp X b i (2 ^ (m - 1)) ω - ∫ ω', truncClamp X b i (2 ^ (m - 1)) ω' ∂P))
        hk_mem
  have hkm_le : k * 2 ^ m ≤ j := Nat.div_mul_le_self j (2 ^ m)
  have hj_lt_succ : j < (k + 1) * 2 ^ m := by
    have := Nat.div_add_mod j (2 ^ m); have := Nat.mod_lt j (pow_pos zero_lt_two m)
    dsimp [k]; nlinarith
  have hsub_Icc : Finset.Icc (k * 2 ^ m + 1) j ⊆ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m) :=
    fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega
  let Δ : ℕ → Ω → ℝ := fun i ω' ↦ truncClamp X b i (2 ^ m) ω' - truncClamp X b i (2 ^ (m - 1)) ω'
  have hbm1 : 0 < b (2 ^ (m - 1)) := hb_pos (2 ^ (m - 1)) Nat.one_le_two_pow
  have hbm_mono : b (2 ^ (m - 1)) ≤ b (2 ^ m) :=
    hb_mono (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1))
  have hΔ_nonneg : ∀ i ω', 0 ≤ Δ i ω' := fun i ω' ↦ by
    dsimp [Δ]; rw [truncClamp_eq_min_of_nonneg hX_nonneg b hbm1.le ω',
      truncClamp_eq_min_of_nonneg hX_nonneg b (hbm1.le.trans hbm_mono) ω']
    exact sub_nonneg.mpr (min_le_min le_rfl hbm_mono)
  have htrunc : |(dyadicClampPartialSum X P b m j ω - dyadicClampPartialSum X P b m (k * 2 ^ m) ω) -
      (dyadicClampPartialSum X P b (m - 1) j ω -
        dyadicClampPartialSum X P b (m - 1) (k * 2 ^ m) ω)| ≤
      finsetMaxAbs (Finset.range (2 ^ (n - m)))
        (fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) ((k' + 1) * 2 ^ m),
          clampDiffCentered X P b i m ω) +
      (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
    rw [dyadicClampPartialSum, dyadicClampPartialSum, dyadicClampPartialSum, dyadicClampPartialSum,
      sum_Icc_sub_sum_Icc hkm_le, sum_Icc_sub_sum_Icc hkm_le, ← Finset.sum_sub_distrib]
    have hterm : ∀ i, |(truncClamp X b i (2 ^ m) ω - ∫ ω', truncClamp X b i (2 ^ m) ω' ∂P) -
        (truncClamp X b i (2 ^ (m - 1)) ω - ∫ ω', truncClamp X b i (2 ^ (m - 1)) ω' ∂P)| ≤
        Δ i ω + ∫ ω', Δ i ω' ∂P := fun i ↦ by
      rw [show (truncClamp X b i (2 ^ m) ω - ∫ ω', truncClamp X b i (2 ^ m) ω' ∂P) -
          (truncClamp X b i (2 ^ (m - 1)) ω - ∫ ω', truncClamp X b i (2 ^ (m - 1)) ω' ∂P) =
          Δ i ω - ∫ ω', Δ i ω' ∂P by
        dsimp [Δ]; rw [integral_sub ((memLp_truncClamp b (hX_meas i) (hbm1.le.trans hbm_mono)
          1).integrable le_rfl) ((memLp_truncClamp b (hX_meas i) hbm1.le 1).integrable le_rfl)]
        ring]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (hΔ_nonneg i ω), abs_of_nonneg (integral_nonneg (hΔ_nonneg i))])
    have hsum1 : |∑ i ∈ Finset.Icc (k * 2 ^ m + 1) j, _| ≤
        ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), (Δ i ω + ∫ ω', Δ i ω' ∂P) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun i _ _ ↦
          add_nonneg (hΔ_nonneg i ω) (integral_nonneg (hΔ_nonneg i))))
    have hsplit_s : ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
          (Δ i ω + ∫ ω', Δ i ω' ∂P) =
        (∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), clampDiffCentered X P b i m ω) +
        2 * ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), ∫ ω', Δ i ω' ∂P := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [clampDiffCentered, Δ]; ring
    have hbias : 2 * ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), ∫ ω', Δ i ω' ∂P ≤
        (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
      have hint_s : ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m), ∫ ω', Δ i ω' ∂P ≤
          ∑ _i ∈ Finset.Icc (k * 2 ^ m + 1) ((k + 1) * 2 ^ m),
            b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} :=
        Finset.sum_le_sum fun i _ ↦ integral_le_const_mul_tail (hX_meas i)
          (((memLp_truncClamp b (hX_meas i) (hbm1.le.trans hbm_mono) 1).integrable le_rfl).sub
            ((memLp_truncClamp b (hX_meas i) hbm1.le 1).integrable le_rfl))
          hbm1.le (hbm1.le.trans hbm_mono) hdom
          (truncClamp_sub_le_indicator hX_nonneg b hbm1.le hbm_mono)
      rw [Finset.sum_const, Nat.card_Icc, add_mul, one_mul, Nat.add_right_comm,
        Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hint_s
      rw [show (k + 1) * 2 ^ m = k * 2 ^ m + 2 ^ m by ring]
      calc 2 * ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + 2 ^ m), ∫ ω', Δ i ω' ∂P
          ≤ 2 * ((2 : ℝ) ^ m * (b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|})) :=
            mul_le_mul_of_nonneg_left hint_s zero_le_two
        _ = (2 : ℝ) ^ (m + 1) * b (2 ^ m) * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := by
            rw [pow_succ']; ring
    exact hsum1.trans (hsplit_s.le.trans (add_le_add ((le_abs_self _).trans
      (abs_le_finsetMaxAbs (f := fun k' ↦ ∑ i ∈ Finset.Icc (k' * 2 ^ m + 1) ((k' + 1) * 2 ^ m),
        clampDiffCentered X P b i m ω) hk_mem)) hbias))
  rw [show D m - D (m - 1) =
      (dyadicClampPartialSum X P b (m - 1) ((j / 2 ^ (m - 1)) * 2 ^ (m - 1)) ω -
        dyadicClampPartialSum X P b (m - 1) (k * 2 ^ m) ω) +
      ((dyadicClampPartialSum X P b m j ω - dyadicClampPartialSum X P b m (k * 2 ^ m) ω) -
        (dyadicClampPartialSum X P b (m - 1) j ω -
          dyadicClampPartialSum X P b (m - 1) (k * 2 ^ m) ω)) by dsimp [D, k]; ring, add_assoc]
  exact (abs_add_le _ _).trans (add_le_add hlevel htrunc)

private theorem tendstoInMeasure_monotone_block_sum_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {C p a b_exp : ℝ} {L : ℝ → ℝ}
    (hb_exp : 0 < b_exp) (hab : a + b_exp = 1 / p) (hL : IsRegularSlowlyVarying L (1 / p))
    (hvar : HasMonotoneVarianceBound X P C)
    (hi_end : ℕ → ℕ → ℕ) (hhi_le : ∀ m k, (Finset.Icc (k * 2 ^ m + 1) (hi_end m k)).card ≤ 2 ^ m)
    (g : ℕ → ℝ → ℝ) (hg_mono : ∀ m x y, x ≤ y → g m x ≤ g m y)
    (hg_lp : ∀ m i, MemLp (fun ω ↦ g m (X i ω)) 2 P)
    (v : ℕ → ℝ) (hv_nonneg : ∀ m, 0 ≤ v m)
    (hv_bound : ∀ m i, ∫ ω, (g m (X i ω)) ^ 2 ∂P ≤ v m)
    (hlim_v : ∀ ε₁ > 0, Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n,
      (2 : ℝ) ^ n * v m / (rioLambda a b_exp L ε₁ m n) ^ 2) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ (∑ m ∈ Finset.Icc 1 n,
      finsetMaxAbs (Finset.range (2 ^ (n - m))) (fun k ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1)
        (hi_end m k), (g m (X i ω) - ∫ ω', g m (X i ω') ∂P))) / normalizer p L (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_le]
  intro ε hε
  let C₁ : ℝ := (2 : ℝ) ^ b_exp / ((2 : ℝ) ^ b_exp - 1)
  have hB : 1 < (2 : ℝ) ^ b_exp := Real.one_lt_rpow (by norm_num) hb_exp
  have hC₁_pos : 0 < C₁ := div_pos (zero_lt_one.trans hB) (sub_pos.mpr hB)
  let ε₁ : ℝ := ε / C₁
  have hε₁ : 0 < ε₁ := div_pos hε hC₁_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (hlim_v ε₁ hε₁).const_mul (max C 0))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let B_block : ℕ → ℕ → Ω → ℝ := fun m k ω ↦ ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (hi_end m k),
    (g m (X i ω) - ∫ ω', g m (X i ω') ∂P)
  have hprob : P.real {ω | (∑ m ∈ Finset.Icc 1 n, rioLambda a b_exp L ε₁ m n) ≤
      ∑ m ∈ Finset.Icc 1 n, finsetMaxAbs (Finset.range (2 ^ (n - m))) (fun k ↦ B_block m k ω)} ≤
      max C 0 * ∑ m ∈ Finset.Icc 1 n, (2 : ℝ) ^ n * v m / (rioLambda a b_exp L ε₁ m n) ^ 2 := by
    refine measureReal_sum_finsetMaxAbs_ge_le (P := P) hn B_block
      (fun m ↦ rioLambda a b_exp L ε₁ m n) v (C := max C 0)
      (fun m _ ↦ by rw [rioLambda_apply]; positivity [Real.rpow_pos_of_pos zero_lt_two b_exp,
        Real.rpow_pos_of_pos zero_lt_two a, hL.pos (pow_pos zero_lt_two n)])
      (fun m _ k _ ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ (hg_lp m i).aemeasurable.sub_const _)
      (fun m _ k _ ↦ by
        rw [show B_block m k = ∑ i ∈ Finset.Icc (k * 2 ^ m + 1) (hi_end m k),
          ((fun ω ↦ g m (X i ω)) - fun _ ↦ ∫ ω', g m (X i ω') ∂P) by ext ω; simp [B_block]]
        exact (memLp_finsetSum' _ fun i _ ↦ (hg_lp m i).sub (memLp_const _)).integrable_sq)
      fun m _ k _ ↦ ?_
    let s := Finset.Icc (k * 2 ^ m + 1) (hi_end m k)
    have hvar_sum : variance (∑ i ∈ s, fun ω ↦ g m (X i ω)) P ≤
        max C 0 * ∑ i ∈ s, variance (fun ω ↦ g m (X i ω)) P := by
      rcases le_or_gt (k * 2 ^ m + 1) (hi_end m k) with hne | hemp
      · rw [show s = Finset.Icc (k * 2 ^ m + 1) (k * 2 ^ m + (hi_end m k - k * 2 ^ m)) by
          dsimp [s]; congr 1; omega]
        exact hvar.variance_sum_le (fun _ ↦ g m) (fun _ _ ↦ hg_mono m)
          (fun i _ ↦ hg_lp m i) (k * 2 ^ m) (by omega)
      · simp [Finset.Icc_eq_empty_of_lt hemp, s]
    calc ∫ ω, (B_block m k ω) ^ 2 ∂P
        = variance (∑ i ∈ s, fun ω ↦ g m (X i ω)) P :=
          integral_sum_centered_sq_eq_variance s (fun i ω ↦ g m (X i ω)) fun i _ ↦ hg_lp m i
      _ ≤ max C 0 * ∑ i ∈ s, variance (fun ω ↦ g m (X i ω)) P := hvar_sum
      _ ≤ max C 0 * ∑ i ∈ s, ∫ ω, (g m (X i ω)) ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            variance_le_expectation_sq (hg_lp m i).aestronglyMeasurable) (le_max_right C 0)
      _ ≤ max C 0 * ∑ _i ∈ s, v m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hv_bound m i) (le_max_right C 0)
      _ = max C 0 * (s.card : ℝ) * v m := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ max C 0 * (2 : ℝ) ^ m * v m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hhi_le m k) (le_max_right C 0))
          (hv_nonneg m)
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans hprob
  simp only [mem_ofPred] at hω ⊢
  have hb2n : 0 < normalizer p L (2 ^ n) := hL.normalizer_pos Nat.one_le_two_pow
  rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ finsetMaxAbs_nonneg _ _) hb2n.le),
    le_div_iff₀ hb2n] at hω
  have hlam := sum_rioLambda_le hab hb_exp hε₁.le (fun _ hx ↦ hL.pos hx) n
  rw [show C₁ * ε₁ * normalizer p L (2 ^ n) = ε * normalizer p L (2 ^ n) by
    dsimp [ε₁]; rw [mul_div_cancel₀ _ hC₁_pos.ne']] at hlam
  exact hlam.trans hω

private theorem thm_extension_dyadic_clamp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p C : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hL : IsRegularSlowlyVarying L (1 / p))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    (hvar : HasMonotoneVarianceBound X P C) (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ maximalDyadicClampPartialSum X P (normalizer p L) n ω / normalizer p L (2 ^ n))
      atTop (fun _ ↦ (0 : ℝ)) := by
  let b := normalizer p L
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have h1p_gt : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp_pos hp2
  let a : ℝ := (1 / 2 + 1 / p) / 2
  let b_exp : ℝ := (1 / p - 1 / 2) / 2
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hb_exp : 0 < b_exp := by dsimp [b_exp]; linarith
  have hab : a + b_exp = 1 / p := by dsimp [a, b_exp]; ring
  let g₁ : ℕ → ℝ → ℝ := fun m x ↦ min (max x 0) (b (2 ^ (m - 1)))
  have hb_pos : ∀ k, 0 ≤ b (2 ^ k) := fun _ ↦ (hL.normalizer_pos Nat.one_le_two_pow).le
  have hg₁_eq : ∀ m i, (fun ω ↦ g₁ m (X i ω)) = truncClamp X b i (2 ^ (m - 1)) := fun m i ↦ by
    ext ω; dsimp [g₁]
    rw [truncClamp_eq_min_of_nonneg hX_nonneg b (hb_pos _) ω, max_eq_left (hX_nonneg i ω)]
  let g₂ : ℕ → ℝ → ℝ := fun m x ↦ min (max x 0) (b (2 ^ m)) - min (max x 0) (b (2 ^ (m - 1)))
  have hg₂_mono : ∀ m x y, x ≤ y → g₂ m x ≤ g₂ m y := fun m x y hxy ↦ by
    dsimp [g₂]
    have hbm_mono := hL.normalizer_mono (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1))
    have hmax := max_le_max hxy (le_refl (0 : ℝ))
    by_cases h1 : max x 0 ≤ b (2 ^ (m - 1))
    · rw [min_eq_left (h1.trans hbm_mono), min_eq_left h1, sub_self]
      exact sub_nonneg.mpr (min_le_min le_rfl hbm_mono)
    · rw [min_eq_right (le_of_not_ge h1), min_eq_right ((le_of_not_ge h1).trans hmax)]
      exact sub_le_sub_right (min_le_min hmax le_rfl) _
  have hg₂_eq : ∀ m i, (fun ω ↦ g₂ m (X i ω)) =
      fun ω ↦ truncClamp X b i (2 ^ m) ω - truncClamp X b i (2 ^ (m - 1)) ω := fun m i ↦ by
    ext ω; dsimp [g₂]; rw [truncClamp_eq_min_of_nonneg hX_nonneg b (hb_pos _) ω,
      truncClamp_eq_min_of_nonneg hX_nonneg b (hb_pos _) ω, max_eq_left (hX_nonneg i ω)]
  have h1_lp : ∀ m i, MemLp (fun ω ↦ g₁ m (X i ω)) 2 P := fun m i ↦
    (hg₁_eq m i).symm ▸ memLp_truncClamp b (hX_meas i) (hb_pos _) 2
  have h1_v : ∀ m i, ∫ ω, (g₁ m (X i ω)) ^ 2 ∂P ≤ (b 1) ^ 2 + ∑ k ∈ Finset.Icc 1 (m - 1),
      (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|} := fun m i ↦ by
    simp only [congr_fun (hg₁_eq m i)]
    exact integral_sq_truncClamp_dyadic_le hX_nonneg hX_meas hL.normalizer_mono
      (fun _ hn ↦ hL.normalizer_pos hn) hdom (m - 1)
  have hlim1 := tendstoInMeasure_monotone_block_sum_div hb_exp hab hL hvar
    (fun m k ↦ k * 2 ^ m + 2 ^ (m - 1))
    (fun m _ ↦ by rw [Nat.card_Icc, Nat.add_right_comm, Nat.add_sub_cancel_left]
                  exact Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1))
    g₁ (fun _ _ _ hxy ↦ min_le_min (max_le_max hxy le_rfl) le_rfl) h1_lp
    (fun m ↦ (b 1) ^ 2 + ∑ k ∈ Finset.Icc 1 (m - 1),
      (b (2 ^ k)) ^ 2 * PY.real {ω' | b (2 ^ (k - 1)) < |Y ω'|})
    (fun _ ↦ add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg))
    h1_v (fun _ hε₁ ↦ tendsto_rio_variance_sum_first ha hb_exp hab hε₁ hL htail)
  have h2_lp : ∀ m i, MemLp (fun ω ↦ g₂ m (X i ω)) 2 P := fun m i ↦ (hg₂_eq m i).symm ▸
    (memLp_truncClamp b (hX_meas i) (hb_pos _) 2).sub (memLp_truncClamp b (hX_meas i) (hb_pos _) 2)
  have h2_v : ∀ m i, ∫ ω, (g₂ m (X i ω)) ^ 2 ∂P ≤
      (b (2 ^ m)) ^ 2 * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|} := fun m i ↦ by
    simp only [congr_fun (hg₂_eq m i)]
    exact integral_sq_truncClamp_sub_le hX_nonneg hX_meas (hb_pos _)
      (hL.normalizer_mono (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le m 1))) hdom
  have hlim2 := tendstoInMeasure_monotone_block_sum_div hb_exp hab hL hvar
    (fun m k ↦ (k + 1) * 2 ^ m)
    (fun _ _ ↦ by rw [Nat.card_Icc, add_mul, one_mul, Nat.add_right_comm, Nat.add_sub_cancel_left])
    g₂ hg₂_mono h2_lp (fun m ↦ (b (2 ^ m)) ^ 2 * PY.real {ω' | b (2 ^ (m - 1)) < |Y ω'|})
    (fun _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg) h2_v fun _ hε₁ ↦ by
      simpa only [mul_assoc] using tendsto_rio_variance_sum_second ha hab hε₁ hL htail
  refine tendstoInMeasure_zero_of_abs_le (Eventually.of_forall fun n ω ↦ ?_)
    (tendstoInMeasure_zero_add (tendstoInMeasure_zero_add
      (by simpa only [congr_fun (hg₁_eq _ _)] using hlim1)
      (by simpa only [clampDiffCentered, congr_fun (hg₂_eq _ _)] using hlim2))
      (tendstoInMeasure_zero_of_tendsto_const (P := P)
        (tendsto_dyadic_bias_sum_div hp_pos hL htail)))
  have hb2n : 0 < b (2 ^ n) := hL.normalizer_pos Nat.one_le_two_pow
  rw [maximalDyadicClampPartialSum, abs_of_nonneg (div_nonneg (finsetMaxAbs_nonneg _ _) hb2n.le),
    ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (rio_clamp_dyadic_max_bound hX_nonneg hX_meas hL.normalizer_mono
    (fun _ hn ↦ hL.normalizer_pos hn) hdom n ω) hb2n.le

/-! ## Nonnegative Extension and Full Theorem 7 (`thm_extension`) -/

private theorem tendsto_dyadic_clamp_vs_ind_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsFiniteMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ finsetMaxAbs (Finset.Ico 1 (2 ^ n))
      (fun j ↦ ∑ i ∈ Finset.Icc 1 j, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω)) /
      b (2 ^ n)) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  refine fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (htail.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hb2n : 0 < b (2 ^ n) := hb_pos (2 ^ n) Nat.one_le_two_pow
  have hsub : {ω | ε < |finsetMaxAbs (Finset.Ico 1 (2 ^ n))
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
          (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω)) / b (2 ^ n)|} ⊆
      ⋃ i ∈ Finset.Ico 1 (2 ^ n), {ω | b (2 ^ n) < |X i ω|} := by
    intro ω hω; simp only [mem_ofPred, mem_iUnion] at hω ⊢; by_contra! hall
    have hzero : finsetMaxAbs (Finset.Ico 1 (2 ^ n)) (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
        (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω)) = 0 :=
      le_antisymm ((finsetMaxAbs_le_iff le_rfl).mpr fun j hj ↦ by
        rw [Finset.sum_eq_zero fun i hi ↦ ?_, abs_zero]
        rw [truncClamp_sub_truncInd_eq_of_nonneg hX_nonneg b hb2n.le ω, indicator_of_notMem
          (not_lt.mpr (hall i (by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj hi ⊢; omega)))])
        (finsetMaxAbs_nonneg _ _)
    rw [hzero, zero_div, abs_zero] at hω; linarith
  calc P.real _ ≤ P.real (⋃ i ∈ Finset.Ico 1 (2 ^ n), {ω | b (2 ^ n) < |X i ω|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ i ∈ Finset.Ico 1 (2 ^ n), P.real {ω | b (2 ^ n) < |X i ω|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ Finset.Ico 1 (2 ^ n), PY.real {ω' | b (2 ^ n) < |Y ω'|} :=
        Finset.sum_le_sum fun i _ ↦ isStochasticallyDominated_iff.mp hdom i (b (2 ^ n)) hb2n.le
    _ = ((2 ^ n - 1 : ℕ) : ℝ) * PY.real {ω' | b (2 ^ n) < |Y ω'|} := by
        simp [Finset.sum_const, Nat.card_Ico]
    _ ≤ ((2 ^ n : ℕ) : ℝ) * PY.real {ω' | b (2 ^ n) < |Y ω'|} :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 ^ n) 1) measureReal_nonneg

private theorem tendsto_dyadic_clamp_vs_ind_mean {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {b : ℕ → ℝ}
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    (hb_pos : ∀ n ≥ 1, 0 < b n) (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | b n < |Y ω'|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ finsetMaxAbs (Finset.Ico 1 (2 ^ n)) (fun j ↦ ∑ i ∈ Finset.Icc 1 j,
      ∫ ω, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω) ∂P) / b (2 ^ n))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
    (htail.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hb2n : 0 < b (2 ^ n) := hb_pos (2 ^ n) Nat.one_le_two_pow
  rw [Real.norm_of_nonneg (div_nonneg (finsetMaxAbs_nonneg _ _) hb2n.le), div_le_iff₀ hb2n]
  dsimp only [Function.comp_def]
  rw [finsetMaxAbs_le_iff (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hb2n.le)]
  refine fun j hj ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hiterm : ∀ i, |∫ ω, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω) ∂P| ≤
      PY.real {ω' | b (2 ^ n) < |Y ω'|} * b (2 ^ n) := fun i ↦ by
    have hmeas : NullMeasurableSet {ω | b (2 ^ n) < |X i ω|} P := (hX_meas i).aemeasurable
      |>.nullMeasurable (isOpen_lt continuous_const continuous_abs).measurableSet
    rw [show (fun ω ↦ truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω) =
        {ω | b (2 ^ n) < |X i ω|}.indicator (fun _ ↦ b (2 ^ n)) by
      ext ω; exact truncClamp_sub_truncInd_eq_of_nonneg hX_nonneg b hb2n.le ω,
      integral_indicator₀ hmeas, setIntegral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg measureReal_nonneg, abs_of_pos hb2n]
    exact mul_le_mul_of_nonneg_right
      (isStochasticallyDominated_iff.mp hdom i (b (2 ^ n)) hb2n.le) hb2n.le
  calc ∑ i ∈ Finset.Icc 1 j, |∫ ω, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω) ∂P|
      ≤ ∑ _i ∈ Finset.Icc 1 j, (PY.real {ω' | b (2 ^ n) < |Y ω'|} * b (2 ^ n)) :=
        Finset.sum_le_sum fun i _ ↦ hiterm i
    _ = (j : ℝ) * (PY.real {ω' | b (2 ^ n) < |Y ω'|} * b (2 ^ n)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ((2 ^ n : ℕ) : ℝ) * PY.real {ω' | b (2 ^ n) < |Y ω'|} * b (2 ^ n) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le) (mul_nonneg measureReal_nonneg hb2n.le)

/-- **Nonnegative case of Theorem 7 (`thm_extension_nonneg`, Section 3, lines 528–547)**:
if `{X_n}` is nonnegative, stochastically dominated by `Y`, satisfies the monotone-transformation
variance bound (3.1), and `n * PY(|Y| > b_n) → 0`, then the normalized maximal centered partial sum
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])| / b_n` converges in probability
to `0`. -/
theorem thm_extension_nonneg {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p C : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hL : IsRegularSlowlyVarying L (1 / p))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω) (hX_meas : ∀ i, Measurable (X i))
    (hvar : HasMonotoneVarianceBound X P C) (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P (normalizer p L) n ω / normalizer p L n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let b := normalizer p L
  refine (lem_general (fun i ↦ (hX_meas i).aemeasurable) hL.normalizer_mono
    (fun _ hn ↦ hL.normalizer_pos hn) hL.exists_dyadic_ratio_bound hdom htail).mpr ?_
  refine tendstoInMeasure_zero_of_abs_le (Eventually.of_forall fun n ω ↦ ?_)
    (tendstoInMeasure_zero_add (tendstoInMeasure_zero_add
      (thm_extension_dyadic_clamp hp1 hp2 hL hX_nonneg hX_meas hvar hdom htail)
      (tendsto_dyadic_clamp_vs_ind_tail hX_nonneg (fun _ hn ↦ hL.normalizer_pos hn) hdom htail))
      (tendstoInMeasure_zero_of_tendsto_const (P := P) (tendsto_dyadic_clamp_vs_ind_mean hX_nonneg
        hX_meas (fun _ hn ↦ hL.normalizer_pos hn) hdom htail)))
  have hb2n : 0 < b (2 ^ n) := hL.normalizer_pos Nat.one_le_two_pow
  rw [maximalDyadicTruncPartialSum_apply, maximalDyadicClampPartialSum,
    abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _), abs_of_pos hb2n, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((finsetMaxAbs_le_iff (add_nonneg (add_nonneg
    (finsetMaxAbs_nonneg _ _) (finsetMaxAbs_nonneg _ _)) (finsetMaxAbs_nonneg _ _))).mpr
    fun j hj ↦ ?_) hb2n.le
  rw [show dyadicTruncPartialSum X P b n j ω = dyadicClampPartialSum X P b n j ω -
      ∑ i ∈ Finset.Icc 1 j, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω) +
      ∑ i ∈ Finset.Icc 1 j, ∫ ω', (truncClamp X b i (2 ^ n) ω' - truncInd X b i (2 ^ n) ω') ∂P by
    rw [dyadicTruncPartialSum_apply, dyadicClampPartialSum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_sub ((memLp_truncClamp b (hX_meas i) hb2n.le 1).integrable le_rfl)
        (integrable_truncInd (P := P) b (hX_meas i).aemeasurable (2 ^ n))]; ring]
  linarith [abs_add_le (dyadicClampPartialSum X P b n j ω -
      ∑ i ∈ Finset.Icc 1 j, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω))
    (∑ i ∈ Finset.Icc 1 j, ∫ ω', (truncClamp X b i (2 ^ n) ω' - truncInd X b i (2 ^ n) ω') ∂P),
    abs_sub (dyadicClampPartialSum X P b n j ω)
      (∑ i ∈ Finset.Icc 1 j, (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω)),
    abs_le_finsetMaxAbs (f := fun j' ↦ dyadicClampPartialSum X P b n j' ω) hj,
    abs_le_finsetMaxAbs (f := fun j' ↦ ∑ i ∈ Finset.Icc 1 j',
      (truncClamp X b i (2 ^ n) ω - truncInd X b i (2 ^ n) ω)) hj,
    abs_le_finsetMaxAbs (f := fun j' ↦ ∑ i ∈ Finset.Icc 1 j',
      ∫ ω', (truncClamp X b i (2 ^ n) ω' - truncInd X b i (2 ^ n) ω') ∂P) hj]

private theorem truncInd_posPart_sub_negPart {Ω : Type*} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    {i n : ℕ} (hb : 0 ≤ b n) (ω : Ω) :
    truncInd X b i n ω =
      truncInd (fun k ω' ↦ max (X k ω') 0) b i n ω -
        truncInd (fun k ω' ↦ max (-X k ω') 0) b i n ω := by
  simp only [truncInd_apply]
  by_cases h0 : 0 ≤ X i ω
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), abs_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h, sub_zero]
  · have hlt : X i ω < 0 := lt_of_not_ge h0
    rw [max_eq_right hlt.le, max_eq_left (neg_nonneg.mpr hlt.le), abs_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd hb h, zero_sub, abs_neg]
    split_ifs <;> ring

/-- **Theorem 7 (`thm_extension`, Section 3, lines 528–548)**:
for `1 ≤ p < 2`, `b_n = n^{1/p} L(n)` with `L` regularly slowly varying, and any sequence `{X_n}`
of random variables satisfying the monotone-transformation variance bound (3.1), if `{X_n}` is
stochastically dominated by `Y` and `n * PY(|Y| > b_n) → 0` as `n → ∞`, then the normalized
maximal centered partial sum
`max_{1 ≤ j ≤ n} |∑_{i=1}^j (X_i - E[X_i 1(|X_i| ≤ b_n)])| / b_n` converges in probability
to `0`. -/
theorem thm_extension {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {PY : Measure Ω'}
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} {p C : ℝ} {L : ℝ → ℝ}
    (hp1 : 1 ≤ p) (hp2 : p < 2) (hL : IsRegularSlowlyVarying L (1 / p))
    (hX_meas : ∀ i, Measurable (X i)) (hvar : HasMonotoneVarianceBound X P C)
    (hdom : IsStochasticallyDominated X P Y PY)
    (htail : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * PY.real {ω' | normalizer p L n < |Y ω'|}) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P (normalizer p L) n ω / normalizer p L n)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let b := normalizer p L
  let X_pos : ℕ → Ω → ℝ := fun i ω ↦ max (X i ω) 0
  let X_neg : ℕ → Ω → ℝ := fun i ω ↦ max (-X i ω) 0
  have hX_pos_meas : ∀ i, Measurable (X_pos i) := fun i ↦ (hX_meas i).max measurable_const
  have hX_neg_meas : ∀ i, Measurable (X_neg i) := fun i ↦ (hX_meas i).neg.max measurable_const
  have hdom_part : ∀ (s : ℝ → ℝ), (∀ x, |max (s x) 0| ≤ |x|) →
      IsStochasticallyDominated (fun i ω ↦ max (s (X i ω)) 0) P Y PY := fun s hs ↦
    isStochasticallyDominated_iff.mpr fun i t ht ↦
      (measureReal_mono (fun _ hω ↦ lt_of_lt_of_le hω (hs _)) (measure_ne_top P _)).trans
        (isStochasticallyDominated_iff.mp hdom i t ht)
  refine tendstoInMeasure_zero_of_abs_le ?_ (tendstoInMeasure_zero_add
    (thm_extension_nonneg hp1 hp2 hL (fun _ _ ↦ le_max_right _ _) hX_pos_meas hvar.posPart
      (hdom_part id fun x ↦ by rcases le_total 0 x with h | h <;> simp [h]) htail)
    (thm_extension_nonneg hp1 hp2 hL (fun _ _ ↦ le_max_right _ _) hX_neg_meas hvar.negPart
      (hdom_part Neg.neg fun x ↦ by rcases le_total x 0 with h | h <;> simp [h]) htail))
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hbn_pos : 0 < b n := hL.normalizer_pos hn
  rw [maximalCenteredTruncPartialSum_apply, maximalCenteredTruncPartialSum_apply,
    maximalCenteredTruncPartialSum_apply, abs_div, abs_of_nonneg (finsetMaxAbs_nonneg _ _),
    abs_of_pos hbn_pos, ← add_div]
  refine div_le_div_of_nonneg_right ((finsetMaxAbs_le_iff
    (add_nonneg (finsetMaxAbs_nonneg _ _) (finsetMaxAbs_nonneg _ _))).mpr fun j hj ↦ ?_)
    hbn_pos.le
  rw [show centeredTruncPartialSum X P b n j ω =
      centeredTruncPartialSum X_pos P b n j ω - centeredTruncPartialSum X_neg P b n j ω by
    rw [centeredTruncPartialSum_apply, centeredTruncPartialSum_apply,
      centeredTruncPartialSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hX_eq : X i ω = X_pos i ω - X_neg i ω := by
      dsimp [X_pos, X_neg]; rcases le_total 0 (X i ω) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [show (fun ω' ↦ truncInd X b i n ω') = fun ω' ↦ truncInd X_pos b i n ω' -
        truncInd X_neg b i n ω' by ext ω'; exact truncInd_posPart_sub_negPart X b hbn_pos.le ω',
      integral_sub (integrable_truncInd (P := P) b (hX_pos_meas i).aemeasurable n)
      (integrable_truncInd (P := P) b (hX_neg_meas i).aemeasurable n), hX_eq]; ring]
  exact (abs_sub _ _).trans (add_le_add
    (abs_le_finsetMaxAbs (f := fun j' ↦ centeredTruncPartialSum X_pos P b n j' ω) hj)
    (abs_le_finsetMaxAbs (f := fun j' ↦ centeredTruncPartialSum X_neg P b n j' ω) hj))

end Papers.arxiv_2208_00130
