module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.CylinderPremeasure
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PointwiseDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2210_12982.CantorScheme

/-!
# Local-to-Global Hausdorff Dimension on Cantor Schemes (Appendix C, Part II)

Formalization of the interval-to-ball pointwise dimension comparison, Baek's generalized Cantor
measures, the local-to-global Hausdorff dimension bound, the zero-dimensional corollary, the
Jürgensen–Staiger local dimension comparison, and the middle-thirds Cantor witness from Appendix
C of Markus Perling, *Unfocused notes on the Markoff equation and
T-Singularities* (`arXiv:2210.12982v1`), in `namespace Papers.arxiv_2210_12982` under standard
Lean axioms.

## Main declarations

- **Pointwise dimension comparison**: `intervalDimRatio`,
  `lowerPointwiseDim_le_liminf_interval`.
- **Baek measures & global Hausdorff dimension**: `BinaryCantorScheme.baekWeight`,
  `isCylinderPremeasure_baekWeight`, `BinaryCantorScheme.baekMeasure`,
  `baekMeasure_cantorSet_compl`, `baekMeasure_interval`, `lowerPointwiseDim_baekMeasure_le`,
  `dimH_subset_le_iSup_localHausdorffDim`, `dimH_cantorSet_le_iSup_localHausdorffDim`,
  `dimH_cantorSet_eq_zero_of_forall`.
- **Jürgensen–Staiger comparison & middle-thirds witness**: `jsLocalDimH`,
  `jsLocalDimH_le_localHausdorffDim`, `middleThirdScheme`, `middleThirdScheme_volume_eq_zero`,
  `middleThirdScheme_gap_sum`, `middleThirdScheme_localHausdorffDim`, `middleThirdScheme_dimH_le`.

## Source correspondence

- `markov_notes.tex` (`arXiv:2210.12982v1`), Appendix C
  (lines 2643–2698): Lemma C.1, Theorem C.2, Corollaries C.3–C.4, and Jürgensen–Staiger
  comparison (lines 2686–2697).
- Formalization note (Theorem C.2, line 2662): the denominator product for `W`
  of length `n` is written `k = 0..n` instead of `0..n-1` (cf. line 2668); `baekWeight` uses
  `Finset.range w.length` so cylinder finite additivity holds directly.
- Formalization note: the inclusion
  `I_{p|_n} ⊆ closedBall (S.point p) (S.len (p|_n))` gives the unconditional bound
  `lowerPointwiseDim_le_liminf_interval` without extra gap or subsequence hypotheses.
-/

public section

open Filter Function MeasureTheory Metric PiNat Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_12982

/-! ### 1. Interval-to-Ball Pointwise Dimension Comparison -/

section LocalDimLemma

/-- Guarded interval dimension ratio `log μ(I_{p|_n}) / log |I_{p|_n}| ∈ [0, ∞]`, guarded
identically to `MeasureTheory.pointwiseDimRatio`. -/
noncomputable def intervalDimRatio (μ : Measure ℝ) (S : BinaryCantorScheme) (p : ℕ → Bool)
    (n : ℕ) : ℝ≥0∞ :=
  if μ (S.interval (prefixWord p n)) = 0 then ⊤
  else if μ (S.interval (prefixWord p n)) = ⊤ then 0
  else ENNReal.ofReal
    (Real.log (μ.real (S.interval (prefixWord p n))) / Real.log (S.len (prefixWord p n)))

/-- Definitional formula for `intervalDimRatio`. -/
lemma intervalDimRatio_def (μ : Measure ℝ) (S : BinaryCantorScheme) (p : ℕ → Bool) (n : ℕ) :
    intervalDimRatio μ S p n =
      if μ (S.interval (prefixWord p n)) = 0 then ⊤
      else if μ (S.interval (prefixWord p n)) = ⊤ then 0
      else ENNReal.ofReal
        (Real.log (μ.real (S.interval (prefixWord p n))) / Real.log (S.len (prefixWord p n))) :=
  by rfl

/-- Evaluation of `intervalDimRatio` when `0 < μ (S.interval (prefixWord p n)) < ⊤`. -/
lemma intervalDimRatio_of_ne_zero_of_ne_top {μ : Measure ℝ} {S : BinaryCantorScheme}
    {p : ℕ → Bool} {n : ℕ} (h0 : μ (S.interval (prefixWord p n)) ≠ 0)
    (htop : μ (S.interval (prefixWord p n)) ≠ ⊤) :
    intervalDimRatio μ S p n = ENNReal.ofReal
      (Real.log (μ.real (S.interval (prefixWord p n))) / Real.log (S.len (prefixWord p n))) := by
  simp [intervalDimRatio_def, h0, htop]

private noncomputable def closedBallRatio (μ : Measure ℝ) (x r : ℝ) : ℝ≥0∞ :=
  if μ (Metric.closedBall x r) = 0 then ⊤
  else if μ (Metric.closedBall x r) = ⊤ then 0
  else ENNReal.ofReal (Real.log (μ.real (Metric.closedBall x r)) / Real.log r)

private lemma closedBallRatio_le_intervalDimRatio {μ : Measure ℝ} {S : BinaryCantorScheme}
    {p : ℕ → Bool} {n : ℕ} (hr1 : S.len (prefixWord p n) < 1) :
    closedBallRatio μ (S.point p) (S.len (prefixWord p n)) ≤ intervalDimRatio μ S p n := by
  have hsub : S.interval (prefixWord p n) ⊆
      Metric.closedBall (S.point p) (S.len (prefixWord p n)) := fun y hy ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hp := S.point_mem_interval p n
    rw [BinaryCantorScheme.interval_def] at hp hy; rw [BinaryCantorScheme.len_def]
    exact ⟨by linarith [hp.2, hy.1], by linarith [hp.1, hy.2]⟩
  have hm := measure_mono (μ := μ) hsub
  set m₁ := μ (S.interval (prefixWord p n))
  set m₂ := μ (Metric.closedBall (S.point p) (S.len (prefixWord p n)))
  by_cases h10 : m₁ = 0
  · simp [intervalDimRatio_def, show μ (S.interval (prefixWord p n)) = 0 from h10]
  by_cases h2top : m₂ = ⊤
  · simp [closedBallRatio,
      show μ (Metric.closedBall (S.point p) (S.len (prefixWord p n))) = ⊤ from h2top]
  have h20 : m₂ ≠ 0 := fun h ↦ h10 (le_antisymm (hm.trans_eq h) zero_le)
  have h1top : m₁ ≠ ⊤ := ne_top_of_le_ne_top h2top hm
  rw [closedBallRatio, ite_eq_right h20, ite_eq_right h2top,
    intervalDimRatio_of_ne_zero_of_ne_top h10 h1top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog_m : Real.log m₁.toReal ≤ Real.log m₂.toReal :=
    Real.log_le_log (ENNReal.toReal_pos h10 h1top) (ENNReal.toReal_mono h2top hm)
  have hlog_r : Real.log (S.len (prefixWord p n)) < 0 := Real.log_neg (S.len_pos _) hr1
  rw [Measure.real, Measure.real, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right hlog_m (inv_lt_zero.mpr hlog_r).le

/-- For any Borel measure `μ : Measure ℝ` and any infinite branch `p : ℕ → Bool`,
`lowerPointwiseDim μ (S.point p) ≤ liminf n, intervalDimRatio μ S p n`. -/
theorem lowerPointwiseDim_le_liminf_interval (μ : Measure ℝ) (S : BinaryCantorScheme)
    (p : ℕ → Bool) :
    lowerPointwiseDim μ (S.point p) ≤ Filter.liminf (fun n ↦ intervalDimRatio μ S p n) atTop := by
  have hr_zero : Tendsto (fun n ↦ S.len (prefixWord p n)) atTop (𝓝 0) := by
    simpa [BinaryCantorScheme.len_def] using S.diam_tendsto_zero p
  have hr_gt : Tendsto (fun n ↦ S.len (prefixWord p n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero
      (Eventually.of_forall fun n ↦ S.len_pos _)
  have h1 : lowerPointwiseDim μ (S.point p) ≤
      Filter.liminf (fun n ↦ closedBallRatio μ (S.point p) (S.len (prefixWord p n))) atTop := by
    rw [lowerPointwiseDim_eq_closedBall]
    exact hr_gt.liminf_le_liminf_comp (u := fun r ↦ closedBallRatio μ (S.point p) r)
  refine h1.trans (liminf_le_liminf ?_)
  filter_upwards [hr_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact closedBallRatio_le_intervalDimRatio hn

end LocalDimLemma

/-! ### 2. Baek Measure, Local-to-Global Theorem, and Jürgensen–Staiger Comparison -/

section BaekMeasureAndGlobalDim

/-- Baek's cylinder word weight `|I_w|^s / ∏_{k < |w|} (d_{w|_k L}^s + d_{w|_k R}^s)` in `ℝ≥0`. -/
noncomputable def BinaryCantorScheme.baekWeight (S : BinaryCantorScheme) (s : ℝ)
    (w : List Bool) : ℝ≥0 :=
  ⟨S.len w ^ s / ∏ k ∈ Finset.range w.length,
      (S.ratio (w.take k) false ^ s + S.ratio (w.take k) true ^ s),
    div_nonneg (Real.rpow_nonneg (S.len_pos w).le s)
      (Finset.prod_nonneg fun _ _ ↦
        add_nonneg (Real.rpow_nonneg (S.ratio_pos _ _).le s)
          (Real.rpow_nonneg (S.ratio_pos _ _).le s))⟩

/-- Real-valued coercion formula for `BinaryCantorScheme.baekWeight`. -/
lemma BinaryCantorScheme.baekWeight_def (S : BinaryCantorScheme) (s : ℝ) (w : List Bool) :
    (S.baekWeight s w : ℝ) = S.len w ^ s / ∏ k ∈ Finset.range w.length,
      (S.ratio (w.take k) false ^ s + S.ratio (w.take k) true ^ s) := by rfl

/-- `S.baekWeight s` is a finitely additive cylinder premeasure on `List Bool`. -/
theorem isCylinderPremeasure_baekWeight (S : BinaryCantorScheme) (s : ℝ) :
    IsCylinderPremeasure (S.baekWeight s) := by
  rw [isCylinderPremeasure_iff]; intro u; rw [Fintype.sum_bool, add_comm]
  apply NNReal.coe_injective; push_cast
  let P : ℝ := ∏ k ∈ Finset.range u.length,
    (S.ratio (u.take k) false ^ s + S.ratio (u.take k) true ^ s)
  let D : ℝ := S.ratio u false ^ s + S.ratio u true ^ s
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦
    add_pos (Real.rpow_pos_of_pos (S.ratio_pos _ _) s) (Real.rpow_pos_of_pos (S.ratio_pos _ _) s)
  have hD_pos : 0 < D :=
    add_pos (Real.rpow_pos_of_pos (S.ratio_pos _ _) s) (Real.rpow_pos_of_pos (S.ratio_pos _ _) s)
  have hdenom : ∀ b : Bool, (∏ k ∈ Finset.range (u ++ [b]).length,
      (S.ratio ((u ++ [b]).take k) false ^ s + S.ratio ((u ++ [b]).take k) true ^ s)) =
      P * D := fun b ↦ by
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ]; congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [List.take_append_of_le_length (Finset.mem_range.mp hk).le]
    · simp [D]
  have hnum : ∀ b : Bool, S.len (u ++ [b]) ^ s = S.ratio u b ^ s * S.len u ^ s := fun b ↦ by
    rw [← S.ratio_mul_len u b, Real.mul_rpow (S.ratio_pos u b).le (S.len_pos u).le]
  rw [BinaryCantorScheme.baekWeight_def, BinaryCantorScheme.baekWeight_def,
    BinaryCantorScheme.baekWeight_def, hdenom false, hdenom true, hnum false, hnum true]
  change S.len u ^ s / P =
    (S.ratio u false ^ s * S.len u ^ s) / (P * D) +
      (S.ratio u true ^ s * S.len u ^ s) / (P * D)
  field_simp [hP_pos.ne', hD_pos.ne']; rfl

/-- Baek's generalized Cantor Borel measure `μ_s` on `ℝ`, obtained by pushing forward the
Carathéodory–Kolmogorov cylinder extension of `S.baekWeight s` along `S.point`. -/
noncomputable def BinaryCantorScheme.baekMeasure (S : BinaryCantorScheme) (s : ℝ) : Measure ℝ :=
  (cylinderPremeasure (S.baekWeight s) (isCylinderPremeasure_baekWeight S s)).map S.point

/-- Definitional pushforward formula for `BinaryCantorScheme.baekMeasure`. -/
lemma BinaryCantorScheme.baekMeasure_def (S : BinaryCantorScheme) (s : ℝ) :
    S.baekMeasure s =
      (cylinderPremeasure (S.baekWeight s) (isCylinderPremeasure_baekWeight S s)).map
        S.point := by rfl

/-- Every Baek measure `S.baekMeasure s` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureBaekMeasure (S : BinaryCantorScheme) (s : ℝ) :
    IsFiniteMeasure (S.baekMeasure s) := Measure.isFiniteMeasure_map _ _

/-- Every Baek measure `S.baekMeasure s` is supported on `S.cantorSet`. -/
theorem baekMeasure_cantorSet_compl (S : BinaryCantorScheme) (s : ℝ) :
    S.baekMeasure s (S.cantorSet)ᶜ = 0 := by
  rw [BinaryCantorScheme.baekMeasure_def,
    Measure.map_apply S.continuous_point.measurable S.isClosed_cantorSet.measurableSet.compl]
  have hemp : S.point ⁻¹' (S.cantorSet)ᶜ = ∅ := by ext p; simp [S.point_mem_cantorSet p]
  simp [hemp]

/-- Value of `S.baekMeasure s` on the scheme interval `S.interval w` equals `S.baekWeight s w`. -/
@[simp] theorem baekMeasure_interval (S : BinaryCantorScheme) (s : ℝ) (w : List Bool) :
    S.baekMeasure s (S.interval w) = (S.baekWeight s w : ℝ≥0∞) := by
  have hm : MeasurableSet (S.interval w) := by
    rw [BinaryCantorScheme.interval_def]; exact measurableSet_Icc
  rw [BinaryCantorScheme.baekMeasure_def, Measure.map_apply S.continuous_point.measurable hm,
    S.preimage_point_interval w, cylinderPremeasure_wordCylinder]

/-- Finite real measure `(S.baekMeasure s).real (S.interval w)` equals `S.baekWeight s w`. -/
@[simp] lemma baekMeasure_real_interval (S : BinaryCantorScheme) (s : ℝ) (w : List Bool) :
    (S.baekMeasure s).real (S.interval w) = (S.baekWeight s w : ℝ) := by
  rw [Measure.real, baekMeasure_interval S, ENNReal.coe_toReal]

private lemma baekWeight_prefixWord_real (S : BinaryCantorScheme) (s : ℝ) (p : ℕ → Bool)
    (n : ℕ) : (S.baekWeight s (prefixWord p n) : ℝ) = S.len (prefixWord p n) ^ s /
      ∏ k ∈ Finset.range n,
        (S.ratio (prefixWord p k) false ^ s + S.ratio (prefixWord p k) true ^ s) := by
  rw [BinaryCantorScheme.baekWeight_def, prefixWord_length]; congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [prefixWord_take_of_le p (Finset.mem_range.mp hk).le]

/-- If `S.localHausdorffMeasure s p = 0`, then `lowerPointwiseDim (S.baekMeasure s) (S.point p) ≤
ENNReal.ofReal s`. -/
theorem lowerPointwiseDim_baekMeasure_le (S : BinaryCantorScheme) (s : ℝ) (p : ℕ → Bool)
    (hp : S.localHausdorffMeasure s p = 0) :
    lowerPointwiseDim (S.baekMeasure s) (S.point p) ≤ ENNReal.ofReal s := by
  refine (lowerPointwiseDim_le_liminf_interval (S.baekMeasure s) S p).trans
    (liminf_le_of_frequently_le ?_)
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n,
    (S.ratio (prefixWord p k) false ^ s + S.ratio (prefixWord p k) true ^ s)
  have hP_pos : ∀ n, 0 < P n := fun n ↦ Finset.prod_pos fun k _ ↦
    add_pos (Real.rpow_pos_of_pos (S.ratio_pos _ _) s) (Real.rpow_pos_of_pos (S.ratio_pos _ _) s)
  have hfreq_k : ∃ᶠ k in atTop, ENNReal.ofReal (P (k + 1)) < 1 := by
    apply frequently_lt_of_liminf_lt (by isBoundedDefault)
    simpa [BinaryCantorScheme.localHausdorffMeasure_def, P] using
      hp.trans_lt (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hr_zero : Tendsto (fun n ↦ S.len (prefixWord p n)) atTop (𝓝 0) := by
    simpa [BinaryCantorScheme.len_def] using S.diam_tendsto_zero p
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_zero.eventually (gt_mem_nhds zero_lt_one))
  rw [Filter.frequently_atTop] at hfreq_k ⊢
  intro M; obtain ⟨k, hk_ge, hk_lt⟩ := hfreq_k (max M N); refine ⟨k + 1, by omega, ?_⟩
  have hlen_lt : S.len (prefixWord p (k + 1)) < 1 := hN (k + 1) (by omega)
  have hP_lt : P (k + 1) < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hk_lt)
  have h0 : S.baekMeasure s (S.interval (prefixWord p (k + 1))) ≠ 0 := by
    rw [baekMeasure_interval, ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, baekWeight_prefixWord_real]
    exact (div_pos (Real.rpow_pos_of_pos (S.len_pos _) s) (hP_pos (k + 1))).ne'
  have htop : S.baekMeasure s (S.interval (prefixWord p (k + 1))) ≠ ⊤ := by
    rw [baekMeasure_interval]; exact ENNReal.coe_ne_top
  rw [intervalDimRatio_of_ne_zero_of_ne_top h0 htop, baekMeasure_real_interval,
    baekWeight_prefixWord_real]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog_len : Real.log (S.len (prefixWord p (k + 1))) < 0 := Real.log_neg (S.len_pos _) hlen_lt
  have hlog_P : Real.log (P (k + 1)) < 0 := Real.log_neg (hP_pos (k + 1)) hP_lt
  rw [Real.log_div (Real.rpow_pos_of_pos (S.len_pos _) s).ne' (hP_pos (k + 1)).ne',
    Real.log_rpow (S.len_pos _), sub_div, mul_div_cancel_right₀ _ hlog_len.ne]
  linarith [div_pos_of_neg_of_neg hlog_P hlog_len]

/-- Subset local-to-global Hausdorff dimension bound: for any `E ⊆ S.cantorSet`,
`dimH E ≤ ⨆ p ∈ S.point ⁻¹' E, S.localHausdorffDim p`. -/
theorem dimH_subset_le_iSup_localHausdorffDim (S : BinaryCantorScheme) {E : Set ℝ}
    (hE : E ⊆ S.cantorSet) : dimH E ≤ ⨆ p ∈ S.point ⁻¹' E, S.localHausdorffDim p := by
  by_contra! hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hall : ∀ x ∈ E, lowerPointwiseDim (S.baekMeasure t) x ≤ ENNReal.ofReal (t : ℝ) := by
    intro x hx; obtain ⟨p, rfl⟩ := S.range_point.symm.subset (hE hx)
    have hdim_lt : S.localHausdorffDim p < t :=
      (le_iSup₂ (f := fun q _ ↦ S.localHausdorffDim q) p hx).trans_lt ht_gt
    exact lowerPointwiseDim_baekMeasure_le S t p (S.localHausdorffMeasure_eq_zero_of_dim_lt hdim_lt)
  have hdim_le : dimH E ≤ (t : ℝ≥0∞) := by
    simpa using dimH_le_of_forall_lowerPointwiseDim_le t.coe_nonneg hall
  exact ht_lt.not_ge hdim_le

/-- Global-from-local Hausdorff dimension bound: the Hausdorff dimension of `S.cantorSet` is at
most the supremum of the local Hausdorff dimensions `S.localHausdorffDim p`. -/
theorem dimH_cantorSet_le_iSup_localHausdorffDim (S : BinaryCantorScheme) :
    dimH S.cantorSet ≤ ⨆ p, S.localHausdorffDim p :=
  (dimH_subset_le_iSup_localHausdorffDim S Subset.rfl).trans
    (iSup₂_le fun p _ ↦ le_iSup S.localHausdorffDim p)

/-- Zero-dimension criterion: if `S.localHausdorffDim p = 0` for every branch `p : ℕ → Bool`, then
`dimH S.cantorSet = 0`. -/
theorem dimH_cantorSet_eq_zero_of_forall (S : BinaryCantorScheme)
    (h : ∀ p, S.localHausdorffDim p = 0) : dimH S.cantorSet = 0 :=
  nonpos_iff_eq_zero.mp ((dimH_cantorSet_le_iSup_localHausdorffDim S).trans (by simp [h]))

/-- Jürgensen–Staiger local Hausdorff dimension `l^{\dim_H}_E(x) = inf_{ε > 0} dim_H(B(x, ε) ∩ E)`.
-/
noncomputable def jsLocalDimH (E : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), dimH (Metric.ball x ε ∩ E)

/-- Definitional `iInf` formula for `jsLocalDimH`. -/
lemma jsLocalDimH_def (E : Set ℝ) (x : ℝ) :
    jsLocalDimH E x = ⨅ (ε : ℝ) (_ : 0 < ε), dimH (Metric.ball x ε ∩ E) := by rfl

/-- Comparison between the Jürgensen–Staiger local Hausdorff dimension and `S.localHausdorffDim`:
if `S.localHausdorffDim p` equals `⨅ (ε > 0), ⨆ q ∈ {q | S.point q ∈ B(S.point p, ε)},
S.localHausdorffDim q`, then `jsLocalDimH S.cantorSet (S.point p) ≤ S.localHausdorffDim p`. -/
theorem jsLocalDimH_le_localHausdorffDim (S : BinaryCantorScheme) (p : ℕ → Bool)
    (h : (⨅ (ε : ℝ) (_ : 0 < ε),
        ⨆ q ∈ {q | S.point q ∈ Metric.ball (S.point p) ε}, S.localHausdorffDim q) =
      S.localHausdorffDim p) :
    jsLocalDimH S.cantorSet (S.point p) ≤ S.localHausdorffDim p := by
  rw [jsLocalDimH_def, ← h]; refine iInf₂_mono fun ε _ ↦ ?_
  refine (dimH_subset_le_iSup_localHausdorffDim S Set.inter_subset_right).trans ?_
  exact iSup₂_le fun q hq ↦ le_iSup₂ (f := fun r _ ↦ S.localHausdorffDim r) q hq.1

end BaekMeasureAndGlobalDim

/-! ### 3. Concrete Witness: Middle-Thirds Cantor Set -/

section MiddleThirdWitness

/-- Auxiliary interval endpoints `[l, r]` at word `w` for the middle-thirds Cantor set. -/
noncomputable def middleThirdBounds (w : List Bool) : ℝ × ℝ :=
  w.foldl (fun ab b ↦ if b then ((ab.1 + 2 * ab.2) / 3, ab.2) else (ab.1, (2 * ab.1 + ab.2) / 3))
    (0, 1)

/-- Length of `middleThirdBounds w` equals `(1 / 3) ^ w.length`. -/
lemma middleThirdBounds_diff (w : List Bool) :
    (middleThirdBounds w).2 - (middleThirdBounds w).1 = (1 / 3 : ℝ) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [middleThirdBounds]
  | append_singleton w b ih =>
    simp only [middleThirdBounds, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton, pow_succ] at ih ⊢
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Concrete intended-domain witness: the middle-thirds Cantor interval scheme on `[0, 1]`. -/
noncomputable def middleThirdScheme : BinaryCantorScheme where
  left w := (middleThirdBounds w).1
  right w := (middleThirdBounds w).2
  left_lt_right w := by rw [← sub_pos, middleThirdBounds_diff]; positivity
  left_false_eq w := by simp [middleThirdBounds, List.foldl_append]
  right_false_lt_left_true w := by
    have hlt : (middleThirdBounds w).1 < (middleThirdBounds w).2 := by
      rw [← sub_pos, middleThirdBounds_diff]; positivity
    dsimp only [middleThirdBounds] at hlt ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]
    linarith
  right_true_eq w := by simp [middleThirdBounds, List.foldl_append]
  diam_tendsto_zero p := by
    rw [show (fun n ↦ (middleThirdBounds (prefixWord p n)).2 -
        (middleThirdBounds (prefixWord p n)).1) = fun n ↦ (1 / 3 : ℝ) ^ n from
      funext fun n ↦ by rw [middleThirdBounds_diff, prefixWord_length]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Length of `middleThirdScheme` at word `w` equals `(1 / 3) ^ w.length`. -/
@[simp] lemma middleThirdScheme_len (w : List Bool) :
    middleThirdScheme.len w = (1 / 3 : ℝ) ^ w.length := by
  rw [BinaryCantorScheme.len_def]; exact middleThirdBounds_diff w

/-- Step length ratio of `middleThirdScheme` equals `1 / 3`. -/
@[simp] lemma middleThirdScheme_ratio (w : List Bool) (b : Bool) :
    middleThirdScheme.ratio w b = 1 / 3 := by
  rw [BinaryCantorScheme.ratio_def, middleThirdScheme_len, middleThirdScheme_len,
    List.length_append, List.length_singleton, pow_succ]
  have hpos : (1 / 3 : ℝ) ^ w.length ≠ 0 := by positivity
  field_simp [hpos]

/-- `middleThirdScheme.cantorSet` has Lebesgue measure `0`. -/
theorem middleThirdScheme_volume_eq_zero : volume middleThirdScheme.cantorSet = 0 :=
  middleThirdScheme.volume_cantorSet_eq_zero_of_ratio_sum_le (c := 2 / 3) (by norm_num) fun w ↦ by
    simp [pow_succ]; linarith [show (0 : ℝ) < (1 / 3 : ℝ) ^ w.length by positivity]

/-- The middle-thirds removed gap lengths sum to `1`. -/
theorem middleThirdScheme_gap_sum :
    ∑' w : List Bool, (middleThirdScheme.left (w ++ [true]) -
      middleThirdScheme.right (w ++ [false])) = 1 := by
  simpa using middleThirdScheme.tsum_gapLen_eq_len_nil_of_volume_eq_zero
    middleThirdScheme_volume_eq_zero

/-- At every path `p`, the local Hausdorff dimension of `middleThirdScheme` is `log 2 / log 3`. -/
theorem middleThirdScheme_localHausdorffDim (p : ℕ → Bool) :
    middleThirdScheme.localHausdorffDim p = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let d : ℝ≥0 := ⟨Real.log 2 / Real.log 3, (div_pos hlog2 hlog3).le⟩
  have hd_coe : (d : ℝ) = Real.log 2 / Real.log 3 := rfl
  have h3d : (1 / 3 : ℝ) ^ (d : ℝ) = 1 / 2 := by
    rw [one_div, Real.inv_rpow (by norm_num)]
    have hpow3 : (3 : ℝ) ^ (d : ℝ) = 2 := by
      rw [hd_coe, Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog3.ne',
        Real.exp_log two_pos]
    rw [hpow3, one_div]
  have hstep : ∀ s : ℝ, 2 * (1 / 3 : ℝ) ^ s < 1 ↔ (d : ℝ) < s := fun s ↦ by
    have hiff : 2 * (1 / 3 : ℝ) ^ s < 1 ↔ (1 / 3 : ℝ) ^ s < (1 / 3 : ℝ) ^ (d : ℝ) := by
      rw [h3d]; constructor <;> intro h <;> linarith
    exact hiff.trans (Real.rpow_lt_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num))
  have hle : middleThirdScheme.localHausdorffDim p ≤ (d : ℝ≥0∞) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hm0 : middleThirdScheme.localHausdorffMeasure (d + ε : ℝ≥0) p = 0 :=
      middleThirdScheme.localHausdorffMeasure_eq_zero_of_eventually_le (N := 0)
        ((hstep _).mpr (by exact_mod_cast lt_add_of_pos_right d hε)) fun i _ ↦ by simp [two_mul]
    rw [BinaryCantorScheme.localHausdorffDim_def]
    exact (iInf₂_le (d + ε) hm0).trans (by simp [ENNReal.coe_add])
  have hge : (d : ℝ≥0∞) ≤ middleThirdScheme.localHausdorffDim p := by
    rw [BinaryCantorScheme.localHausdorffDim_def]
    refine le_iInf₂ fun s hs ↦ ?_; by_contra! hsd
    have hge1 : 1 ≤ 2 * (1 / 3 : ℝ) ^ (s : ℝ) :=
      not_lt.mp ((hstep s).not.mpr (not_lt_of_ge (ENNReal.coe_lt_coe.mp hsd).le))
    have hprod_ge : ∀ k : ℕ, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∏ i ∈ Finset.range (k + 1),
        (middleThirdScheme.ratio (prefixWord p i) false ^ (s : ℝ) +
          middleThirdScheme.ratio (prefixWord p i) true ^ (s : ℝ))) := fun k ↦ by
      refine (ENNReal.ofReal_one.symm.le).trans (ENNReal.ofReal_le_ofReal ?_)
      calc (1 : ℝ) = ∏ _ ∈ Finset.range (k + 1), 1 := by simp
        _ ≤ ∏ i ∈ Finset.range (k + 1), _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
            fun i _ ↦ by simpa [two_mul] using hge1
    have hmeas_ge : 1 ≤ middleThirdScheme.localHausdorffMeasure s p := by
      rw [BinaryCantorScheme.localHausdorffMeasure_def]
      exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hprod_ge)
    rw [hs] at hmeas_ge; exact one_ne_zero (nonpos_iff_eq_zero.mp hmeas_ge)
  rw [← hd_coe, ENNReal.ofReal_coe_nnreal]; exact le_antisymm hle hge

/-- Upper bound `dimH middleThirdScheme.cantorSet ≤ log 2 / log 3` from the local-to-global
dimension theorem. -/
theorem middleThirdScheme_dimH_le :
    dimH middleThirdScheme.cantorSet ≤ ENNReal.ofReal (Real.log 2 / Real.log 3) :=
  (dimH_cantorSet_le_iSup_localHausdorffDim middleThirdScheme).trans
    (iSup_le fun p ↦ (middleThirdScheme_localHausdorffDim p).le)

end MiddleThirdWitness

end Papers.arxiv_2210_12982
