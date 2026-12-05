module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution
public import Papers.arxiv_2205_15365.IndepNaturalMetric
public import Papers.arxiv_2205_15365.MeasureDensity
public import Papers.arxiv_2205_15365.MetricConstructions
public import Papers.arxiv_2205_15365.NaturalMetric

import PaperLib.NumberTheory.Equidistribution.Basic
import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Laws of Large Numbers and Almost Sure Uniform Distribution Modulo 1

Formalization of the second half of Section 7 (lines 997–1055) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations and source correspondence

All items correspond to `main.tex` (Section 7, lines 997–1055):
- Weak Law of Large Numbers density lower bound for continuous `f` on `[a, b]`
  (Theorem, lines 997–1013): `wllnGoodSet`, `wllnGoodSet_def`, `wllnGoodSet_mem_and_density_ge`,
  and `wllnGoodSet_indepSeqMetric_mem_and_density_ge`.
- Strong Law of Large Numbers for continuous functions of `seqExt` (Point `\ref{slbn}`,
  lines 1016–1022): `ae_tendsto_sum_comp_seqExt_sub_integral`,
  `ae_tendsto_sum_comp_seqExt_indepSeqMetric_sub_integral`.
- Decreasing-radius neighborhood version for continuous monotone `f` (Point, lines 1024–1030):
  `ae_exists_antitone_pos_tendsto_sum_comp_sub_integral`,
  `ae_exists_antitone_pos_tendsto_sum_comp_indepSeqMetric_sub_integral` (proved more generally
  for any continuous `f` on `[a, b]`).
- Almost sure uniform distribution modulo `1` of `n ↦ seqExt X (v n) α` (Theorem, lines 1032–1044):
  `ae_isUniformlyDistributedModOne_seqExt`,
  `ae_isUniformlyDistributedModOne_seqExt_indepSeqMetric`.
- Decreasing-radius neighborhood version for uniform distribution modulo `1` (Point,
  lines 1046–1055): `ae_exists_strictAnti_pos_isUniformlyDistributedModOne`,
  `ae_exists_strictAnti_pos_isUniformlyDistributedModOne_indepSeqMetric`.

## Generalizations and formalization notes

- `wllnGoodSet_mem_and_density_ge` includes `0 < N` corresponding to the positive range
  `j = 1, ..., N` in `main.tex` line 1000.
- Line 1012 of `main.tex` prints `D^2(\tilde{v}_j) ≤ C^2` as a typographical slip for
  `D^2(f(\tilde{v}_j)) ≤ C^2`; our proof bounds `Var[f ∘ seqExt X (v j); P] ≤ C ^ 2`.
- `ae_tendsto_sum_comp_seqExt_sub_integral` and
  `ae_exists_antitone_pos_tendsto_sum_comp_sub_integral` require only continuity of `f` on
  `[a, b]`, generalizing lines 1016–1030 by omitting the superfluous monotonicity hypothesis on `f`
  and continuous asymptotic distribution hypothesis on `f(v_j)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2205_15365

/-! ### Helper Lemmas on Statistical Independence, Extensions, and Integrals -/

private lemma memLp_two_of_continuous_compact {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {g : M → ℝ} (hg : Continuous g) : MemLp g 2 P := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hg.norm.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun α ↦ hC ⟨α, Set.mem_univ α, rfl⟩)

private lemma areStatisticallyIndependent_comp_of_continuousOn {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    {v : Fin k → ℕ+ → ℝ} (hv : ∀ j n, v j n ∈ Set.Icc a b)
    (hind : AreStatisticallyIndependent v) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    AreStatisticallyIndependent (fun j n ↦ f (v j n)) := by
  intro g
  let g_ext : Fin k → C(ℝ, ℝ) := fun j ↦
    (g j).comp ⟨Set.IccExtend hab (fun x : Set.Icc a b ↦ f x.1),
      (hf.comp_continuous continuous_subtype_val fun x ↦ x.2).Icc_extend'⟩
  have hterm : ∀ j n, g_ext j (v j n) = g j (f (v j n)) := fun j n ↦ by
    change g j (Set.IccExtend hab (fun x : Set.Icc a b ↦ f x.1) (v j n)) = g j (f (v j n))
    rw [Set.IccExtend_of_mem hab _ (hv j n)]
  have hcong : ∀ N : ℕ,
      cesaroAvg (fun n ↦ ∏ j, g j (f (v j n))) N - ∏ j, cesaroAvg (fun n ↦ g j (f (v j n))) N =
        cesaroAvg (fun n ↦ ∏ j, g_ext j (v j n)) N - ∏ j, cesaroAvg (fun n ↦ g_ext j (v j n)) N :=
    fun N ↦ by
      congr 1
      · congr 1; funext n; refine Finset.prod_congr rfl fun j _ ↦ (hterm j n).symm
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; funext n; exact (hterm j n).symm
  simp_rw [hcong]
  exact hind g_ext

private lemma meanVal_comp_eq_integral_stieltjes {a b : ℝ} (hab : a < b)
    {v : ℕ+ → ℝ} (hv : ∀ n, v n ∈ Set.Icc a b)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF : HasAsymptoticDistFun v F)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun N ↦ cesaroAvg (fun n ↦ f (v n)) N) atTop
      (𝓝 (∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
        ∂(toStieltjesFun F hF.hasWeakAsymptoticDistFun.2.2.1 hF_cont).measure)) := by
  have hmono : Monotone F := hF.hasWeakAsymptoticDistFun.2.2.1
  have hle : ∀ x ≤ a, F x = 0 := fun x hx ↦ by
    have hemp : v ⁻¹' Set.Iio x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦
      (hx.trans (hv n).1).not_gt hn
    rw [← (hF.2.2 x).2, hemp, asymptoticDensity_def, upperAsymptoticDensity_empty]
  have hge : ∀ x ≥ b, F x = 1 := fun x hx ↦ by
    rcases lt_or_eq_of_le hx with hbx | rfl
    · have huniv : v ⁻¹' Set.Iio x = Set.univ := Set.eq_univ_iff_forall.mpr fun n ↦
        (hv n).2.trans_lt hbx
      rw [← (hF.2.2 x).2, huniv, asymptoticDensity_def, upperAsymptoticDensity_univ]
    · have ht : Tendsto F (𝓝[>] b) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have huniv : v ⁻¹' Set.Iio t = Set.univ := Set.eq_univ_iff_forall.mpr fun n ↦
          (hv n).2.trans_lt ht
        rw [← (hF.2.2 t).2, huniv, asymptoticDensity_def, upperAsymptoticDensity_univ]
      exact tendsto_nhds_unique (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  let f_ext : C(ℝ, ℝ) :=
    ⟨Set.IccExtend hab.le (fun x : Set.Icc a b ↦ f x.1),
      (hf.comp_continuous continuous_subtype_val fun x ↦ x.2).Icc_extend'⟩
  have hwk := (hasAsymptoticDistFun_iff_tendsto_cesaroAvg_integral hab hv hF_cont hmono hle hge).mp
    hF f_ext
  have hces_eq : ∀ N, cesaroAvg (fun n ↦ f_ext (v n)) N = cesaroAvg (fun n ↦ f (v n)) N :=
    fun N ↦ by
      congr 1; funext n
      exact Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1) (hv n)
  change Tendsto (fun N ↦ cesaroAvg (fun n ↦ f_ext (v n)) N) atTop
    (𝓝 (∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
      ∂(toStieltjesFun F hmono hF_cont).measure)) at hwk
  simpa only [hces_eq] using hwk

private lemma integral_comp_seqExt_eq_integral_stieltjes
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {a b : ℝ} (hab : a < b)
    {v : ℕ+ → ℝ} (hv : ∀ n, v n ∈ Set.Icc a b)
    (hv_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ v)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF : HasAsymptoticDistFun v F)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    ∫ α, f (seqExt X v α) ∂P =
      ∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
        ∂(toStieltjesFun F hF.hasWeakAsymptoticDistFun.2.2.1 hF_cont).measure := by
  intro _ _ _ _ X
  have _ : IsProbabilityMeasure P := hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc
  let f_ext : ℝ → ℝ := Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1)
  have hf_ext_cont : Continuous f_ext :=
    (hf.comp_continuous continuous_subtype_val fun y ↦ y.2).Icc_extend'
  have hcomp_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ f (v n)) := by
    have hseq : IsSeqUniformlyContinuous X.emb (fun n ↦ f_ext (v n)) :=
      isSeqUniformlyContinuous_comp X hv_seq hf_ext_cont
    have heq : (fun n ↦ f_ext (v n)) = fun n ↦ f (v n) := funext fun n ↦
      Set.IccExtend_of_mem hab.le _ (hv n)
    rw [heq] at hseq
    exact (isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mp hseq
  have hm : hasMeanVal (fun n ↦ f (v n)) (∫ α, seqExt X (fun n ↦ f (v n)) α ∂P) :=
    hasMeanVal_eq_integral_seqExt d hd P hP hcomp_uc
  have hs := meanVal_comp_eq_integral_stieltjes hab hv hF_cont hF hf
  have hseqExt_eq : seqExt X (fun n ↦ f (v n)) = fun α ↦ f (seqExt X v α) := by
    have h1 := seqExt_comp X hv_seq hf_ext_cont
    have h2 : (fun n ↦ f_ext (v n)) = fun n ↦ f (v n) := funext fun n ↦
      Set.IccExtend_of_mem hab.le _ (hv n)
    have h3 : (fun α ↦ f_ext (seqExt X v α)) = fun α ↦ f (seqExt X v α) := funext fun α ↦
      Set.IccExtend_of_mem hab.le _ (seqExt_mem_Icc X hv_seq hv α)
    rwa [h2, h3] at h1
  rw [hseqExt_eq] at hm
  exact tendsto_nhds_unique hm hs

private lemma iIndepFun_comp {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hind : iIndepFun Y P)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, Measurable (φ i)) :
    iIndepFun (fun i ω ↦ φ i (Y i ω)) P := by
  rw [iIndepFun_iff_iIndep] at hind ⊢
  exact iIndep_of_iIndep_of_le hind fun i ↦ by
    have hle :
        MeasurableSpace.comap (φ i) inferInstance ≤ (inferInstance : MeasurableSpace ℝ) :=
      (hφ i).comap_le
    change MeasurableSpace.comap (φ i ∘ Y i) inferInstance ≤
      MeasurableSpace.comap (Y i) inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (g := Y i) hle

private lemma abs_le_sSup_abs_image {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x| ≤ sSup ((fun y ↦ |f y|) '' Set.Icc a b) := by
  have hbdd : BddAbove ((fun y ↦ |f y|) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

private lemma uc_finset_sum {k : ℕ} (d : MetricSpace ℕ+) (u : ℕ → ℕ+ → ℝ)
    (hu : ∀ j, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (u j)) :
    @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ ∑ j ∈ Finset.range k, u j n) := by
  let _ := d
  induction k with
  | zero => simpa using uniformContinuous_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact uniformContinuous_add.comp (ih.prodMk (hu k))

private lemma seqExt_finset_sum {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (X : MeasureDensitySpace M) (k : ℕ)
    (u : ℕ → ℕ+ → ℝ) (hu : ∀ j, IsSeqUniformlyContinuous X.emb (u j)) :
    seqExt X (fun n ↦ ∑ j ∈ Finset.range k, u j n) =
      fun α ↦ ∑ j ∈ Finset.range k, seqExt X (u j) α := by
  refine seqExt_eq_of_continuous X (continuous_finsetSum _ fun j _ ↦ continuous_seqExt X (hu j))
    fun n ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ seqExt_apply_emb X (hu j) n

/-! ### Weak Law of Large Numbers Density Bound (Section 7 Theorem, Lines 997–1013) -/

/-- The set $V(N, \varepsilon)$ of indices $n \in \mathbb{N}^+$ where the empirical mean
$\frac{1}{N} \sum_{j=0}^{N-1} f(v_j(n))$ lies within $\varepsilon$ of
$\frac{1}{N} \sum_{j=0}^{N-1} \int_a^b f(x)\,dF_j(x)$. -/
def wllnGoodSet (a b : ℝ) (hab : a ≤ b) (v : ℕ → ℕ+ → ℝ) (F : ℕ → ℝ → ℝ)
    (hF_mono : ∀ k, Monotone (F k)) (hF_cont : ∀ k, Continuous (F k))
    (f : ℝ → ℝ) (N : ℕ) (ε : ℝ) : Set ℕ+ :=
  {n : ℕ+ | |(∑ j ∈ Finset.range N, f (v j n)) / (N : ℝ) -
    (∑ j ∈ Finset.range N, ∫ x, Set.IccExtend hab (fun y : Set.Icc a b ↦ f y.1) x
      ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ)| ≤ ε}

/-- Definitional unfolding of `wllnGoodSet`. -/
lemma wllnGoodSet_def (a b : ℝ) (hab : a ≤ b) (v : ℕ → ℕ+ → ℝ) (F : ℕ → ℝ → ℝ)
    (hF_mono : ∀ k, Monotone (F k)) (hF_cont : ∀ k, Continuous (F k))
    (f : ℝ → ℝ) (N : ℕ) (ε : ℝ) :
    wllnGoodSet a b hab v F hF_mono hF_cont f N ε =
      {n : ℕ+ | |(∑ j ∈ Finset.range N, f (v j n)) / (N : ℝ) -
        (∑ j ∈ Finset.range N, ∫ x, Set.IccExtend hab (fun y : Set.Icc a b ↦ f y.1) x
          ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ)| ≤ ε} := by
  rfl

/-- Under a totally bounded metric `d` with natural measure `P`, let `v k` in `[a, b]` (`a < b`)
be `d`-uniformly continuous, statistically independent, with continuous asymptotic distribution
functions `F k`. If `f` is continuous on `[a, b]` and each `f(v j)` (`j < N`) has a continuous
asymptotic distribution function, then for `0 < N` and `0 < ε`, `wllnGoodSet` belongs to
`measureDensityMeasurable` and `asymptoticDensitySystem`, and its density is at least
`1 - C ^ 2 / (N * ε ^ 2)` where `C = sSup (|f| '' [a, b])`. -/
theorem wllnGoodSet_mem_and_density_ge
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    (hv_uc : ∀ k, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v k))
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (N : ℕ) (hN : 0 < N)
    (hfv_cont : ∀ j < N, ∃ G : ℝ → ℝ, Continuous G ∧ HasAsymptoticDistFun (fun n ↦ f (v j n)) G)
    {ε : ℝ} (hε : 0 < ε) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    let hF_mono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
    let V := wllnGoodSet a b hab.le v F hF_mono hF_cont f N ε
    let C := sSup ((fun x ↦ |f x|) '' Set.Icc a b)
    V ∈ measureDensityMeasurable X ∧
      V ∈ asymptoticDensitySystem ∧
      asymptoticDensity V = measureDensity X V ∧
      1 - C ^ 2 / ((N : ℝ) * ε ^ 2) ≤ measureDensity X V := by
  intro _ _ _ _ X hF_mono V C
  have _ : IsProbabilityMeasure P := hP.1
  let f_ext : ℝ → ℝ := Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1)
  have hf_ext_cont : Continuous f_ext :=
    (hf_cont.comp_continuous continuous_subtype_val fun y ↦ y.2).Icc_extend'
  have hfv_eq : ∀ j n, f_ext (v j n) = f (v j n) := fun j n ↦
    Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1) (hv j n)
  have hfv_uc : ∀ j, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ f (v j n)) := fun j ↦ by
    have hv_seq := (isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)
    have hseq := isSeqUniformlyContinuous_comp X hv_seq hf_ext_cont
    rw [show (fun n ↦ f_ext (v j n)) = fun n ↦ f (v j n) from funext (hfv_eq j)] at hseq
    exact (isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mp hseq
  have hseqExt_fv : ∀ j α, seqExt X (fun n ↦ f (v j n)) α = f (seqExt X (v j) α) := fun j α ↦ by
    have hv_seq := (isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)
    have h1 := seqExt_comp X hv_seq hf_ext_cont
    rw [show (fun n ↦ f_ext (v j n)) = fun n ↦ f (v j n) from funext (hfv_eq j)] at h1
    have h2 : f_ext (seqExt X (v j) α) = f (seqExt X (v j) α) :=
      Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1)
        (seqExt_mem_Icc X hv_seq (hv j) α)
    exact (congrFun h1 α).trans h2
  choose G hG_cont hG_adf using fun j : Fin N ↦ hfv_cont j.1 j.2
  have himg_compact : IsCompact (f '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hf_cont
  have hf_bdd_lo : ∃ c₁ : ℝ, ∀ x ∈ Set.Icc a b, c₁ ≤ f x := by
    obtain ⟨c₁, hc₁⟩ := himg_compact.bddBelow
    exact ⟨c₁, fun x hx ↦ hc₁ ⟨x, hx, rfl⟩⟩
  have hf_bdd_hi : ∃ c₂ : ℝ, ∀ x ∈ Set.Icc a b, f x ≤ c₂ := by
    obtain ⟨c₂, hc₂⟩ := himg_compact.bddAbove
    exact ⟨c₂, fun x hx ↦ hc₂ ⟨x, hx, rfl⟩⟩
  obtain ⟨c₁, hc₁⟩ := hf_bdd_lo; obtain ⟨c₂, hc₂⟩ := hf_bdd_hi
  have hc₁₂ : c₁ - 1 < c₂ + 1 := by
    have hlt := (hc₁ a ⟨le_rfl, hab.le⟩).trans (hc₂ a ⟨le_rfl, hab.le⟩); linarith
  have hind_fv : AreStatisticallyIndependent (fun j : Fin N ↦ fun n ↦ f (v j.1 n)) := by
    have hindN : AreStatisticallyIndependent (fun j : Fin N ↦ v j.1) := hind N
    exact areStatisticallyIndependent_comp_of_continuousOn hab.le (fun j n ↦ hv j.1 n)
      hindN hf_cont
  obtain ⟨F_sum, hF_sum_cont, hF_sum_adf⟩ :=
    hasAsymptoticDistFun_sum_of_areStatisticallyIndependent hN hc₁₂
      (fun j n ↦ ⟨by linarith [hc₁ (v j.1 n) (hv j.1 n)],
        by linarith [hc₂ (v j.1 n) (hv j.1 n)]⟩)
      hG_adf hG_cont hind_fv
  let w : ℕ+ → ℝ := fun n ↦ (∑ j ∈ Finset.range N, f (v j n)) / (N : ℝ)
  have hsum_fin : ∀ n : ℕ+,
      (∑ j : Fin N, f (v j.1 n)) = ∑ j ∈ Finset.range N, f (v j n) := fun n ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ f (v j n)) N
  have hw_fun : w = fun n ↦ (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, f (v j n) := by
    ext n; simp only [w]; ring
  have hw_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ w := by
    let _ := d
    have hsum_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _
        (fun n ↦ ∑ j ∈ Finset.range N, f (v j n)) := uc_finset_sum d _ hfv_uc
    rw [hw_fun]
    exact Real.uniformContinuous_const_mul.comp hsum_uc
  let μ_sum := (∑ j ∈ Finset.range N, ∫ x, f_ext x
    ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ)
  have hw_adf : ∃ F_w : ℝ → ℝ, Continuous F_w ∧ HasAsymptoticDistFun w F_w := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let F_w : ℝ → ℝ := fun x ↦ F_sum ((N : ℝ) * x)
    refine ⟨F_w, hF_sum_cont.comp (continuous_const.mul continuous_id), ?_, ?_, fun x ↦ ?_⟩
    · obtain ⟨L, hL⟩ := hF_sum_adf.1
      refine ⟨L / (N : ℝ), ?_⟩
      rintro _ ⟨n, rfl⟩
      change L / (N : ℝ) ≤ (∑ j ∈ Finset.range N, f (v j n)) / (N : ℝ)
      rw [← hsum_fin n]
      exact div_le_div_of_nonneg_right (hL ⟨n, rfl⟩) hN_pos.le
    · obtain ⟨U, hU⟩ := hF_sum_adf.2.1
      refine ⟨U / (N : ℝ), ?_⟩
      rintro _ ⟨n, rfl⟩
      change (∑ j ∈ Finset.range N, f (v j n)) / (N : ℝ) ≤ U / (N : ℝ)
      rw [← hsum_fin n]
      exact div_le_div_of_nonneg_right (hU ⟨n, rfl⟩) hN_pos.le
    · have hpre :
          w ⁻¹' Set.Iio x = (fun n ↦ ∑ j : Fin N, f (v j.1 n)) ⁻¹' Set.Iio ((N : ℝ) * x) := by
        ext n; simp only [Set.mem_preimage, Set.mem_Iio, w, hsum_fin n,
          div_lt_iff₀ hN_pos, mul_comm]
      rw [hpre]; exact hF_sum_adf.2.2 ((N : ℝ) * x)
  obtain ⟨F_w, hF_w_cont, hF_w_adf⟩ := hw_adf
  have hV_eq : V = w ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε) := by
    ext n; simp only [V, wllnGoodSet, w, μ_sum, f_ext, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Icc, abs_sub_le_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hIcc_info := mem_measureDensityMeasurable_preimage_Icc_of_isNaturallyContinuous d hd P hP
    hw_uc hF_w_cont hF_w_adf (c := μ_sum - ε) (d₀ := μ_sum + ε) (by linarith)
  rw [← hV_eq] at hIcc_info
  refine ⟨hIcc_info.1, hIcc_info.2.1, hIcc_info.2.2.1, ?_⟩
  rw [hIcc_info.2.2.2]
  have hindep_v : iIndepFun (fun k : ℕ ↦ seqExt X (v k)) P :=
    iIndepFun_seqExt_of_statisticallyIndependent d hd P hP hab hv hv_uc hF_cont hF hind
  let Y : ℕ → UniformSpace.Completion ℕ+ → ℝ := fun j α ↦ f (seqExt X (v j) α)
  have hY_eq : ∀ j α, Y j α = f_ext (seqExt X (v j) α) := fun j α ↦
    (Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1)
      (seqExt_mem_Icc X ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr
        (hv_uc j)) (hv j) α)).symm
  have hY_cont : ∀ j, Continuous (Y j) := fun j ↦ by
    have heq : Y j = fun α ↦ f_ext (seqExt X (v j) α) := funext (hY_eq j)
    rw [heq]
    exact hf_ext_cont.comp (continuous_seqExt X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)))
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hY_cont j).measurable
  have hY_memLp : ∀ j, MemLp (Y j) 2 P := fun j ↦ memLp_two_of_continuous_compact (hY_cont j)
  have hindep_Y : iIndepFun Y P := by
    have heq : Y = fun j α ↦ f_ext (seqExt X (v j) α) := funext fun j ↦ funext (hY_eq j)
    rw [heq]
    exact iIndepFun_comp hindep_v (fun _ ↦ hf_ext_cont.measurable)
  have hY_mean : ∀ j, ∫ α, Y j α ∂P =
      ∫ x, f_ext x ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure := fun j ↦
    integral_comp_seqExt_eq_integral_stieltjes d hd P hP hab (hv j) (hv_uc j)
      (hF_cont j) (hF j) hf_cont
  let W : UniformSpace.Completion ℕ+ → ℝ := seqExt X w
  have hW_eq : W = fun α ↦ (∑ j ∈ Finset.range N, Y j α) / (N : ℝ) := by
    ext α
    have h1 : seqExt X w α =
        (1 / (N : ℝ)) * seqExt X (fun n ↦ ∑ j ∈ Finset.range N, f (v j n)) α := by
      have hsum_seq := isSeqUniformlyContinuous_of_continuous X
        (v := fun n ↦ ∑ j ∈ Finset.range N, f (v j n))
        (g := fun α ↦ ∑ j ∈ Finset.range N, Y j α) (continuous_finsetSum _ fun j _ ↦ hY_cont j)
        fun n ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [Y]; rw [seqExt_apply_emb X
            ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)) n]
      have hw_cm := seqExt_const_mul X (1 / (N : ℝ)) hsum_seq
      have heq_w : (fun n ↦ (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, f (v j n)) = w := by
        ext n; simp only [w]; ring
      rw [heq_w] at hw_cm; exact congrFun hw_cm α
    have hsum_seq : seqExt X (fun n ↦ ∑ j ∈ Finset.range N, f (v j n)) α =
        ∑ j ∈ Finset.range N, Y j α := by
      have h1' := seqExt_finset_sum X N (fun j n ↦ f (v j n)) fun j ↦
        (isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mpr (hfv_uc j)
      rw [congrFun h1' α]
      exact Finset.sum_congr rfl fun j _ ↦ hseqExt_fv j α
    dsimp only [W]
    rw [h1, hsum_seq, one_div, inv_mul_eq_div]
  have hW_cont : Continuous W :=
    continuous_seqExt X ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d w).mpr hw_uc)
  have hW_memLp : MemLp W 2 P := memLp_two_of_continuous_compact hW_cont
  have hW_mean : P[W] = μ_sum := by
    rw [hW_eq]
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul]
    rw [integral_finsetSum (Finset.range N) fun j _ ↦ (hY_memLp j).integrable one_le_two]
    simp_rw [hY_mean, μ_sum, div_eq_inv_mul]
  have hW_var : variance W P ≤ C ^ 2 / (N : ℝ) := by
    rw [hW_eq]
    have hW_fun : (fun α ↦ (∑ j ∈ Finset.range N, Y j α) / (N : ℝ)) =
        (N : ℝ)⁻¹ • fun α ↦ ∑ j ∈ Finset.range N, Y j α := by
      ext α; simp [div_eq_inv_mul]
    rw [hW_fun, variance_smul, variance_fun_sum' fun j _ ↦ hY_memLp j]
    have hcov_diag : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cov[Y i, Y j; P] =
        ∑ i ∈ Finset.range N, variance (Y i) P := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i]
      · exact covariance_self (hY_meas i).aemeasurable
      · intro j hj hji
        exact (hindep_Y.indepFun hji.symm).covariance_eq_zero (hY_memLp i) (hY_memLp j)
      · intro hi'; exact absurd hi hi'
    rw [hcov_diag]
    have hvar_le : ∀ j, variance (Y j) P ≤ C ^ 2 := fun j ↦ by
      calc variance (Y j) P ≤ P[Y j ^ 2] :=
            variance_le_expectation_sq (hY_cont j).aestronglyMeasurable
        _ ≤ ∫ _α, C ^ 2 ∂P := by
            refine integral_mono ((hY_memLp j).integrable_sq) (integrable_const _) fun α ↦ ?_
            have hmem := seqExt_mem_Icc X
              ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j))
              (hv j) α
            have habs := abs_le_sSup_abs_image hf_cont hmem
            change Y j α ^ 2 ≤ C ^ 2
            rw [← sq_abs (Y j α)]
            exact sq_le_sq' (by linarith [abs_nonneg (Y j α)]) habs
        _ = C ^ 2 := by simp
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc ((N : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range N, variance (Y i) P
        ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ _i ∈ Finset.range N, C ^ 2 := by
          gcongr with i _; exact hvar_le i
      _ = C ^ 2 / (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hW_memLp hε
  rw [hW_mean] at hcheb
  have hcompl_sub : (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))ᶜ ⊆ {α | ε ≤ |W α - μ_sum|} := by
    intro α hα
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc, not_and_or, not_le] at hα
    simp only [Set.mem_ofPred_eq]
    rcases hα with h | h <;> rw [abs_sub_comm] <;> [exact (le_abs_self _).trans' (by linarith);
      exact (neg_le_abs _).trans' (by linarith)]
  have hcompl_le : P.real (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))ᶜ ≤
      C ^ 2 / ((N : ℝ) * ε ^ 2) := by
    have h1 : P (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))ᶜ ≤
        ENNReal.ofReal (variance W P / ε ^ 2) := (measure_mono hcompl_sub).trans hcheb
    have h2 : P.real (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))ᶜ ≤ variance W P / ε ^ 2 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg W P) (sq_nonneg ε))] at h3
    calc P.real (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))ᶜ
        ≤ variance W P / ε ^ 2 := h2
      _ ≤ (C ^ 2 / (N : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hW_var (sq_nonneg ε)
      _ = C ^ 2 / ((N : ℝ) * ε ^ 2) := by rw [div_div]
  have hprob : P.real (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε)) +
      P.real (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))ᶜ = 1 := by
    rw [measureReal_compl (measurableSet_Icc.preimage hW_cont.measurable), probReal_univ]; ring
  change 1 - C ^ 2 / ((N : ℝ) * ε ^ 2) ≤ P.real (W ⁻¹' Set.Icc (μ_sum - ε) (μ_sum + ε))
  linarith

/-- Specialization of `wllnGoodSet_mem_and_density_ge` to `indepSeqMetric`: for statistically
independent injective sequences `v k` in `[a, b]` (`a < b`) with continuous strictly increasing
asymptotic distribution functions `F k`, if `f` is continuous on `[a, b]` and each `f(v j)`
(`j < N`, `0 < N`) has a continuous asymptotic distribution function, then `wllnGoodSet` belongs to
`measureDensityMeasurable` and `asymptoticDensitySystem` with density at least
`1 - C ^ 2 / (N * ε ^ 2)`. -/
theorem wllnGoodSet_indepSeqMetric_mem_and_density_ge {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).toUniformSpace)
      (completionMeasurableSpace (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)))
    (hP : IsNaturalMeasure (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind) P)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (N : ℕ) (hN : 0 < N)
    (hfv_cont : ∀ j < N, ∃ G : ℝ → ℝ, Continuous G ∧ HasAsymptoticDistFun (fun n ↦ f (v j n)) G)
    {ε : ℝ} (hε : 0 < ε) :
    let d := indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind
    let hd := (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    let hF_wmono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
    let V := wllnGoodSet a b hab.le v F hF_wmono hF_cont f N ε
    let C := sSup ((fun x ↦ |f x|) '' Set.Icc a b)
    V ∈ measureDensityMeasurable X ∧
      V ∈ asymptoticDensitySystem ∧
      asymptoticDensity V = measureDensity X V ∧
      1 - C ^ 2 / ((N : ℝ) * ε ^ 2) ≤ measureDensity X V :=
  wllnGoodSet_mem_and_density_ge _
    (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1 P hP hab hv
    (uniformContinuous_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)
    hF_cont hF hind hf_cont N hN hfv_cont hε

/-! ### Strong Law of Large Numbers for Continuous Extensions (Section 7, Lines 1016–1030) -/

/-- Under a totally bounded metric `d` with natural measure `P`, let `v k` in `[a, b]` (`a < b`)
be `d`-uniformly continuous, statistically independent, with continuous asymptotic distribution
functions `F k`. For any function `f` continuous on `[a, b]`, for `P`-almost every `α` in the
completion of `(ℕ+, d)`, the Cesàro difference
`(∑ j < N, f (seqExt X (v j) α)) / N - (∑ j < N, ∫ x, f x dλ_{F j}) / N` converges to `0`. -/
theorem ae_tendsto_sum_comp_seqExt_sub_integral
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    (hv_uc : ∀ k, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v k))
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    let hF_mono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
    ∀ᵐ α ∂P, Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, f (seqExt X (v j) α)) / (N : ℝ) -
        (∑ j ∈ Finset.range N, ∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
          ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ))
      atTop (𝓝 0) := by
  intro _ _ _ _ X hF_mono
  have _ : IsProbabilityMeasure P := hP.1
  let f_ext : ℝ → ℝ := Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1)
  have hf_ext_cont : Continuous f_ext :=
    (hf_cont.comp_continuous continuous_subtype_val fun y ↦ y.2).Icc_extend'
  have hindep_v : iIndepFun (fun k : ℕ ↦ seqExt X (v k)) P :=
    iIndepFun_seqExt_of_statisticallyIndependent d hd P hP hab hv hv_uc hF_cont hF hind
  let Y : ℕ → UniformSpace.Completion ℕ+ → ℝ := fun j α ↦ f (seqExt X (v j) α)
  have hY_eq : ∀ j α, Y j α = f_ext (seqExt X (v j) α) := fun j α ↦
    (Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1)
      (seqExt_mem_Icc X ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr
        (hv_uc j)) (hv j) α)).symm
  have hY_cont : ∀ j, Continuous (Y j) := fun j ↦ by
    have heq : Y j = fun α ↦ f_ext (seqExt X (v j) α) := funext (hY_eq j)
    rw [heq]
    exact hf_ext_cont.comp (continuous_seqExt X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)))
  have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
    (memLp_two_of_continuous_compact (hY_cont j)).integrable one_le_two
  have hY_mean : ∀ j, ∫ α, Y j α ∂P =
      ∫ x, f_ext x ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure := fun j ↦
    integral_comp_seqExt_eq_integral_stieltjes d hd P hP hab (hv j) (hv_uc j)
      (hF_cont j) (hF j) hf_cont
  let μ : ℕ → ℝ := fun j ↦ ∫ α, Y j α ∂P
  let Z : ℕ → UniformSpace.Completion ℕ+ → ℝ := fun j α ↦ Y j α - μ j
  have hindep_Z : iIndepFun Z P := by
    have heq : Z = fun j α ↦ f_ext (seqExt X (v j) α) - μ j := by
      ext j α; simp only [Z, hY_eq j α]
    rw [heq]
    exact iIndepFun_comp hindep_v fun j ↦ (hf_ext_cont.sub continuous_const).measurable
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦
    ((hY_cont j).sub continuous_const).measurable.aemeasurable
  have hZ_mean : ∀ j, ∫ α, Z j α ∂P = 0 := fun j ↦ by
    simp only [Z]
    rw [integral_sub (hY_int j) (integrable_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, sub_self]
  let C := sSup ((fun x ↦ |f x|) '' Set.Icc a b)
  have hY_abs : ∀ j α, |Y j α| ≤ C := fun j α ↦
    abs_le_sSup_abs_image hf_cont (seqExt_mem_Icc X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)) (hv j) α)
  have hμ_abs : ∀ j, |μ j| ≤ C := fun j ↦ calc
    |∫ α, Y j α ∂P| ≤ ∫ α, |Y j α| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _α, C ∂P := integral_mono (hY_int j).abs (integrable_const _) (hY_abs j)
    _ = C := by simp
  have hZ_bound : ∀ j, ∀ᵐ α ∂P, |Z j α| ≤ 2 * C := fun j ↦
    Eventually.of_forall fun α ↦ (abs_sub _ _).trans (by linarith [hY_abs j α, hμ_abs j])
  have hae := ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_atTop_of_abs_le
    hindep_Z hZ_meas hZ_mean hZ_bound
  refine hae.mono fun α hα ↦ ?_
  have hcong : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, Z j α) / (N : ℝ) =
        (∑ j ∈ Finset.range N, f (seqExt X (v j) α)) / (N : ℝ) -
          (∑ j ∈ Finset.range N, ∫ x, f_ext x
            ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ) := fun N ↦ by
    simp only [Z, μ, Y]
    rw [Finset.sum_sub_distrib, sub_div]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ hY_mean j
  simpa only [hcong] using hα

/-- Specialization of `ae_tendsto_sum_comp_seqExt_sub_integral` to `indepSeqMetric`. -/
theorem ae_tendsto_sum_comp_seqExt_indepSeqMetric_sub_integral {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).toUniformSpace)
      (completionMeasurableSpace (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)))
    (hP : IsNaturalMeasure (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind) P)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) :
    let d := indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind
    let hd := (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    let hF_wmono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
    ∀ᵐ α ∂P, Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, f (seqExt X (v j) α)) / (N : ℝ) -
        (∑ j ∈ Finset.range N, ∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
          ∂(toStieltjesFun (F j) (hF_wmono j) (hF_cont j)).measure) / (N : ℝ))
      atTop (𝓝 0) :=
  ae_tendsto_sum_comp_seqExt_sub_integral _
    (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1 P hP hab hv
    (uniformContinuous_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)
    hF_cont hF hind hf_cont

private lemma sum_range_one_half_pow_succ_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  have heq : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ N := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]
  linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) N]

/-- Under a totally bounded metric `d` with natural measure `P`, let `v k` in `[a, b]` (`a < b`)
be `d`-uniformly continuous, statistically independent, with continuous asymptotic distribution
functions `F k`. For any `f` continuous on `[a, b]` and `P`-almost every `α`, there exists a
non-increasing sequence `ε : ℕ → ℝ` of positive radii such that for every selection `k : ℕ → ℕ+`
with `(k j : Completion ℕ+) ∈ Metric.ball α (ε j)`, the difference
`(∑ j < N, f (v j (k j))) / N - (∑ j < N, ∫ x, f x dλ_{F j}) / N` converges to `0`. -/
theorem ae_exists_antitone_pos_tendsto_sum_comp_sub_integral
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv : ∀ k n, v k n ∈ Set.Icc a b)
    (hv_uc : ∀ k, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v k))
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let hF_mono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
    ∀ᵐ α ∂P, ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ j, 0 < ε j) ∧
      ∀ k : ℕ → ℕ+, (∀ j, ((k j : UniformSpace.Completion ℕ+) ∈ Metric.ball α (ε j))) →
        Tendsto (fun N : ℕ ↦
          (∑ j ∈ Finset.range N, f (v j (k j))) / (N : ℝ) -
            (∑ j ∈ Finset.range N, ∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
              ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ))
          atTop (𝓝 0) := by
  intro _ _ _ _ hF_mono
  have _ : IsProbabilityMeasure P := hP.1
  let X := naturalMeasureDensitySpace d hd P hP.1
  let f_ext : ℝ → ℝ := Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1)
  have hf_ext_cont : Continuous f_ext :=
    (hf_cont.comp_continuous continuous_subtype_val fun y ↦ y.2).Icc_extend'
  have hae := ae_tendsto_sum_comp_seqExt_sub_integral d hd P hP hab hv hv_uc
    hF_cont hF hind hf_cont
  refine hae.mono fun α hα ↦ ?_
  have hcont_at : ∀ j : ℕ, ContinuousAt (fun β ↦ f_ext (seqExt X (v j) β)) α := fun j ↦
    (hf_ext_cont.comp (continuous_seqExt X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)))).continuousAt
  have hδ_ex : ∀ j : ℕ, ∃ δ > 0, ∀ β : UniformSpace.Completion ℕ+, dist β α < δ →
      |f_ext (seqExt X (v j) β) - f_ext (seqExt X (v j) α)| < (1 / 2 : ℝ) ^ (j + 1) :=
    fun j ↦ by
      obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont_at j)
        ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
      exact ⟨δ, hδ, fun β hβ ↦ Real.dist_eq _ _ ▸ h hβ⟩
  choose δ hδ_pos hδ_spec using hδ_ex
  let ε : ℕ → ℝ := Nat.rec (δ 0) fun j r ↦ min r (δ (j + 1))
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ by
    induction j with
    | zero => exact hδ_pos 0
    | succ j ih => exact lt_min ih (hδ_pos (j + 1))
  have hε_anti : Antitone ε := antitone_nat_of_succ_le fun j ↦ min_le_left _ _
  have hε_le : ∀ j : ℕ, ε j ≤ δ j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact min_le_right _ _
  refine ⟨ε, hε_anti, hε_pos, fun k hk ↦ ?_⟩
  have hpt : ∀ j : ℕ, |f (v j (k j)) - f (seqExt X (v j) α)| < (1 / 2 : ℝ) ^ (j + 1) :=
    fun j ↦ by
      have hv_seq := (isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)
      have h_emb : seqExt X (v j) (k j : UniformSpace.Completion ℕ+) = v j (k j) :=
        seqExt_apply_emb X hv_seq (k j)
      have h1 : f (v j (k j)) = f_ext (seqExt X (v j) (k j : UniformSpace.Completion ℕ+)) := by
        rw [h_emb]
        exact (Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1) (hv j (k j))).symm
      have h2 : f (seqExt X (v j) α) = f_ext (seqExt X (v j) α) :=
        (Set.IccExtend_of_mem hab.le (fun y : Set.Icc a b ↦ f y.1)
          (seqExt_mem_Icc X hv_seq (hv j) α)).symm
      rw [h1, h2]
      exact hδ_spec j _ ((Metric.mem_ball.mp (hk j)).trans_le (hε_le j))
  let diff : ℕ → ℝ := fun N ↦
    (∑ j ∈ Finset.range N, f (v j (k j))) / (N : ℝ) -
      (∑ j ∈ Finset.range N, f (seqExt X (v j) α)) / (N : ℝ)
  have hdiff_bound : ∀ N : ℕ, 1 ≤ N → |diff N| ≤ 1 / (N : ℝ) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc |diff N|
        = |(∑ j ∈ Finset.range N, (f (v j (k j)) - f (seqExt X (v j) α))) / (N : ℝ)| := by
          simp only [diff, Finset.sum_sub_distrib, sub_div]
      _ = |∑ j ∈ Finset.range N, (f (v j (k j)) - f (seqExt X (v j) α))| / (N : ℝ) := by
          rw [abs_div, abs_of_pos hN_pos]
      _ ≤ (∑ j ∈ Finset.range N, |f (v j (k j)) - f (seqExt X (v j) α)|) / (N : ℝ) := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1)) / (N : ℝ) := by
          gcongr with j _; exact (hpt j).le
      _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right (sum_range_one_half_pow_succ_le N) hN_pos.le
  have hdiff_tendsto : Tendsto diff atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, hdiff_bound⟩) ?_
    simpa [one_div] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsum := hdiff_tendsto.add hα
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only [diff, X]
  ring

/-- Specialization of `ae_exists_antitone_pos_tendsto_sum_comp_sub_integral` to
`indepSeqMetric`. -/
theorem ae_exists_antitone_pos_tendsto_sum_comp_indepSeqMetric_sub_integral
    {a b : ℝ} (hab : a < b)
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k)) (hv : ∀ k n, v k n ∈ Set.Icc a b)
    {F : ℕ → ℝ → ℝ} (hF_cont : ∀ k, Continuous (F k))
    (hF : ∀ k, HasAsymptoticDistFun (v k) (F k))
    (hF_mono : ∀ k, StrictMonoOn (F k) (Set.Icc a b))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).toUniformSpace)
      (completionMeasurableSpace (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)))
    (hP : IsNaturalMeasure (indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind) P)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) :
    let _ := indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind
    let hF_wmono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
    ∀ᵐ α ∂P, ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ j, 0 < ε j) ∧
      ∀ k : ℕ → ℕ+, (∀ j, ((k j : UniformSpace.Completion ℕ+) ∈ Metric.ball α (ε j))) →
        Tendsto (fun N : ℕ ↦
          (∑ j ∈ Finset.range N, f (v j (k j))) / (N : ℝ) -
            (∑ j ∈ Finset.range N, ∫ x, Set.IccExtend hab.le (fun y : Set.Icc a b ↦ f y.1) x
              ∂(toStieltjesFun (F j) (hF_wmono j) (hF_cont j)).measure) / (N : ℝ))
          atTop (𝓝 0) :=
  ae_exists_antitone_pos_tendsto_sum_comp_sub_integral _
    (isNaturalMetric_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind).1 P hP hab hv
    (uniformContinuous_indepSeqMetric hab (hv_inj 0) hv hF_cont hF hF_mono hind)
    hF_cont hF hind hf_cont

/-! ### Almost Sure Uniform Distribution Modulo 1 (Section 7, Lines 1032–1055) -/

/-- The uniform distribution function `x ↦ max 0 (min x 1)` is strictly monotone on `[0, 1]`. -/
lemma strictMonoOn_clamp01 :
    StrictMonoOn (fun x : ℝ ↦ max 0 (min x 1)) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy ↦ by
    simp only [min_eq_left hx.2, max_eq_right hx.1, min_eq_left hy.2, max_eq_right hy.1, hxy]

/-- Under a totally bounded metric `d` with natural measure `P`, if statistically independent
`d`-uniformly continuous sequences `v k` are each uniformly distributed modulo `1`, then for
`P`-almost every `α` in the completion of `(ℕ+, d)`, the sequence
`n ↦ seqExt X (v ((n : ℕ) - 1)) α` is uniformly distributed modulo `1`. -/
theorem ae_isUniformlyDistributedModOne_seqExt
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ → ℕ+ → ℝ}
    (hv_uc : ∀ k, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v k))
    (hv_ud : ∀ k, IsUniformlyDistributedModOne (v k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    ∀ᵐ α ∂P, IsUniformlyDistributedModOne (fun n : ℕ+ ↦ seqExt X (v ((n : ℕ) - 1)) α) := by
  intro _ _ _ _ X
  have _ : IsProbabilityMeasure P := hP.1
  let hv : ∀ k n, v k n ∈ Set.Icc (0 : ℝ) 1 := fun k n ↦ (hv_ud k).1 n
  let F : ℕ → ℝ → ℝ := fun _ x ↦ max 0 (min x 1)
  have hF_cont : ∀ k, Continuous (F k) := fun _ ↦
    continuous_const.max (continuous_id.min continuous_const)
  have hF : ∀ k, HasAsymptoticDistFun (v k) (F k) := fun k ↦ (hv_ud k).2
  have hF_mono : ∀ k, Monotone (F k) := fun k ↦ (hF k).hasWeakAsymptoticDistFun.2.2.1
  have h_pow : ∀ h : ℕ, ∀ᵐ α ∂P,
      Tendsto (fun N ↦ cesaroAvg (fun n : ℕ+ ↦ (seqExt X (v ((n : ℕ) - 1)) α) ^ h) N)
        atTop (𝓝 (1 / ((h : ℝ) + 1))) := fun h ↦ by
    have hint_val : ∀ j : ℕ,
        ∫ x, Set.IccExtend zero_le_one (fun y : Set.Icc (0 : ℝ) 1 ↦ y.1 ^ h) x
          ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure = 1 / ((h : ℝ) + 1) :=
      fun j ↦ tendsto_nhds_unique
        (meanVal_comp_eq_integral_stieltjes (zero_lt_one' ℝ) (hv j) (hF_cont j) (hF j)
          (continuous_pow h).continuousOn)
        ((isUniformlyDistributedModOne_iff_tendsto_pow (hv j)).mp (hv_ud j) h)
    have hae := ae_tendsto_sum_comp_seqExt_sub_integral d hd P hP (zero_lt_one' ℝ)
      hv hv_uc hF_cont hF hind (f := fun x : ℝ ↦ x ^ h) (continuous_pow h).continuousOn
    refine hae.mono fun α hα ↦ ?_
    have hdiff : Tendsto (fun N : ℕ ↦
        cesaroAvg (fun n : ℕ+ ↦ (seqExt X (v ((n : ℕ) - 1)) α) ^ h) N -
          1 / ((h : ℝ) + 1)) atTop (𝓝 0) := by
      refine hα.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlhs : (∑ j ∈ Finset.range N, (seqExt X (v j) α) ^ h) / (N : ℝ) =
          cesaroAvg (fun n : ℕ+ ↦ (seqExt X (v ((n : ℕ) - 1)) α) ^ h) N := by
        rw [cesaroAvg_def, div_eq_inv_mul]
        rfl
      have hrhs : (∑ j ∈ Finset.range N,
          ∫ x, Set.IccExtend zero_le_one (fun y : Set.Icc (0 : ℝ) 1 ↦ y.1 ^ h) x
            ∂(toStieltjesFun (F j) (hF_mono j) (hF_cont j)).measure) / (N : ℝ) =
          1 / ((h : ℝ) + 1) := by
        simp_rw [hint_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hN_pos.ne']
      rw [hlhs, hrhs]
    simpa using hdiff.add (tendsto_const_nhds (x := 1 / ((h : ℝ) + 1)))
  refine (ae_all_iff.mpr h_pow).mono fun α hα ↦ ?_
  have hmem : ∀ n : ℕ+, seqExt X (v ((n : ℕ) - 1)) α ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    seqExt_mem_Icc X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mpr (hv_uc ((n : ℕ) - 1)))
      (hv ((n : ℕ) - 1)) α
  exact (isUniformlyDistributedModOne_iff_tendsto_pow hmem).mpr hα

/-- Specialization of `ae_isUniformlyDistributedModOne_seqExt` to `indepSeqMetric`. -/
theorem ae_isUniformlyDistributedModOne_seqExt_indepSeqMetric
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k))
    (hv_ud : ∀ k, IsUniformlyDistributedModOne (v k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
          (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
          (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind).toUniformSpace)
      (completionMeasurableSpace
        (indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
          (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
          (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind)))
    (hP : IsNaturalMeasure
      (indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
        (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
        (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind) P) :
    let d := indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind
    let hd := (isNaturalMetric_indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0)
      (fun k n ↦ (hv_ud k).1 n)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind).1
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    let X := naturalMeasureDensitySpace d hd P hP.1
    ∀ᵐ α ∂P, IsUniformlyDistributedModOne (fun n : ℕ+ ↦ seqExt X (v ((n : ℕ) - 1)) α) :=
  let d := indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
    (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
    (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind
  let hd := (isNaturalMetric_indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0)
    (fun k n ↦ (hv_ud k).1 n)
    (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
    (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind).1
  ae_isUniformlyDistributedModOne_seqExt d hd P hP
    (uniformContinuous_indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind)
    hv_ud hind

private lemma abs_pow_sub_pow_le_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (h : ℕ) :
    |x ^ h - y ^ h| ≤ (h : ℝ) * |x - y| := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hpow : |x ^ h| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hx.1 h)]
      exact pow_le_one₀ hx.1 hx.2
    have hyabs : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
    have hid : x ^ (h + 1) - y ^ (h + 1) = (x - y) * x ^ h + y * (x ^ h - y ^ h) := by ring
    calc |x ^ (h + 1) - y ^ (h + 1)|
        = |(x - y) * x ^ h + y * (x ^ h - y ^ h)| := by rw [hid]
      _ ≤ |(x - y) * x ^ h| + |y * (x ^ h - y ^ h)| := abs_add_le _ _
      _ = |x - y| * |x ^ h| + |y| * |x ^ h - y ^ h| := by rw [abs_mul, abs_mul]
      _ ≤ |x - y| * 1 + 1 * ((h : ℝ) * |x - y|) := by
          gcongr
      _ = ((h + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-- Under a totally bounded metric `d` with natural measure `P`, if statistically independent
`d`-uniformly continuous sequences `v k` are each uniformly distributed modulo `1`, then for
`P`-almost every `α`, there exists a strictly decreasing sequence `ε : ℕ → ℝ` of positive radii
such that every selection `k : ℕ → ℕ+` with `(k j : Completion ℕ+) ∈ Metric.ball α (ε j)` yields a
sequence `n ↦ v ((n : ℕ) - 1) (k ((n : ℕ) - 1))` uniformly distributed modulo `1`. -/
theorem ae_exists_strictAnti_pos_isUniformlyDistributedModOne
    (d : MetricSpace ℕ+) (hd : @TotallyBounded ℕ+ d.toUniformSpace Set.univ)
    (P : @Measure (@UniformSpace.Completion ℕ+ d.toUniformSpace) (completionMeasurableSpace d))
    (hP : IsNaturalMeasure d P) {v : ℕ → ℕ+ → ℝ}
    (hv_uc : ∀ k, @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (v k))
    (hv_ud : ∀ k, IsUniformlyDistributedModOne (v k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1)) :
    let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
    let _ := completionMeasurableSpace d
    have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
    ∀ᵐ α ∂P, ∃ ε : ℕ → ℝ, StrictAnti ε ∧ (∀ j, 0 < ε j) ∧
      ∀ k : ℕ → ℕ+, (∀ j, ((k j : UniformSpace.Completion ℕ+) ∈ Metric.ball α (ε j))) →
        IsUniformlyDistributedModOne (fun n : ℕ+ ↦ v ((n : ℕ) - 1) (k ((n : ℕ) - 1))) := by
  intro _ _ _ _
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hae := ae_isUniformlyDistributedModOne_seqExt d hd P hP hv_uc hv_ud hind
  refine hae.mono fun α hα ↦ ?_
  have hcont_at : ∀ j : ℕ, ContinuousAt (seqExt X (v j)) α := fun j ↦
    (continuous_seqExt X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j))).continuousAt
  have hδ_ex : ∀ j : ℕ, ∃ δ > 0, ∀ β : UniformSpace.Completion ℕ+, dist β α < δ →
      |seqExt X (v j) β - seqExt X (v j) α| < (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont_at j)
      ((1 / 2 : ℝ) ^ (j + 1)) (by positivity)
    exact ⟨δ, hδ, fun β hβ ↦ Real.dist_eq _ _ ▸ h hβ⟩
  choose δ hδ_pos hδ_spec using hδ_ex
  let ε : ℕ → ℝ := Nat.rec (δ 0) fun j r ↦ min (r / 2) (δ (j + 1))
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ by
    induction j with
    | zero => exact hδ_pos 0
    | succ j ih => exact lt_min (half_pos ih) (hδ_pos (j + 1))
  have hε_strictAnti : StrictAnti ε :=
    strictAnti_nat_of_succ_lt fun j ↦ (min_le_left _ _).trans_lt (half_lt_self (hε_pos j))
  have hε_le : ∀ j : ℕ, ε j ≤ δ j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact min_le_right _ _
  refine ⟨ε, hε_strictAnti, hε_pos, fun k hk ↦ ?_⟩
  let w : ℕ+ → ℝ := fun n ↦ v ((n : ℕ) - 1) (k ((n : ℕ) - 1))
  have hw_mem : ∀ n : ℕ+, w n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ (hv_ud ((n : ℕ) - 1)).1 _
  rw [isUniformlyDistributedModOne_iff_tendsto_pow hw_mem]
  intro h
  have hu_mem : ∀ n : ℕ+, seqExt X (v ((n : ℕ) - 1)) α ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    seqExt_mem_Icc X
      ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mpr (hv_uc ((n : ℕ) - 1)))
      (hv_ud ((n : ℕ) - 1)).1 α
  have hu_pow := (isUniformlyDistributedModOne_iff_tendsto_pow hu_mem).mp hα h
  have hpt_dist : ∀ j : ℕ, |v j (k j) - seqExt X (v j) α| < (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    have hv_seq := (isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr (hv_uc j)
    rw [← seqExt_apply_emb X hv_seq (k j)]
    exact hδ_spec j _ ((Metric.mem_ball.mp (hk j)).trans_le (hε_le j))
  have hpt_pow : ∀ j : ℕ,
      |(v j (k j)) ^ h - (seqExt X (v j) α) ^ h| ≤ (h : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := fun j ↦
    (abs_pow_sub_pow_le_of_mem_Icc ((hv_ud j).1 (k j))
      (seqExt_mem_Icc X ((isSeqUniformlyContinuous_coe_iff_uniformContinuous d (v j)).mpr
        (hv_uc j)) (hv_ud j).1 α) h).trans
      (mul_le_mul_of_nonneg_left (hpt_dist j).le (Nat.cast_nonneg h))
  let diff : ℕ → ℝ := fun N ↦
    cesaroAvg (fun n ↦ (w n) ^ h) N -
      cesaroAvg (fun n : ℕ+ ↦ (seqExt X (v ((n : ℕ) - 1)) α) ^ h) N
  have hdiff_bound : ∀ N : ℕ, 1 ≤ N → |diff N| ≤ (h : ℝ) * (1 / (N : ℝ)) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc |diff N|
        = |cesaroAvg (fun n ↦ (w n) ^ h - (seqExt X (v ((n : ℕ) - 1)) α) ^ h) N| := by
          simp only [diff, ← cesaroAvg_sub]
      _ = |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
            ((v j (k j)) ^ h - (seqExt X (v j) α) ^ h)| := by
          simp only [cesaroAvg_def, w]; rfl
      _ = (N : ℝ)⁻¹ * |∑ j ∈ Finset.range N, ((v j (k j)) ^ h - (seqExt X (v j) α) ^ h)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, |(v j (k j)) ^ h - (seqExt X (v j) α) ^ h| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (h : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by
          gcongr with j _; exact hpt_pow j
      _ = (h : ℝ) * (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) := by
          rw [← Finset.mul_sum, one_div]; ring
      _ ≤ (h : ℝ) * (1 / (N : ℝ)) * 1 := by
          gcongr; exact sum_range_one_half_pow_succ_le N
      _ = (h : ℝ) * (1 / (N : ℝ)) := mul_one _
  have hdiff_tendsto : Tendsto diff atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, hdiff_bound⟩) ?_
    simpa [one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (h : ℝ)
  simpa [diff] using hdiff_tendsto.add hu_pow

/-- Specialization of `ae_exists_strictAnti_pos_isUniformlyDistributedModOne` to
`indepSeqMetric`. -/
theorem ae_exists_strictAnti_pos_isUniformlyDistributedModOne_indepSeqMetric
    {v : ℕ → ℕ+ → ℝ} (hv_inj : ∀ k, Function.Injective (v k))
    (hv_ud : ∀ k, IsUniformlyDistributedModOne (v k))
    (hind : ∀ m, AreStatisticallyIndependent (fun j : Fin m ↦ v j.1))
    (P : @Measure
      (@UniformSpace.Completion ℕ+
        (indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
          (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
          (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind).toUniformSpace)
      (completionMeasurableSpace
        (indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
          (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
          (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind)))
    (hP : IsNaturalMeasure
      (indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
        (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
        (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind) P) :
    let _ := indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind
    ∀ᵐ α ∂P, ∃ ε : ℕ → ℝ, StrictAnti ε ∧ (∀ j, 0 < ε j) ∧
      ∀ k : ℕ → ℕ+, (∀ j, ((k j : UniformSpace.Completion ℕ+) ∈ Metric.ball α (ε j))) →
        IsUniformlyDistributedModOne (fun n : ℕ+ ↦ v ((n : ℕ) - 1) (k ((n : ℕ) - 1))) :=
  ae_exists_strictAnti_pos_isUniformlyDistributedModOne _
    (isNaturalMetric_indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind).1 P hP
    (uniformContinuous_indepSeqMetric (zero_lt_one' ℝ) (hv_inj 0) (fun k n ↦ (hv_ud k).1 n)
      (fun _ ↦ continuous_const.max (continuous_id.min continuous_const))
      (fun k ↦ (hv_ud k).2) (fun _ ↦ strictMonoOn_clamp01) hind)
    hv_ud hind

end Papers.arxiv_2205_15365
