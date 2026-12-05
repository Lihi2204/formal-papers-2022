module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SubshiftMinimality
public import Papers.arxiv_2204_03902.MeanDimensionCalc
public import Papers.arxiv_2204_03902.SamplingAndInterpolation
public import Papers.arxiv_2204_03902.SignalEmbedding
import PaperLib.Topology.Dimension.CoveringDimension

/-!
# Main Theorems, Non-Vacuity Witnesses, and Compiled-Source Discrepancies

This module proves the main results of Jianjie Zhao, *Minimal subsystems of given mean dimension
in Bernstein spaces* (`arXiv:2204.03902`, `main.tex`), together
with joint non-vacuity witnesses and compiling counterexamples for all compiled-source
discrepancies:

1. **Main Theorem 1 (1) (`mainTheorem1_part1`, `main.tex:408`)**: for any $a < b$ and
   $0 \le s < 2(b - a)$, there exists a minimal subsystem $(X, \sigma)$ of
   $(\mathcal{B}^{\mathbb{C}}([a, b]), \sigma)$ of mean dimension $s$.
2. **Main Theorem 1 (2) (`mainTheorem1_part2`, `main.tex:410`)**: for any $c > 0$ and
   $0 \le t < 2c$, there exists a minimal subsystem $(X, \sigma)$ of
   $(\mathcal{B}([-c, c]), \sigma)$ of mean dimension $t$, via the real-part embedding
   $H(f) = (f + \bar{f})/2$.
3. **Main Theorem 1 (`mainTheorem1`, `main.tex:405-412`)**: combined statement of parts (1) and
   (2).
4. **Main Theorem 2 (`mainTheorem2`, `main.tex:415-417`)**: for any $0 \le a < 1$ and
   $0 \le r < a$, there exists a minimal topological dynamical system $(X, T)$ of mean dimension $r$
   embedding dynamically into both $(\mathcal{B}([-a/2, a/2]), \sigma)$ and
   $([0, 1]^{\mathbb{Z}}, \sigma)$, using the affine rescaling $f \mapsto ((f(n) + 1) / 2)_n$ in
   place of the unrescaled map in `main.tex:894`.
5. **Non-vacuity & Errata (`erratum_param_overshoot`, `erratum_carrier_sign`,
   `erratum_unit_range`)**: joint non-vacuity witnesses and compiling counterexamples for the
   compiled-source errors at `main.tex:512`, `main.tex:666, 740`, and `main.tex:894` (complementing
   `lemma2_1_counterexample_gt_one` and `cor2_4_real_counterexample`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise

/-! ### 1. Main Theorem 1 (`main.tex:405-412`) -/

private theorem isMinimalSubset_restrict_univ {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) {M : Set X} (hM : Dynamics.IsMinimalSubset f M) :
    Dynamics.IsMinimalSubset hM.isClosedInvariant.restrict Set.univ := by
  rw [Dynamics.isMinimalSubset_univ_iff (hM.isClosedInvariant.continuous_restrict hf)]
  refine ⟨⟨⟨hM.nonempty.some, hM.nonempty.some_mem⟩⟩, fun x ↦ ?_⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨y, hyU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have hy_mem : (y : X) ∈ closure (Set.range fun n : ℕ ↦ f^[n] (x : X)) := by
    rw [hM.closure_orbit_eq hf x.2]
    exact y.2
  obtain ⟨z, hzV, n, rfl⟩ := mem_closure_iff.mp hy_mem V hV hyU
  refine ⟨(hM.isClosedInvariant.restrict)^[n] x, ?_, n, rfl⟩
  simpa [Set.mem_preimage, Dynamics.IsClosedInvariant.coe_restrict_iterate_apply] using hzV

/-- **Main Theorem 1 (1)** (`main.tex:408`): for any real numbers $a < b$ and $0 \le s < 2(b - a)$,
there exists a minimal closed shift-invariant subsystem $X$ of
$\mathcal{B}^{\mathbb{C}}([a, b])$ whose restricted shift has topological mean dimension $s$. -/
theorem mainTheorem1_part1 {a b s : ℝ} (hab : a < b) (hs0 : 0 ≤ s) (hs : s < 2 * (b - a)) :
    ∃ X : Set (BoundedContinuousFunction.BernsteinSpace (Set.Icc a b)),
      Dynamics.IsMinimalSubset (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) X ∧
      ∀ hX : Dynamics.IsClosedInvariant
          (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) X,
        Dynamics.meanDim hX.restrict = ENNReal.ofReal s := by
  by_cases hs_zero : s = 0
  · subst hs_zero
    refine ⟨{(0 : BoundedContinuousFunction.BernsteinSpace (Set.Icc a b))}, ?_, fun hX ↦ ?_⟩
    · have hshift0 : BoundedContinuousFunction.bernsteinShift (Set.Icc a b) 0 = 0 := by
        apply BoundedContinuousFunction.BernsteinSpace.ext
        ext x
        rw [BoundedContinuousFunction.bernsteinShift_coe_apply,
          BoundedContinuousFunction.BernsteinSpace.coe_zero]
        rfl
      rw [Dynamics.isMinimalSubset_iff]
      refine ⟨Set.singleton_nonempty 0, isClosed_singleton, fun x hx ↦ ?_,
        fun K hKsub hKne _ _ ↦ ?_⟩
      · rw [Set.mem_singleton_iff] at hx ⊢
        rw [hx, hshift0]
      · exact Set.Subset.antisymm hKsub
          (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hKsub hKne.some_mem)) ▸
            hKne.some_mem))
    · have hsub : Subsingleton ({(0 : BoundedContinuousFunction.BernsteinSpace (Set.Icc a b))} :
          Set (BoundedContinuousFunction.BernsteinSpace (Set.Icc a b))) :=
        ⟨fun x y ↦ Subtype.ext
          ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm)⟩
      have _ : CompactSpace ({(0 : BoundedContinuousFunction.BernsteinSpace (Set.Icc a b))} :
          Set (BoundedContinuousFunction.BernsteinSpace (Set.Icc a b))) :=
        isCompact_iff_compactSpace.mp hX.isClosed.isCompact
      rw [ENNReal.ofReal_zero]
      exact Dynamics.meanDim_eq_zero_of_coveringDim_lt_top
        ((coveringDim_le_iff.mpr (@hasCoveringDimLE_zero_of_subsingleton _ _ hsub)).trans_lt
          (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top 0)))
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    obtain ⟨P⟩ := exists_signalParams hab hs_pos hs
    obtain ⟨K⟩ := exists_interpolationKernel P
    refine ⟨signalSystem P K, ?_, fun hX ↦ ?_⟩
    · have _ : CompactSpace (toeplitzSubshift P.q P.ratio) :=
        isCompact_iff_compactSpace.mp (isCompact_toeplitzSubshift P.q P.ratio)
      have _ : NeZero P.p := P.neZero_p
      rw [signalSystem_def]
      exact isMinimalSubset_range_of_injective_equivariant
        (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
          (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
          (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2).continuous
        (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)).continuous
        (continuous_signalEmbedding P K)
        (injective_signalEmbedding P K)
        (semiconj_signalEmbedding P K)
        (isMinimalSubset_toeplitzSkewShift P.q P.p (P.ratio_pos hs_pos) P.ratio_lt_one)
    · have _ : NeZero P.p := P.neZero_p
      have hh : (signalSystemHomeomorph P K).IsTopologicalConjugacy
          (@skewShiftHomeomorph P.q P.p P.neZero_p (toeplitzSubshift P.q P.ratio)
            (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).1
            (mapsTo_twoSidedShift_toeplitzSubshift P.q P.ratio).2).toFun
          hX.restrict := signalSystemConjugacy P K
      have hmd := meanDim_toeplitzSkewShift_of_isTopologicalConjugacy P.q P.p
        (P.ratio_pos hs_pos) P.ratio_lt_one (signalSystemHomeomorph P K) hh
      rwa [P.two_mul_q_mul_ratio_div_p] at hmd

private def realPartMap (ε₀ c : ℝ) (hε₀ : 0 < ε₀) (hc : ε₀ < c)
    (f : BoundedContinuousFunction.BernsteinSpace (Set.Icc ε₀ c)) :
    BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-c) c) :=
  ⟨f.1.re, (BoundedContinuousFunction.norm_re_le f.1).trans f.norm_le_one,
    f.isBandLimitedOn.re_isRealBandLimitedOn (by linarith) le_rfl⟩

private theorem continuous_realPartMap (ε₀ c : ℝ) (hε₀ : 0 < ε₀) (hc : ε₀ < c) :
    Continuous (realPartMap ε₀ c hε₀ hc) := by
  suffices hlip : LipschitzWith 1 (realPartMap ε₀ c hε₀ hc) from hlip.continuous
  refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, BoundedContinuousFunction.RealBernsteinSpace.dist_eq,
    BoundedContinuousFunction.BernsteinSpace.dist_eq,
    BoundedContinuousFunction.bernsteinDist_def, BoundedContinuousFunction.bernsteinDist_def]
  refine (BoundedContinuousFunction.bernsteinDist_summable _ _).tsum_le_tsum (fun n ↦ ?_)
    (BoundedContinuousFunction.bernsteinDist_summable _ _)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [BoundedContinuousFunction.localSupDist_def]
  refine csSup_le ⟨dist (BoundedContinuousFunction.ofReal (realPartMap ε₀ c hε₀ hc f₁).1 0)
      (BoundedContinuousFunction.ofReal (realPartMap ε₀ c hε₀ hc f₂).1 0),
    Set.mem_image_of_mem _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hle : dist (BoundedContinuousFunction.ofReal (realPartMap ε₀ c hε₀ hc f₁).1 x)
      (BoundedContinuousFunction.ofReal (realPartMap ε₀ c hε₀ hc f₂).1 x) ≤
      dist (f₁.1 x) (f₂.1 x) := by
    rw [BoundedContinuousFunction.ofReal_apply, BoundedContinuousFunction.ofReal_apply]
    dsimp [realPartMap]
    rw [BoundedContinuousFunction.re_apply, BoundedContinuousFunction.re_apply,
      Complex.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← Complex.sub_re]
    exact Complex.abs_re_le_norm (f₁.1 x - f₂.1 x)
  exact hle.trans (BoundedContinuousFunction.dist_apply_le_localSupDist hx)

private theorem injective_realPartMap (ε₀ c : ℝ) (hε₀ : 0 < ε₀) (hc : ε₀ < c) :
    Function.Injective (realPartMap ε₀ c hε₀ hc) := by
  intro f₁ f₂ h
  have hre : f₁.1.re = f₂.1.re := congrArg Subtype.val h
  have hsub_re : (f₁.1 - f₂.1).re = 0 := by
    rw [BoundedContinuousFunction.re_sub, hre, sub_self]
  have hsum : (f₁.1 - f₂.1) + (f₁.1 - f₂.1).conj = 0 := by
    have h0 : BoundedContinuousFunction.ofReal (f₁.1 - f₂.1).re = 0 := by
      rw [hsub_re, BoundedContinuousFunction.ofReal_zero]
    rw [BoundedContinuousFunction.ofReal_re_eq_half_add_conj] at h0
    exact smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0) |>.mp h0
  have hneg : f₁.1 - f₂.1 = -(f₁.1 - f₂.1).conj := eq_neg_of_add_eq_zero_left hsum
  have hbl1 : (f₁.1 - f₂.1).IsBandLimitedOn (Set.Icc ε₀ c) :=
    f₁.isBandLimitedOn.sub f₂.isBandLimitedOn
  have hbl2 : (f₁.1 - f₂.1).IsBandLimitedOn (-(Set.Icc ε₀ c)) := by
    rw [hneg]
    exact hbl1.conj.neg
  have hdj : Disjoint (Set.Icc ε₀ c) (-(Set.Icc ε₀ c)) := by
    refine Set.disjoint_left.mpr fun ξ h1 h2 ↦ ?_
    rw [Set.mem_neg, Set.mem_Icc] at h2
    linarith [h1.1, h2.1, hε₀]
  have hzero : f₁.1 - f₂.1 = 0 :=
    hbl1.eq_zero_of_disjoint isCompact_Icc isClosed_Icc.neg hdj hbl2
  exact BoundedContinuousFunction.BernsteinSpace.ext (sub_eq_zero.mp hzero)

private theorem semiconj_realPartMap (ε₀ c : ℝ) (hε₀ : 0 < ε₀) (hc : ε₀ < c) :
    Function.Semiconj (realPartMap ε₀ c hε₀ hc)
      (BoundedContinuousFunction.bernsteinShift (Set.Icc ε₀ c))
      (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)) := by
  intro f
  apply BoundedContinuousFunction.RealBernsteinSpace.ext
  ext x
  rw [BoundedContinuousFunction.realBernsteinShift_coe_apply]
  dsimp [realPartMap]
  rw [BoundedContinuousFunction.re_apply, BoundedContinuousFunction.re_apply,
    BoundedContinuousFunction.bernsteinShift_coe_apply]

/-- **Main Theorem 1 (2)** (`main.tex:410`): for any $c > 0$ and $0 \le t < 2c$, there exists a
minimal closed shift-invariant subsystem $X \subseteq \mathcal{B}([-c, c])$ whose restricted shift
has topological mean dimension $t$. -/
theorem mainTheorem1_part2 {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (ht : t < 2 * c) :
    ∃ X : Set (BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-c) c)),
      Dynamics.IsMinimalSubset
          (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)) X ∧
      ∀ hX : Dynamics.IsClosedInvariant
          (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)) X,
        Dynamics.meanDim hX.restrict = ENNReal.ofReal t := by
  let ε₀ : ℝ := (c - t / 2) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hε₀_lt : ε₀ < c := by dsimp [ε₀]; linarith
  have ht_lt : t < 2 * (c - ε₀) := by dsimp [ε₀]; linarith
  obtain ⟨X₁, hX₁_min, hX₁_mdim⟩ := mainTheorem1_part1 hε₀_lt ht0 ht_lt
  let hX₁ := hX₁_min.isClosedInvariant
  have _ : CompactSpace X₁ := isCompact_iff_compactSpace.mp hX₁.isClosed.isCompact
  let φ : X₁ → BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-c) c) :=
    fun x ↦ realPartMap ε₀ c hε₀_pos hε₀_lt x.1
  have hφ_cont : Continuous φ :=
    (continuous_realPartMap ε₀ c hε₀_pos hε₀_lt).comp continuous_subtype_val
  have hφ_inj : Function.Injective φ :=
    (injective_realPartMap ε₀ c hε₀_pos hε₀_lt).comp Subtype.coe_injective
  have hφ_semi : Function.Semiconj φ hX₁.restrict
      (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)) :=
    fun x ↦ semiconj_realPartMap ε₀ c hε₀_pos hε₀_lt x.1
  have hmin₁ : Dynamics.IsMinimalSubset hX₁.restrict Set.univ :=
    isMinimalSubset_restrict_univ
      (BoundedContinuousFunction.bernsteinShift (Set.Icc ε₀ c)).continuous hX₁_min
  refine ⟨Set.range φ, ?_, fun hX ↦ ?_⟩
  · exact isMinimalSubset_range_of_injective_equivariant
      (hX₁.continuous_restrict
        (BoundedContinuousFunction.bernsteinShift (Set.Icc ε₀ c)).continuous)
      (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)).continuous
      hφ_cont hφ_inj hφ_semi hmin₁
  · have hh : (Dynamics.homeomorphRangeOfInjectiveEquivariant hφ_cont hφ_inj).IsTopologicalConjugacy
        hX₁.restrict hX.restrict :=
      Dynamics.isTopologicalConjugacy_range_of_injective_equivariant hφ_cont hφ_inj hφ_semi
    have heq := (Dynamics.isTopologicallyConjugate_iff.mpr ⟨_, hh⟩).meanDim_eq
    exact heq.symm.trans (hX₁_mdim hX₁)

/-- **Main Theorem 1** (`main.tex:405-412`): combined statement of parts (1) and (2) for any
$a < b$ and $c > 0$. -/
theorem mainTheorem1 {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    (∀ {s : ℝ}, 0 ≤ s → s < 2 * (b - a) →
      ∃ X : Set (BoundedContinuousFunction.BernsteinSpace (Set.Icc a b)),
        Dynamics.IsMinimalSubset (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) X ∧
        ∀ hX : Dynamics.IsClosedInvariant
            (BoundedContinuousFunction.bernsteinShift (Set.Icc a b)) X,
          Dynamics.meanDim hX.restrict = ENNReal.ofReal s) ∧
    (∀ {t : ℝ}, 0 ≤ t → t < 2 * c →
      ∃ X : Set (BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-c) c)),
        Dynamics.IsMinimalSubset
            (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)) X ∧
        ∀ hX : Dynamics.IsClosedInvariant
            (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-c) c)) X,
          Dynamics.meanDim hX.restrict = ENNReal.ofReal t) :=
  ⟨fun hs0 hs ↦ mainTheorem1_part1 hab hs0 hs, fun ht0 ht ↦ mainTheorem1_part2 hc ht0 ht⟩

/-! ### 2. Main Theorem 2 (`main.tex:415-417`) -/

private def sampleToUnitCube (a : ℝ)
    (f : BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-(a / 2)) (a / 2))) :
    ℤ → Set.Icc (0 : ℝ) 1 :=
  fun n ↦ ⟨(f.1 n + 1) / 2, by
    have hn := f.apply_mem_Icc n
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩⟩

private theorem continuous_sampleToUnitCube (a : ℝ) : Continuous (sampleToUnitCube a) := by
  refine continuous_pi fun n ↦ ?_
  have hlip : LipschitzWith (2 ^ n.natAbs : ℝ≥0)
      (fun f : BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-(a / 2)) (a / 2)) ↦
        sampleToUnitCube a f n) := by
    refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, NNReal.coe_pow, NNReal.coe_ofNat]
    dsimp [sampleToUnitCube]
    have hdiff : |(f₁.1 n + 1) / 2 - (f₂.1 n + 1) / 2| =
        (1 / 2 : ℝ) * dist (BoundedContinuousFunction.ofReal f₁.1 n)
          (BoundedContinuousFunction.ofReal f₂.1 n) := by
      rw [BoundedContinuousFunction.ofReal_apply, BoundedContinuousFunction.ofReal_apply,
        Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub : (f₁.1 n + 1) / 2 - (f₂.1 n + 1) / 2 = (1 / 2 : ℝ) * (f₁.1 n - f₂.1 n) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hdiff]
    have hwin : (n : ℝ) ∈ Set.Icc (-((n.natAbs : ℝ) + 1)) ((n.natAbs : ℝ) + 1) := by
      have hle : |(n : ℝ)| ≤ (n.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      have hpair := abs_le.mp hle
      exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩
    have hbd := BoundedContinuousFunction.dist_apply_le_pow_mul_bernsteinDist
      (n := n.natAbs) (f := BoundedContinuousFunction.ofReal f₁.1)
      (g := BoundedContinuousFunction.ofReal f₂.1) hwin
    rw [← BoundedContinuousFunction.RealBernsteinSpace.dist_eq] at hbd
    calc (1 / 2 : ℝ) * dist (BoundedContinuousFunction.ofReal f₁.1 n)
          (BoundedContinuousFunction.ofReal f₂.1 n)
        ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (n.natAbs + 1) * dist f₁ f₂) :=
          mul_le_mul_of_nonneg_left hbd (by norm_num)
      _ = (2 : ℝ) ^ n.natAbs * dist f₁ f₂ := by rw [pow_succ']; ring
  exact hlip.continuous

private theorem injective_sampleToUnitCube {a : ℝ} (ha : a < 1) :
    Function.Injective (sampleToUnitCube a) := by
  intro f₁ f₂ h
  have hpt : ∀ n : ℤ, f₁.1 n = f₂.1 n := fun n ↦ by
    have hn := congrArg Subtype.val (congrFun h n)
    dsimp [sampleToUnitCube] at hn
    linarith
  let fdiff : BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-(a / 2)) (a / 2)) :=
    ⟨(1 / 2 : ℝ) • (f₁.1 - f₂.1), by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hsub : ‖f₁.1 - f₂.1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [f₁.norm_le_one, f₂.norm_le_one])
      linarith,
      (f₁.isRealBandLimitedOn.sub f₂.isRealBandLimitedOn).smul (1 / 2)⟩
  have hzero_samples : ∀ n : ℤ, fdiff.1 ((1 : ℝ) * (n : ℝ)) = 0 := fun n ↦ by
    change (1 / 2 : ℝ) * (f₁.1 (1 * (n : ℝ)) - f₂.1 (1 * (n : ℝ))) = 0
    rw [one_mul, hpt n, sub_self, mul_zero]
  have hfd0 : fdiff = 0 :=
    thm2_2_sampling (a := a / 2) (d := 1) (by norm_num) (by linarith) hzero_samples
  have hcoe : (1 / 2 : ℝ) • (f₁.1 - f₂.1) = 0 := by
    simpa [fdiff] using congrArg Subtype.val hfd0
  exact BoundedContinuousFunction.RealBernsteinSpace.ext
    (sub_eq_zero.mp (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0) |>.mp hcoe))

private theorem semiconj_sampleToUnitCube (a : ℝ) :
    Function.Semiconj (sampleToUnitCube a)
      (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-(a / 2)) (a / 2)))
      (Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) := by
  intro f
  funext n
  apply Subtype.ext
  rw [Dynamics.twoSidedShift_apply]
  dsimp [sampleToUnitCube]
  rw [BoundedContinuousFunction.realBernsteinShift_coe_apply]
  push_cast
  ring_nf

/-- **Main Theorem 2** (`main.tex:415-417`): for any $0 \le a < 1$ and $0 \le r < a$, there exists a
minimal topological dynamical system $(X, T)$ of mean dimension $r$ embedding dynamically into both
$(\mathcal{B}([-a/2, a/2]), \sigma)$ and $([0, 1]^{\mathbb{Z}}, \sigma)$. Here the embedding into
$[0, 1]^{\mathbb{Z}}$ uses the affine rescaling $f \mapsto ((f(n) + 1) / 2)_{n \in \mathbb{Z}}$ to
guarantee codomain values in $[0, 1]$. -/
theorem mainTheorem2 {a r : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (hr0 : 0 ≤ r) (hra : r < a) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X ≃ₜ X),
      Dynamics.IsMinimalSubset T Set.univ ∧
      Dynamics.meanDim T = ENNReal.ofReal r ∧
      Dynamics.DynamicalEmbedsIn T
        (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-(a / 2)) (a / 2))) ∧
      Dynamics.DynamicalEmbedsIn T (Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) := by
  have ha_pos : 0 < a := lt_of_le_of_lt hr0 hra
  have hc_pos : 0 < a / 2 := by linarith
  have hr_lt : r < 2 * (a / 2) := by linarith
  obtain ⟨X₁, hX₁_min, hX₁_mdim⟩ := mainTheorem1_part2 hc_pos hr0 hr_lt
  let hX₁ := hX₁_min.isClosedInvariant
  have _ : CompactSpace X₁ := isCompact_iff_compactSpace.mp hX₁.isClosed.isCompact
  have hshift_cont :
      Continuous (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-(a / 2)) (a / 2))) :=
    (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-(a / 2)) (a / 2))).continuous
  have him :
      BoundedContinuousFunction.realBernsteinShift (Set.Icc (-(a / 2)) (a / 2)) '' X₁ = X₁ :=
    hX₁_min.image_eq_of_isCompact hshift_cont hX₁.isClosed.isCompact
  have hbij : Function.Bijective hX₁.restrict := by
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · exact (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-(a / 2)) (a / 2))).injective
        (congrArg Subtype.val h)
    · rw [← him] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let T : X₁ ≃ₜ X₁ :=
    (hX₁.continuous_restrict hshift_cont).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have hT_eq : (T : X₁ → X₁) = hX₁.restrict := rfl
  refine ⟨X₁, inferInstance, inferInstance, T, ?_, ?_, ?_, ?_⟩
  · exact hT_eq ▸ isMinimalSubset_restrict_univ hshift_cont hX₁_min
  · exact hT_eq ▸ hX₁_mdim hX₁
  · exact ⟨X₁, hX₁, ⟨Homeomorph.refl X₁, fun _ ↦ rfl⟩⟩
  · refine Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant
      ((continuous_sampleToUnitCube a).comp continuous_subtype_val)
      ((injective_sampleToUnitCube ha.2).comp Subtype.coe_injective)
      (fun x ↦ ?_)
    exact semiconj_sampleToUnitCube a x.1

/-! ### 3. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity of `mainTheorem1_part1` at $(a, b, s) = (0, 1, 1)$. -/
theorem nonvacuity_mainTheorem1_part1 :
    ∃ X : Set (BoundedContinuousFunction.BernsteinSpace (Set.Icc (0 : ℝ) 1)),
      Dynamics.IsMinimalSubset (BoundedContinuousFunction.bernsteinShift (Set.Icc (0 : ℝ) 1)) X ∧
      ∀ hX : Dynamics.IsClosedInvariant
          (BoundedContinuousFunction.bernsteinShift (Set.Icc (0 : ℝ) 1)) X,
        Dynamics.meanDim hX.restrict = ENNReal.ofReal 1 :=
  mainTheorem1_part1 (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuity of `mainTheorem1_part2` at $(c, t) = (1, 1)$. -/
theorem nonvacuity_mainTheorem1_part2 :
    ∃ X : Set (BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-1 : ℝ) 1)),
      Dynamics.IsMinimalSubset
          (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-1 : ℝ) 1)) X ∧
      ∀ hX : Dynamics.IsClosedInvariant
          (BoundedContinuousFunction.realBernsteinShift (Set.Icc (-1 : ℝ) 1)) X,
        Dynamics.meanDim hX.restrict = ENNReal.ofReal 1 :=
  mainTheorem1_part2 (by norm_num) (by norm_num) (by norm_num)

/-- Joint non-vacuity of `mainTheorem2` at $(a, r) = (1/2, 1/4)$. -/
theorem nonvacuity_mainTheorem2 :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X ≃ₜ X),
      Dynamics.IsMinimalSubset T Set.univ ∧
      Dynamics.meanDim T = ENNReal.ofReal (1 / 4) ∧
      Dynamics.DynamicalEmbedsIn T
        (BoundedContinuousFunction.realBernsteinShift
          (Set.Icc (-((1 / 2 : ℝ) / 2)) ((1 / 2 : ℝ) / 2))) ∧
      Dynamics.DynamicalEmbedsIn T (Dynamics.twoSidedShift (Set.Icc (0 : ℝ) 1)) :=
  mainTheorem2 ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

/-- Counterexample for `main.tex:512`: for $a = 0$, $b = 1 / 2$, and $s = 1 / 2$, the standing
hypotheses $a < b$ and $0 < s < 2(b - a)$ hold (and `SignalParams 0 (1/2) (1/2)` exists), yet no
positive $p, q \in \mathbb{N}$ and $\varepsilon_0 > 0$ satisfy $q / p + \varepsilon_0 + 1 < b - a$.
-/
theorem erratum_param_overshoot :
    (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 * (1 / 2 - 0) ∧
      Nonempty (SignalParams 0 (1 / 2) (1 / 2)) ∧
      ¬ ∃ (p q : ℕ) (ε₀ : ℝ), 0 < p ∧ 0 < q ∧ 0 < ε₀ ∧
        (q : ℝ) / (p : ℝ) + ε₀ + 1 < (1 / 2 : ℝ) - 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    exists_signalParams (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rintro ⟨p, q, ε₀, hp, hq, hε₀, hlt⟩
  have hqp : 0 < (q : ℝ) / (p : ℝ) :=
    div_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hp)
  linarith

/-- Counterexample for `main.tex:666, 740`: for $a = 1$, $\varepsilon_0 = 1/2$, and
$c = 9/8 \in (a, a + \varepsilon_0 / 2)$, the function $x \mapsto e^{-2\pi i c x}$ fails to be
band-limited on $[a, a + \varepsilon_0 / 2] = [1, 5/4]$ (having distributional Fourier support at
$\{-9/8\}$), whereas $x \mapsto e^{+2\pi i c x}$ lies in $\mathcal{B}^{\mathbb{C}}([1, 5/4])$. -/
theorem erratum_carrier_sign :
    (1 : ℝ) < 9 / 8 ∧ (9 / 8 : ℝ) < 1 + (1 / 2 : ℝ) / 2 ∧
      ¬ (BoundedContinuousFunction.expModulate (-(9 / 8)) 0).IsBandLimitedOn
          (Set.Icc (1 : ℝ) (1 + (1 / 2 : ℝ) / 2)) ∧
      (BoundedContinuousFunction.expModulate (9 / 8) 0).IsBandLimitedOn
          (Set.Icc (1 : ℝ) (1 + (1 / 2 : ℝ) / 2)) := by
  refine ⟨by norm_num, by norm_num, fun hbl ↦ ?_,
    BoundedContinuousFunction.isBandLimitedOn_expModulate (by norm_num) 0⟩
  have hbl_neg : (BoundedContinuousFunction.expModulate (-(9 / 8)) 0).IsBandLimitedOn
      ({-(9 / 8)} : Set ℝ) :=
    BoundedContinuousFunction.isBandLimitedOn_expModulate rfl 0
  have hdj : Disjoint ({-(9 / 8)} : Set ℝ) (Set.Icc (1 : ℝ) (1 + (1 / 2 : ℝ) / 2)) := by
    rw [Set.disjoint_singleton_left, Set.mem_Icc]
    intro h
    linarith [h.1]
  have hzero : BoundedContinuousFunction.expModulate (-(9 / 8)) 0 = 0 :=
    hbl_neg.eq_zero_of_disjoint isCompact_singleton isClosed_Icc hdj hbl
  have hnorm := BoundedContinuousFunction.norm_expModulate (-(9 / 8)) 0
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-- Counterexample for `main.tex:894`: for $a = 1 / 2$, the restriction map
$f \mapsto (f(n))_{n \in \mathbb{Z}}$ does not map $\mathcal{B}([-a/2, a/2])$ into
$[0, 1]^{\mathbb{Z}}$, witnessed by the constant function $-1 \in \mathcal{B}([-1/4, 1/4])$ whose
value at $n = 0$ is $-1 \notin [0, 1]$. -/
theorem erratum_unit_range :
    ∃ f : BoundedContinuousFunction.RealBernsteinSpace
        (Set.Icc (-((1 / 2 : ℝ) / 2)) ((1 / 2 : ℝ) / 2)),
      f.1 0 ∉ Set.Icc (0 : ℝ) 1 := by
  have hbl_one : (BoundedContinuousFunction.expModulate 0 0).IsBandLimitedOn
      (Set.Icc (-((1 / 2 : ℝ) / 2)) ((1 / 2 : ℝ) / 2)) :=
    BoundedContinuousFunction.isBandLimitedOn_expModulate (by constructor <;> norm_num) 0
  let f : BoundedContinuousFunction.RealBernsteinSpace
      (Set.Icc (-((1 / 2 : ℝ) / 2)) ((1 / 2 : ℝ) / 2)) :=
    ⟨-(BoundedContinuousFunction.expModulate 0 0).re,
      by
        rw [norm_neg]
        exact (BoundedContinuousFunction.norm_re_le _).trans
          (BoundedContinuousFunction.norm_expModulate_le_one 0 0),
      (hbl_one.re_isRealBandLimitedOn (by norm_num) le_rfl).neg⟩
  refine ⟨f, ?_⟩
  have h0 : f.1 0 = -1 := by
    dsimp [f]
    rw [FunLike.coe_neg, Pi.neg_apply, BoundedContinuousFunction.re_apply,
      BoundedContinuousFunction.expModulate_apply]
    simp
  rw [h0, Set.mem_Icc]
  intro h
  linarith [h.1]

end Papers.arxiv_2204_03902
