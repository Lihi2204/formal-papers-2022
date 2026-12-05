module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Alexeev and A. A. Khartov,
   "A criterion and a Cramér–Wold device for quasi-infinite divisibility for discrete
   multivariate probability laws", arXiv:2210.12313, https://arxiv.org/abs/2210.12313
   (Electronic Journal of Probability, 2023; DOI: 10.1214/23-ejp1032). Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.AlmostPeriodic.BohrWiener
public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisible

import PaperLib.Analysis.Fourier.AlmostPeriodic.TorusWiener

/-!
# Discrete Multivariate Probability Laws, Cramér–Wold Projections, and Discrete Lévy Exponents

Measure-theoretic and Fourier-analytic foundations for discrete multivariate probability laws on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), formalizing the discrete-law setup, $\mathbb{Z}^d$
lattice specialization, one-dimensional Cramér–Wold projection bridges, and signed
compound-Poisson Lévy representation equivalences from Alexeev and Khartov (`arXiv:2210.12313`).

## Main declarations

* `Papers.arxiv_2210_12313.IsDiscreteProbabilityMeasure`,
  `Papers.arxiv_2210_12313.atomSupport`,
  `Papers.arxiv_2210_12313.atomLpOne`,
  `Papers.arxiv_2210_12313.apFourierEval_atomLpOne`.
* `Papers.arxiv_2210_12313.multivariateCdf`, `Papers.arxiv_2210_12313.discreteLaw`,
  `Papers.arxiv_2210_12313.isDiscreteProbabilityMeasure_discreteLaw`,
  `Papers.arxiv_2210_12313.multivariateCdf_discreteLaw`,
  `Papers.arxiv_2210_12313.charFun_discreteLaw`,
  `Papers.arxiv_2210_12313.atomSupport_discreteLaw`.
* `Papers.arxiv_2210_12313.isDiscreteProbabilityMeasure_of_compl_range_intVec_null`,
  `Papers.arxiv_2210_12313.atomSupport_subset_range_intVec`,
  `Papers.arxiv_2210_12313.charFun_add_two_pi_smul_intVec`,
  `Papers.arxiv_2210_12313.forall_charFun_ne_zero_iff_pos_iInf_norm`.
* `Papers.arxiv_2210_12313.euclidOneToReal`, `Papers.arxiv_2210_12313.realToEuclidOne`,
  `Papers.arxiv_2210_12313.projLawEuclidOne`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_projLawEuclidOne_iff`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_projLawEuclidOne_iff`,
  `Papers.arxiv_2210_12313.isDiscreteProbabilityMeasure_projLawEuclidOne`,
  `Papers.arxiv_2210_12313.charFun_projLawEuclidOne`.
* `Papers.arxiv_2210_12313.im_eq_zero_of_charFun_eq_exp_tsum`,
  `Papers.arxiv_2210_12313.ofReal_re_eq_of_charFun_eq_exp_tsum`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_of_charFun_eq_exp_tsum`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum`.

## Source correspondence

* `main.tex` (`arXiv:2210.12313`):
  * Section 1 (`\label{th_QIZ}`, `\eqref{th_QIZ_repr}`) and Section 2 (line 182):
    `isDiscreteProbabilityMeasure_of_compl_range_intVec_null`, `atomSupport_subset_range_intVec`,
    `charFun_add_two_pi_smul_intVec`, `forall_charFun_ne_zero_iff_pos_iInf_norm`.
  * Section 2 (`\eqref{main_rep}`, `\eqref{ch_fun}`, lines 150–157):
    `IsDiscreteProbabilityMeasure`, `atomSupport`, `atomLpOne`, `multivariateCdf`, `discreteLaw`,
    `isDiscreteProbabilityMeasure_discreteLaw`, `multivariateCdf_discreteLaw`,
    `charFun_discreteLaw`, `atomSupport_discreteLaw`.
  * Section 2 (`\eqref{discr_Levy}`, lines 173–181) and Section 4 (`\label{th_Repr}`, lines
    496–518, 633–642):
    `euclidOneToReal`, `realToEuclidOne`, `projLawEuclidOne`,
    `im_eq_zero_of_charFun_eq_exp_tsum`, `isQuasiInfinitelyDivisible_of_charFun_eq_exp_tsum`,
    `isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open DiscreteConvolution Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2210_12313

/-! ### 1. Discrete multivariate probability measures, atom supports, and Wiener–Bohr bridge -/

section DiscreteMeasure
variable {d : ℕ}

private lemma cexp_inner_mul_I_eq (x t : EuclideanSpace ℝ (Fin d)) :
    Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I) = Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ)) := by
  rw [real_inner_comm, mul_comm]

private lemma summable_norm_ofReal_of_nonneg {ι : Type*} {q : ι → ℝ}
    (hq_nn : ∀ i : ι, 0 ≤ q i) (hq : Summable q) : Summable fun i : ι ↦ ‖(q i : ℂ)‖ := by
  have heq : (fun i : ι ↦ ‖(q i : ℂ)‖) = q :=
    funext fun i ↦ (Complex.norm_real _).trans (Real.norm_of_nonneg (hq_nn i))
  rwa [heq]

/-- A Borel measure $\mu$ on $\mathbb{R}^d$ is a *discrete probability measure* if it is a
probability measure concentrated on a countable subset of $\mathbb{R}^d$. -/
def IsDiscreteProbabilityMeasure (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ S : Set (EuclideanSpace ℝ (Fin d)), S.Countable ∧ μ Sᶜ = 0

/-- Defining equivalence for `ProbabilityTheory.IsDiscreteProbabilityMeasure`. -/
theorem isDiscreteProbabilityMeasure_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsDiscreteProbabilityMeasure μ ↔
      IsProbabilityMeasure μ ∧ ∃ S : Set (EuclideanSpace ℝ (Fin d)), S.Countable ∧ μ Sᶜ = 0 :=
  Iff.rfl

@[simp, grind =] theorem isDiscreteProbabilityMeasure_iff
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsDiscreteProbabilityMeasure μ ↔
      IsProbabilityMeasure μ ∧ ∃ S : Set (EuclideanSpace ℝ (Fin d)), S.Countable ∧ μ Sᶜ = 0 :=
  Iff.rfl

/-- Every discrete probability measure is a probability measure. -/
theorem IsDiscreteProbabilityMeasure.isProbabilityMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsProbabilityMeasure μ := hμ.1

/-- The set $\{x \in \mathbb{R}^d \mid \mu(\{x\}) \ne 0\}$ of atoms of $\mu$. -/
def atomSupport (μ : Measure (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | μ {x} ≠ 0}

/-- Defining equation for `ProbabilityTheory.atomSupport`. -/
theorem atomSupport_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    atomSupport μ = {x | μ {x} ≠ 0} := rfl

@[simp, grind =] theorem mem_atomSupport_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ atomSupport μ ↔ μ {x} ≠ 0 := Iff.rfl

private lemma atomSupport_subset_of_compl_null {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : μ Sᶜ = 0) : atomSupport μ ⊆ S := by
  intro x hx; by_contra hxS
  exact mem_atomSupport_iff.mp hx (measure_mono_null (Set.singleton_subset_iff.mpr hxS) hS)

/-- The atom support of a discrete probability measure on $\mathbb{R}^d$ is countable. -/
theorem countable_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) : (atomSupport μ).Countable :=
  let ⟨_, hSc, hS⟩ := hμ.2; hSc.mono (atomSupport_subset_of_compl_null hS)

/-- A discrete probability measure puts zero mass outside its atom support. -/
theorem compl_atomSupport_null {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) : μ (atomSupport μ)ᶜ = 0 := by
  obtain ⟨S, hSc, hS⟩ := hμ.2
  have hsub : (atomSupport μ)ᶜ ⊆ Sᶜ ∪ (S \ atomSupport μ) := fun x hx ↦
    (Classical.em (x ∈ S)).elim (fun hxS ↦ Or.inr ⟨hxS, hx⟩) Or.inl
  have hdiff_null : μ (S \ atomSupport μ) = 0 := by
    rw [← Set.biUnion_of_singleton (S \ atomSupport μ),
      MeasureTheory.measure_biUnion_null_iff (hSc.mono Set.sdiff_subset)]
    exact fun _ hx ↦ not_not.mp hx.2
  exact measure_mono_null hsub (measure_union_null hS hdiff_null)

/-- The atom support of any discrete probability measure on $\mathbb{R}^d$ is nonempty. -/
theorem nonempty_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) : (atomSupport μ).Nonempty := by
  have := hμ.isProbabilityMeasure; by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have huniv : μ Set.univ = 0 := by
    rw [← Set.compl_empty, ← hempty]; exact compl_atomSupport_null hμ
  exact zero_ne_one (huniv.symm.trans measure_univ)

/-- Atomic decomposition of a discrete probability measure $\mu$ over `atomSupport μ`. -/
theorem measure_eq_sum_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) :
    μ = Measure.sum (fun x : atomSupport μ ↦ μ {x.1} • Measure.dirac x.1) := by
  have hAc : (atomSupport μ).Countable := countable_atomSupport hμ
  have : Countable (atomSupport μ) := hAc.to_subtype
  have hAm : MeasurableSet (atomSupport μ) := hAc.measurableSet
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.sum_apply _ hB]
  have hsplit : μ B = μ (B ∩ atomSupport μ) := by
    conv_lhs => rw [← Set.inter_union_compl B (atomSupport μ)]
    rw [measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        disjoint_compl_right) (hB.inter hAm.compl),
      measure_mono_null Set.inter_subset_right (compl_atomSupport_null hμ), add_zero]
  have hiUnion : B ∩ atomSupport μ = ⋃ x : atomSupport μ, B ∩ {x.1} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨hzB, hzA⟩ ↦ ⟨⟨z, hzA⟩, hzB, rfl⟩, fun ⟨x, hzB, hzx⟩ ↦ ⟨hzB, hzx ▸ x.2⟩⟩
  have hdisj : Pairwise fun x y : atomSupport μ ↦ Disjoint (B ∩ {x.1}) (B ∩ {y.1}) :=
    fun x y hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ hxy <| Subtype.ext <|
      (Set.mem_singleton_iff.mp hzx.2).symm.trans (Set.mem_singleton_iff.mp hzy.2)
  rw [hsplit, hiUnion, measure_iUnion hdisj (fun x ↦ hB.inter (measurableSet_singleton x.1))]
  refine tsum_congr fun x ↦ ?_
  by_cases hxB : x.1 ∈ B
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxB), smul_apply,
      Measure.dirac_apply' _ hB, Set.indicator_of_mem hxB, Pi.one_apply, smul_eq_mul, mul_one]
  · have heq : B ∩ {x.1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hxB ((Set.mem_singleton_iff.mp hz.2) ▸ hz.1)
    rw [heq, measure_empty, smul_apply, Measure.dirac_apply' _ hB,
      Set.indicator_of_notMem hxB, smul_eq_mul, mul_zero]

/-- Every point in `atomSupport μ` has strictly positive real mass `0 < μ.real {x}`. -/
theorem pos_measureReal_of_mem_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ atomSupport μ) : 0 < μ.real {x} := by
  have := hμ.isProbabilityMeasure
  exact ENNReal.toReal_pos (mem_atomSupport_iff.mp hx) (measure_ne_top μ {x})

/-- The real atom weights `x ↦ μ.real {x.1}` over `atomSupport μ` sum unconditionally to `1`. -/
theorem hasSum_measureReal_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) : HasSum (fun x : atomSupport μ ↦ μ.real {x.1}) 1 := by
  have := hμ.isProbabilityMeasure
  have htsum_enn : (∑' x : atomSupport μ, μ {x.1}) = 1 := by
    have hu := congrArg (· Set.univ) (measure_eq_sum_atomSupport hμ)
    rw [measure_univ, Measure.sum_apply _ MeasurableSet.univ] at hu
    simpa only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one] using hu.symm
  have hsum_le : ∀ F : Finset (atomSupport μ), ∑ x ∈ F, μ.real {x.1} ≤ 1 := fun F ↦ by
    have hdisj : (F : Set (atomSupport μ)).PairwiseDisjoint
        (fun x : atomSupport μ ↦ ({x.1} : Set (EuclideanSpace ℝ (Fin d)))) :=
      fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
    have hle_enn : ∑ x ∈ F, μ {x.1} ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x.1)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top hle_enn
    rwa [ENNReal.toReal_one, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x.1})] at hto
  have hsumm : Summable (fun x : atomSupport μ ↦ μ.real {x.1}) :=
    summable_of_sum_le (fun _ ↦ measureReal_nonneg) hsum_le
  have htsum_real : (∑' x : atomSupport μ, μ.real {x.1}) = 1 := by
    have hof := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm
    have hpt : (fun x : atomSupport μ ↦ ENNReal.ofReal (μ.real {x.1})) =
        fun x : atomSupport μ ↦ μ {x.1} := funext fun x ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [hpt, htsum_enn] at hof
    have hto := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg), ENNReal.toReal_one] at hto
  exact htsum_real ▸ hsumm.hasSum

/-- The real atom weights `x ↦ μ.real {x.1}` over `atomSupport μ` are summable. -/
theorem summable_measureReal_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) : Summable (fun x : atomSupport μ ↦ μ.real {x.1}) :=
  (hasSum_measureReal_atomSupport hμ).summable

/-- The complex norms `x ↦ ‖(μ.real {x.1} : ℂ)‖` over `atomSupport μ` are summable. -/
theorem summable_norm_measureReal_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) :
    Summable fun x : atomSupport μ ↦ ‖(μ.real {x.1} : ℂ)‖ :=
  summable_norm_ofReal_of_nonneg (fun _ ↦ measureReal_nonneg) (summable_measureReal_atomSupport hμ)

/-- Characteristic function of a discrete probability measure expanded over `atomSupport μ`. -/
theorem charFun_eq_tsum_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun μ t =
      ∑' x : atomSupport μ, (μ.real {x.1} : ℂ) * Complex.exp (Complex.I * (⟪t, x.1⟫_ℝ : ℂ)) := by
  have := hμ.isProbabilityMeasure
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun z ↦ Complex.exp ((⟪z, t⟫_ℝ : ℂ) * Complex.I)
  have hg : Integrable g μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by simp [g, Complex.norm_exp_ofReal_mul_I])
  have hg' : Integrable g (Measure.sum fun x : atomSupport μ ↦ μ {x.1} • Measure.dirac x.1) := by
    rwa [← measure_eq_sum_atomSupport hμ]
  rw [MeasureTheory.charFun_apply,
    congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ ∫ z, g z ∂m)
      (measure_eq_sum_atomSupport hμ), integral_sum_measure hg']
  refine tsum_congr fun x ↦ ?_
  rw [integral_smul_measure, integral_dirac, Complex.real_smul, measureReal_def]
  exact congrArg _ (cexp_inner_mul_I_eq x.1 t)

/-- Embedding of a discrete probability measure $\mu$ on $\mathbb{R}^d$ into
`DiscreteConvolution.AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))`. -/
def atomLpOne {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    DiscreteConvolution.AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) :=
  DiscreteConvolution.ofCountableSummable (countable_atomSupport hμ)
    (fun x : atomSupport μ ↦ (μ.real {x.1} : ℂ)) (summable_norm_measureReal_atomSupport hμ)

/-- Defining equation for `ProbabilityTheory.atomLpOne`. -/
theorem atomLpOne_def {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) :
    atomLpOne hμ = DiscreteConvolution.ofCountableSummable (countable_atomSupport hμ)
      (fun x : atomSupport μ ↦ (μ.real {x.1} : ℂ)) (summable_norm_measureReal_atomSupport hμ) := rfl

@[simp, grind =] theorem ofConv_atomLpOne_apply {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) (y : EuclideanSpace ℝ (Fin d)) :
    (atomLpOne hμ).ofConv y = (μ.real {y} : ℂ) := by
  rw [atomLpOne_def]
  by_cases hy : y ∈ atomSupport μ
  · exact DiscreteConvolution.ofConv_ofCountableSummable_mem _ _ _ hy
  · rw [DiscreteConvolution.ofConv_ofCountableSummable_notMem _ _ _ hy]
    simp [measureReal_def, not_not.mp (mt mem_atomSupport_iff.mpr hy)]

@[simp, grind =] theorem apFourierEval_atomLpOne {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) (t : EuclideanSpace ℝ (Fin d)) :
    DiscreteConvolution.apFourierEval (atomLpOne hμ) t = charFun μ t := by
  rw [atomLpOne_def, DiscreteConvolution.apFourierEval_ofCountableSummable,
    charFun_eq_tsum_atomSupport hμ t]

/-- The $\ell^1$ support of `(atomLpOne hμ).ofConv` equals `atomSupport μ`. -/
theorem support_ofConv_atomLpOne {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) :
    Function.support (atomLpOne hμ).ofConv = atomSupport μ := by
  ext y; rw [Function.mem_support, ofConv_atomLpOne_apply, Complex.ofReal_ne_zero]
  exact ⟨fun hne ↦ mem_atomSupport_iff.mpr fun h0 ↦ hne (by simp [measureReal_def, h0]),
    fun hy ↦ (pos_measureReal_of_mem_atomSupport hμ hy).ne'⟩

/-- The complex atom coefficients of `atomLpOne hμ` over `atomSupport μ` sum to `1`. -/
theorem tsum_ofConv_atomLpOne {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) :
    (∑' y : atomSupport μ, (atomLpOne hμ).ofConv y.1) = 1 := by
  simp_rw [ofConv_atomLpOne_apply]
  rw [← Complex.ofReal_tsum, (hasSum_measureReal_atomSupport hμ).tsum_eq, Complex.ofReal_one]

/-- The $\ell^1$ norm of `atomLpOne hμ` equals `1`. -/
theorem norm_atomLpOne {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) : ‖atomLpOne hμ‖ = 1 := by
  rw [atomLpOne_def, DiscreteConvolution.norm_ofCountableSummable]
  have heq : (fun y : atomSupport μ ↦ ‖(μ.real {y.1} : ℂ)‖) =
      fun y : atomSupport μ ↦ μ.real {y.1} :=
    funext fun _ ↦ (Complex.norm_real _).trans (Real.norm_of_nonneg measureReal_nonneg)
  rw [heq]; exact (hasSum_measureReal_atomSupport hμ).tsum_eq

/-- The sum of norms `∑' y : atomSupport μ, ‖(μ.real {y.1} : ℂ)‖` is strictly positive. -/
theorem pos_tsum_norm_measureReal_atomSupport {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsDiscreteProbabilityMeasure μ) :
    0 < ∑' y : atomSupport μ, ‖(μ.real {y.1} : ℂ)‖ := by
  have h1 := (DiscreteConvolution.norm_ofCountableSummable (countable_atomSupport hμ)
    (fun x : atomSupport μ ↦ (μ.real {x.1} : ℂ))
    (summable_norm_measureReal_atomSupport hμ)).symm.trans (norm_atomLpOne hμ)
  rw [h1]; exact zero_lt_one

end DiscreteMeasure

/-! ### 2. Sequence-indexed discrete laws, multivariate CDFs, and $\mathbb{Z}^d$ lattice laws -/

section SequenceDiscreteLaw
variable {d : ℕ}

/-- The multivariate cumulative distribution function
$F_\mu(x) = \mu\bigl((-\infty, x_1] \times \cdots \times (-\infty, x_d]\bigr)$ on $\mathbb{R}^d$. -/
def multivariateCdf (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  μ.real {y | ∀ j : Fin d, y j ≤ x j}

/-- Defining equation for `ProbabilityTheory.multivariateCdf`. -/
theorem multivariateCdf_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateCdf μ x = μ.real {y | ∀ j : Fin d, y j ≤ x j} := rfl

@[simp, grind =] theorem multivariateCdf_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateCdf μ x = μ.real {y | ∀ j : Fin d, y j ≤ x j} := rfl

/-- The discrete measure $\sum_{k \in \mathbb{N}} \mathrm{ofReal}(p_k)\,\delta_{x_k}$ on
$\mathbb{R}^d$ associated with points $x : \mathbb{N} \to \mathbb{R}^d$ and weights $p$. -/
def discreteLaw (x : ℕ → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p k) • Measure.dirac (x k)

/-- Defining equation for `ProbabilityTheory.discreteLaw`. -/
theorem discreteLaw_def (x : ℕ → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℝ) :
    discreteLaw x p = Measure.sum fun k : ℕ ↦ ENNReal.ofReal (p k) • Measure.dirac (x k) := rfl

private lemma compl_range_discreteLaw_null (x : ℕ → EuclideanSpace ℝ (Fin d)) (p : ℕ → ℝ) :
    discreteLaw x p (Set.range x)ᶜ = 0 := by
  rw [discreteLaw_def, Measure.sum_apply _ (Set.countable_range x).measurableSet.compl]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  have hnot : x k ∉ (Set.range x)ᶜ := Set.notMem_compl_iff.mpr (Set.mem_range_self k)
  rw [smul_apply, Measure.dirac_apply' _ (Set.countable_range x).measurableSet.compl,
    Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]

/-- For an injective sequence `x`, `discreteLaw x p {x k} = ENNReal.ofReal (p k)`. -/
theorem discreteLaw_singleton {x : ℕ → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (p : ℕ → ℝ) (k : ℕ) : discreteLaw x p {x k} = ENNReal.ofReal (p k) := by
  rw [discreteLaw_def, Measure.sum_apply _ (measurableSet_singleton (x k)), tsum_eq_single k]
  · simp
  · intro m hm
    have hne : x m ∉ ({x k} : Set (EuclideanSpace ℝ (Fin d))) :=
      fun hmem ↦ hm (hx (Set.mem_singleton_iff.mp hmem))
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (x k)),
      Set.indicator_of_notMem hne, smul_eq_mul, mul_zero]

/-- For injective `x` and nonnegative `p`, `(discreteLaw x p).real {x k} = p k`. -/
theorem measureReal_discreteLaw_singleton {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : Function.Injective x) {p : ℕ → ℝ} (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (k : ℕ) :
    (discreteLaw x p).real {x k} = p k := by
  rw [measureReal_def, discreteLaw_singleton hx p k, ENNReal.toReal_ofReal (hp_nonneg k)]

/-- For distinct points `x` and nonnegative weights `p` summing to `1`, `discreteLaw x p` is a
discrete probability measure on $\mathbb{R}^d$. -/
theorem isDiscreteProbabilityMeasure_discreteLaw {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1) :
    IsDiscreteProbabilityMeasure (discreteLaw x p) := by
  have hrange_eq : Set.range x = ⋃ k : ℕ, {x k} := by ext z; simp [eq_comm]
  have hdisj : Pairwise fun k m : ℕ ↦ Disjoint ({x k} : Set (EuclideanSpace ℝ (Fin d))) {x m} :=
    fun _ _ hkm ↦ Set.disjoint_singleton.mpr (hx.ne hkm)
  have hrange_mass : discreteLaw x p (Set.range x) = 1 := by
    rw [hrange_eq, measure_iUnion hdisj (fun k ↦ measurableSet_singleton (x k))]
    simp_rw [discreteLaw_singleton hx p]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_sum.summable, hp_sum.tsum_eq,
      ENNReal.ofReal_one]
  have huniv : discreteLaw x p Set.univ = 1 := by
    rw [← measure_add_measure_compl (μ := discreteLaw x p) (Set.countable_range x).measurableSet,
      hrange_mass, compl_range_discreteLaw_null, add_zero]
  exact ⟨⟨huniv⟩, Set.range x, Set.countable_range x, compl_range_discreteLaw_null x p⟩

/-- Atom support of `discreteLaw x p` for distinct points `x` and nonnegative weights `p` summing
to `1`. -/
theorem atomSupport_discreteLaw {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1) :
    atomSupport (discreteLaw x p) = {z | ∃ k : ℕ, z = x k ∧ 0 < p k} := by
  have hdisc := isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum
  ext z; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := atomSupport_subset_of_compl_null (compl_range_discreteLaw_null x p) hz
    exact ⟨k, rfl, measureReal_discreteLaw_singleton hx hp_nonneg k ▸
      pos_measureReal_of_mem_atomSupport hdisc hz⟩
  · rintro ⟨k, rfl, hpk⟩
    rw [mem_atomSupport_iff, discreteLaw_singleton hx p k]; exact (ENNReal.ofReal_pos.mpr hpk).ne'

/-- Explicit series formula for the multivariate CDF of `discreteLaw x p` at `y`. -/
theorem multivariateCdf_discreteLaw {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    multivariateCdf (discreteLaw x p) y =
      ∑' k : {k : ℕ // ∀ j : Fin d, x k j ≤ y j}, p k.1 := by
  have := (isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum).isProbabilityMeasure
  let Box : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ j : Fin d, z j ≤ y j}
  have hBox_meas : MeasurableSet Box := by
    have hBox_eq : Box =
        ⋂ j : Fin d, (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) ⁻¹' Set.Iic (y j) := by
      ext z; simp [Box]
    rw [hBox_eq]
    exact MeasurableSet.iInter fun j ↦
      isClosed_Iic.measurableSet.preimage (PiLp.continuous_apply 2 _ j).measurable
  have hBox_inter : discreteLaw x p Box = discreteLaw x p (Box ∩ Set.range x) := by
    conv_lhs => rw [← Set.inter_union_compl Box (Set.range x)]
    rw [measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        disjoint_compl_right) (hBox_meas.inter (Set.countable_range x).measurableSet.compl),
      measure_mono_null Set.inter_subset_right (compl_range_discreteLaw_null x p), add_zero]
  have hiUnion : Box ∩ Set.range x =
      ⋃ k : {k : ℕ // ∀ j : Fin d, x k j ≤ y j}, {x k.1} := by
    ext z; simp only [Box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range, Set.mem_iUnion,
      Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨hzy, k, hkx⟩ ↦ ⟨k, hkx ▸ hzy, hkx.symm⟩,
      fun ⟨k, hk, hzx⟩ ↦ ⟨hzx ▸ hk, k, hzx.symm⟩⟩
  have hdisj : Pairwise fun u v : {k : ℕ // ∀ j : Fin d, x k j ≤ y j} ↦
      Disjoint ({x u.1} : Set (EuclideanSpace ℝ (Fin d))) {x v.1} :=
    fun _ _ huv ↦ Set.disjoint_singleton.mpr (hx.ne (Subtype.coe_ne_coe.mpr huv))
  rw [multivariateCdf_def, measureReal_def]
  change (discreteLaw x p Box).toReal = _
  rw [hBox_inter, hiUnion, measure_iUnion hdisj (fun k ↦ measurableSet_singleton (x k.1))]
  simp_rw [discreteLaw_singleton hx p]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (f := fun k : {k : ℕ // ∀ j : Fin d, x k j ≤ y j} ↦ p k.1)
      (fun k ↦ hp_nonneg k.1) (hp_sum.summable.subtype _)]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ hp_nonneg k.1)

/-- Explicit series formula for the characteristic function of `discreteLaw x p` at `t`. -/
theorem charFun_discreteLaw {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1)
    (t : EuclideanSpace ℝ (Fin d)) :
    charFun (discreteLaw x p) t =
      ∑' k : ℕ, (p k : ℂ) * Complex.exp (Complex.I * (⟪t, x k⟫_ℝ : ℂ)) := by
  have hdisc := isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum
  rw [charFun_eq_tsum_atomSupport hdisc t]
  let PosSet : Set ℕ := {k : ℕ | 0 < p k}
  have hmem_atom : ∀ z : atomSupport (discreteLaw x p), ∃ k : ℕ, z.1 = x k ∧ 0 < p k := fun z ↦
    show z.1 ∈ {w | ∃ k : ℕ, w = x k ∧ 0 < p k} from
      atomSupport_discreteLaw hx hp_nonneg hp_sum ▸ z.2
  let e : PosSet ≃ atomSupport (discreteLaw x p) :=
    { toFun k := ⟨x k.1, by
        rw [atomSupport_discreteLaw hx hp_nonneg hp_sum]; exact ⟨k.1, rfl, k.2⟩⟩
      invFun z := ⟨(hmem_atom z).choose, (hmem_atom z).choose_spec.2⟩
      left_inv k := Subtype.ext (hx (hmem_atom ⟨x k.1, _⟩).choose_spec.1.symm)
      right_inv z := Subtype.ext (hmem_atom z).choose_spec.1.symm }
  rw [← e.tsum_eq]
  have hterm : (fun k : PosSet ↦
        ((discreteLaw x p).real {(e k).1} : ℂ) *
          Complex.exp (Complex.I * (⟪t, (e k).1⟫_ℝ : ℂ))) =
      fun k : PosSet ↦ (p k.1 : ℂ) * Complex.exp (Complex.I * (⟪t, x k.1⟫_ℝ : ℂ)) := by
    ext k; have hek : (e k).1 = x k.1 := rfl
    rw [hek, measureReal_discreteLaw_singleton hx hp_nonneg k.1]
  rw [hterm]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : ℕ ↦ (p k : ℂ) * Complex.exp (Complex.I * (⟪t, x k⟫_ℝ : ℂ)))
    (s := PosSet) fun k hk ↦ ?_
  change 0 < p k
  exact lt_of_le_of_ne (hp_nonneg k) fun h0 ↦ hk (by simp [← h0])

end SequenceDiscreteLaw

section LatticeDiscreteLaw
variable {d : ℕ}

/-- Every probability measure concentrated on `Set.range DiscreteConvolution.intVec` is discrete. -/
theorem isDiscreteProbabilityMeasure_of_compl_range_intVec_null
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0) :
    IsDiscreteProbabilityMeasure μ :=
  ⟨inferInstance, Set.range DiscreteConvolution.intVec, Set.countable_range _, hμ⟩

/-- If `μ` puts zero mass outside `Set.range DiscreteConvolution.intVec`, its atom support lies in
`Set.range DiscreteConvolution.intVec`. -/
theorem atomSupport_subset_range_intVec {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0) :
    atomSupport μ ⊆ Set.range (DiscreteConvolution.intVec (d := d)) :=
  atomSupport_subset_of_compl_null hμ

/-- The characteristic function of a probability measure supported on $\mathbb{Z}^d$ is
$2\pi\mathbb{Z}^d$-periodic. -/
theorem charFun_add_two_pi_smul_intVec {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0)
    (t : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    charFun μ (t + (2 * Real.pi) • DiscreteConvolution.intVec m) = charFun μ t := by
  have hdisc := isDiscreteProbabilityMeasure_of_compl_range_intVec_null hμ
  rw [charFun_eq_tsum_atomSupport hdisc, charFun_eq_tsum_atomSupport hdisc]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨k, hk⟩ := atomSupport_subset_range_intVec hμ x.2
  rw [← hk, inner_add_left, real_inner_smul_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hint : ⟪DiscreteConvolution.intVec m, DiscreteConvolution.intVec k⟫_ℝ =
      ((∑ j : Fin d, m j * k j : ℤ) : ℝ) := by
    rw [DiscreteConvolution.inner_intVec]
    simp only [DiscreteConvolution.intVec_apply, Int.cast_sum, Int.cast_mul]
  have hexp : Complex.exp (Complex.I * (((2 * Real.pi) *
      ⟪DiscreteConvolution.intVec m, DiscreteConvolution.intVec k⟫_ℝ : ℝ) : ℂ)) = 1 := by
    rw [hint,
      show Complex.I * (((2 * Real.pi) * ((∑ j : Fin d, m j * k j : ℤ) : ℝ) : ℝ) : ℂ) =
        ((∑ j : Fin d, m j * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, mul_one]

/-- For a probability measure concentrated on $\mathbb{Z}^d \subset \mathbb{R}^d$, pointwise
nonvanishing of `charFun μ` is equivalent to `0 < ⨅ t, ‖charFun μ t‖`. -/
theorem forall_charFun_ne_zero_iff_pos_iInf_norm {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0) :
    (∀ t : EuclideanSpace ℝ (Fin d), charFun μ t ≠ 0) ↔
      0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t‖ := by
  rw [pos_iInf_norm_iff]
  refine ⟨fun hne ↦ ?_, fun ⟨c, hc, hle⟩ t ↦ norm_pos_iff.mp (hc.trans_le (hle t))⟩
  have hdisc := isDiscreteProbabilityMeasure_of_compl_range_intVec_null hμ
  have hcont : Continuous (charFun μ) :=
    funext (apFourierEval_atomLpOne hdisc) ▸
      DiscreteConvolution.continuous_apFourierEval (atomLpOne hdisc)
  have hper : ∀ (t : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      charFun μ (t + (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)) = charFun μ t := fun t j ↦ by
    have hsingle : EuclideanSpace.single j (1 : ℝ) =
        DiscreteConvolution.intVec (Pi.single j (1 : ℤ)) := by
      ext l; simp [DiscreteConvolution.intVec_apply, PiLp.single_apply, Pi.single_apply]
    rw [hsingle]; exact charFun_add_two_pi_smul_intVec hμ t (Pi.single j 1)
  obtain ⟨g, hg, -⟩ :=
    DiscreteConvolution.existsUnique_continuousMap_comp_unitTorusOfEuclid hcont hper
  obtain ⟨z₀, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.norm.continuousOn
  obtain ⟨t₀, rfl⟩ := DiscreteConvolution.unitTorusOfEuclid_surjective z₀
  refine ⟨‖charFun μ t₀‖, norm_pos_iff.mpr (hne t₀), fun t ↦ ?_⟩
  rw [← hg t₀, ← hg t]; exact hmin (Set.mem_univ _)

end LatticeDiscreteLaw

/-! ### 3. One-dimensional Cramér–Wold projection bridges (`ℝ` ↔ `EuclideanSpace ℝ (Fin 1)`) -/

section CramerWoldProjection

/-- Canonical continuous linear map `EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ` evaluating coordinate `0`. -/
def euclidOneToReal : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

/-- Defining equation for `ProbabilityTheory.euclidOneToReal`. -/
theorem euclidOneToReal_def : euclidOneToReal = EuclideanSpace.proj (0 : Fin 1) := rfl

@[simp, grind =] theorem euclidOneToReal_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclidOneToReal x = x 0 := rfl

/-- Canonical continuous linear map `ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)` sending `r` to `r • e₀`. -/
def realToEuclidOne : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- Defining equation for `ProbabilityTheory.realToEuclidOne`. -/
theorem realToEuclidOne_def : realToEuclidOne =
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := rfl

@[simp, grind =] theorem realToEuclidOne_apply (r : ℝ) (i : Fin 1) : realToEuclidOne r i = r := by
  rw [Subsingleton.elim i 0, realToEuclidOne_def]; simp

@[grind =] theorem euclidOneToReal_realToEuclidOne (r : ℝ) :
    euclidOneToReal (realToEuclidOne r) = r := by simp

@[grind =] theorem realToEuclidOne_euclidOneToReal (x : EuclideanSpace ℝ (Fin 1)) :
    realToEuclidOne (euclidOneToReal x) = x := by
  ext i; rw [realToEuclidOne_apply, euclidOneToReal_apply, Subsingleton.elim i 0]

/-- Pushing a measure on `ℝ` forward along `realToEuclidOne` preserves and reflects infinite
divisibility. -/
theorem isInfinitelyDivisible_map_realToEuclidOne_iff {ν : Measure ℝ} :
    IsInfinitelyDivisible (ν.map realToEuclidOne) ↔ IsInfinitelyDivisible ν := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.map realToEuclidOne.toAddMonoidHom realToEuclidOne.continuous.measurable⟩
  have h' : IsInfinitelyDivisible ((ν.map realToEuclidOne).map euclidOneToReal) :=
    h.map euclidOneToReal.toAddMonoidHom euclidOneToReal.continuous.measurable
  rwa [Measure.map_map euclidOneToReal.continuous.measurable realToEuclidOne.continuous.measurable,
    show (euclidOneToReal ∘ realToEuclidOne : ℝ → ℝ) = id by ext r; simp, Measure.map_id] at h'

/-- Pushing a measure on `ℝ` forward along `realToEuclidOne` preserves and reflects quasi-infinite
divisibility. -/
theorem isQuasiInfinitelyDivisible_map_realToEuclidOne_iff {ν : Measure ℝ} :
    IsQuasiInfinitelyDivisibleOn (ν.map realToEuclidOne) ↔ IsQuasiInfinitelyDivisibleOn ν := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.map realToEuclidOne.toAddMonoidHom realToEuclidOne.continuous.measurable⟩
  have h' : IsQuasiInfinitelyDivisibleOn ((ν.map realToEuclidOne).map euclidOneToReal) :=
    h.map euclidOneToReal.toAddMonoidHom euclidOneToReal.continuous.measurable
  rwa [Measure.map_map euclidOneToReal.continuous.measurable realToEuclidOne.continuous.measurable,
    show (euclidOneToReal ∘ realToEuclidOne : ℝ → ℝ) = id by ext r; simp, Measure.map_id] at h'

/-- One-dimensional Euclidean pushforward of $\mu$ on $\mathbb{R}^d$ along $x \mapsto
\langle c, x \rangle$, embedded into `EuclideanSpace ℝ (Fin 1)` via `realToEuclidOne`. -/
def projLawEuclidOne {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (μ.map fun x ↦ ⟪c, x⟫_ℝ).map realToEuclidOne

/-- Defining equation for `ProbabilityTheory.projLawEuclidOne`. -/
theorem projLawEuclidOne_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    projLawEuclidOne μ c = (μ.map fun x ↦ ⟪c, x⟫_ℝ).map realToEuclidOne := rfl

/-- Single-step pushforward `projLawEuclidOne μ c = μ.map (fun x ↦ realToEuclidOne ⟪c, x⟫_ℝ)`. -/
theorem projLawEuclidOne_eq_map {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    projLawEuclidOne μ c = μ.map (fun x ↦ realToEuclidOne ⟪c, x⟫_ℝ) := by
  have hinner_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪c, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [projLawEuclidOne_def, Measure.map_map realToEuclidOne.continuous.measurable hinner_meas]; rfl

/-- Infinite divisibility of `projLawEuclidOne μ c` is equivalent to infinite divisibility of
`μ.map (fun x ↦ ⟪c, x⟫_ℝ)`. -/
theorem isInfinitelyDivisible_projLawEuclidOne_iff {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} :
    IsInfinitelyDivisible (projLawEuclidOne μ c) ↔
      IsInfinitelyDivisible (μ.map fun x ↦ ⟪c, x⟫_ℝ) :=
  isInfinitelyDivisible_map_realToEuclidOne_iff

/-- Quasi-infinite divisibility of `projLawEuclidOne μ c` is equivalent to quasi-infinite
divisibility of `μ.map (fun x ↦ ⟪c, x⟫_ℝ)`. -/
theorem isQuasiInfinitelyDivisible_projLawEuclidOne_iff {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} :
    IsQuasiInfinitelyDivisibleOn (projLawEuclidOne μ c) ↔
      IsQuasiInfinitelyDivisibleOn (μ.map fun x ↦ ⟪c, x⟫_ℝ) :=
  isQuasiInfinitelyDivisible_map_realToEuclidOne_iff

/-- Every Cramér–Wold projection `projLawEuclidOne μ c` of a discrete probability measure `μ` is a
discrete probability measure. -/
theorem isDiscreteProbabilityMeasure_projLawEuclidOne {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ)
    (c : EuclideanSpace ℝ (Fin d)) : IsDiscreteProbabilityMeasure (projLawEuclidOne μ c) := by
  have := hμ.isProbabilityMeasure
  obtain ⟨S, hSc, hS_null⟩ := hμ.2
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1) := fun x ↦ realToEuclidOne ⟪c, x⟫_ℝ
  have hf : Measurable f :=
    (realToEuclidOne.continuous.comp (continuous_const.inner continuous_id)).measurable
  rw [projLawEuclidOne_eq_map]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    f '' S, hSc.image f, ?_⟩
  rw [Measure.map_apply hf (hSc.image f).measurableSet.compl]
  exact measure_mono_null (show f ⁻¹' (f '' S)ᶜ ⊆ Sᶜ from fun x hx hxS ↦ hx ⟨x, hxS, rfl⟩) hS_null

/-- Characteristic function of `projLawEuclidOne μ c` at `u : EuclideanSpace ℝ (Fin 1)`. -/
theorem charFun_projLawEuclidOne {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin 1)) :
    charFun (projLawEuclidOne μ c) u = charFun μ ((u 0) • c) := by
  have hf : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ realToEuclidOne ⟪c, x⟫_ℝ) :=
    (realToEuclidOne.continuous.comp (continuous_const.inner continuous_id)).measurable
  rw [projLawEuclidOne_eq_map, MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
    integral_map hf.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hinner : ⟪realToEuclidOne ⟪c, x⟫_ℝ, u⟫_ℝ = ⟪x, (u 0) • c⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, realToEuclidOne_apply, RCLike.inner_apply,
      conj_trivial, real_inner_smul_right, real_inner_comm]
  rw [hinner]

end CramerWoldProjection

/-! ### 4. Discrete signed compound-Poisson Lévy representations ↔ QID and ID -/

section DiscreteLevyRepresentation
variable {d : ℕ}

private lemma summable_exp_sub_one_mul {S : Set (EuclideanSpace ℝ (Fin d))} {w : S → ℂ}
    (hw : Summable fun u : S ↦ ‖w u‖) (t : EuclideanSpace ℝ (Fin d)) :
    Summable fun u : S ↦ w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) := by
  refine Summable.of_norm_bounded (hw.mul_left 2) fun u ↦ ?_
  rw [norm_mul]
  have hle : ‖Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num)
  nlinarith [norm_nonneg (w u)]

private lemma eq_of_continuous_of_exp_eq {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h1 : Continuous ψ₁) (h2 : Continuous ψ₂) (h0 : ψ₁ 0 = ψ₂ 0)
    (hexp : ∀ t : EuclideanSpace ℝ (Fin d), Complex.exp (ψ₁ t) = Complex.exp (ψ₂ t)) :
    ψ₁ = ψ₂ := by
  let Δ : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ ψ₁ t - ψ₂ t
  have hΔc : Continuous Δ := h1.sub h2
  have hΔ0 : Δ 0 = 0 := sub_eq_zero.mpr h0
  have hΔexp : ∀ t : EuclideanSpace ℝ (Fin d), Complex.exp (Δ t) = 1 := fun t ↦ by
    rw [Complex.exp_sub, hexp t, div_self (Complex.exp_ne_zero _)]
  have hZ_eq : {t | Δ t = 0} = {t | ‖Δ t‖ < 2 * Real.pi} := by
    ext t; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ht ↦ by rw [ht, norm_zero]; exact Real.two_pi_pos, fun hlt ↦ ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hΔexp t)
    have hnorm : ‖Δ t‖ = |(k : ℤ)| * (2 * Real.pi) := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        ← Int.cast_abs]
    rw [hnorm] at hlt
    have hlt1 : (|k| : ℝ) < 1 :=
      (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp (by simpa [one_mul] using hlt)
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
    simp [hk, hk0]
  have hZ_univ : {t | Δ t = 0} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hΔc continuous_const,
      hZ_eq ▸ isOpen_lt hΔc.norm continuous_const⟩ ⟨0, hΔ0⟩
  funext t
  exact sub_eq_zero.mp (by change t ∈ {v | Δ v = 0}; rw [hZ_univ]; trivial)

/-- **Reality of discrete Lévy jump weights**: if the characteristic function of a measure $\mu$ on
$\mathbb{R}^d$ equals
$\exp\bigl(i \langle t, \gamma \rangle + \sum_{u \in S} w_u (e^{i \langle t, u \rangle} - 1)\bigr)$
with $\gamma \in \mathbb{R}^d$, $S \subset \mathbb{R}^d$ countable, $0 \notin S$, and
$\sum_{u \in S} \|w_u\| < \infty$, then every jump weight $w_u$ has zero imaginary part. -/
theorem im_eq_zero_of_charFun_eq_exp_tsum {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : S.Countable)
    (hS0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ S) {γ : EuclideanSpace ℝ (Fin d)} {w : S → ℂ}
    (hw : Summable fun u : S ↦ ‖w u‖)
    (hchar : ∀ t : EuclideanSpace ℝ (Fin d), charFun μ t =
      Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
        ∑' u : S, w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))) :
    ∀ u : S, (w u).im = 0 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦
    Complex.I * (⟪t, γ⟫_ℝ : ℂ) + ∑' u : S, w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)
  have hψ_cont : Continuous ψ := by
    refine (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).add ?_
    refine continuous_tsum (fun u ↦ by fun_prop) (hw.mul_left 2) fun u t ↦ ?_
    rw [norm_mul]
    have hle : ‖Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num)
    nlinarith [norm_nonneg (w u)]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  let ψtilde : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ conj (ψ (-t))
  have hψ_eq : ψ = ψtilde :=
    eq_of_continuous_of_exp_eq hψ_cont
      (Complex.continuous_conj.comp (hψ_cont.comp continuous_neg)) (by simp [ψtilde, hψ0])
      fun t ↦ by
        rw [← hchar t]; dsimp only [ψtilde]
        rw [Complex.exp_conj, ← hchar (-t), charFun_neg, Complex.conj_conj]
  have hw_star : Summable fun u : S ↦ ‖conj (w u)‖ := by simpa using hw
  have htsum_eq : ∀ t : EuclideanSpace ℝ (Fin d),
      (∑' u : S, w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) =
        ∑' u : S, conj (w u) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) := fun t ↦ by
    have ht := congrFun hψ_eq t; dsimp only [ψ, ψtilde] at ht
    rw [map_add, map_mul, Complex.conj_I, inner_neg_left, Complex.ofReal_neg, map_neg,
      Complex.conj_ofReal, neg_mul_neg, Complex.conj_tsum] at ht
    have hcongr : (∑' u : S, conj (w u * (Complex.exp (Complex.I * (⟪-t, u.1⟫_ℝ : ℂ)) - 1))) =
        ∑' u : S, conj (w u) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) :=
      tsum_congr fun u ↦ by
        rw [map_mul, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
          inner_neg_left, Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul_neg]
    rw [hcongr] at ht; exact add_left_cancel ht
  let δ : S → ℂ := fun u ↦ w u - conj (w u)
  have hδ : Summable fun u : S ↦ ‖δ u‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun u ↦ (norm_sub_le _ _).trans (by simp [two_mul])) (hw.mul_left 2)
  let a : DiscreteConvolution.AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) :=
    DiscreteConvolution.ofCountableSummable hSc δ hδ -
      DiscreteConvolution.AddLpOneAlgebra.single 0 (∑' u : S, δ u)
  have ha_eval : ∀ t : EuclideanSpace ℝ (Fin d),
      DiscreteConvolution.apFourierEval a t = 0 := fun t ↦ by
    have hs1 : Summable fun u : S ↦ δ u * Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) :=
      Summable.of_norm (by simpa [Complex.norm_exp_I_mul_ofReal] using hδ)
    have hdiff0 : (∑' u : S, δ u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) = 0 := by
      calc (∑' u : S, δ u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))
          = ∑' u : S, (w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) -
              conj (w u) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) :=
            tsum_congr fun u ↦ by dsimp only [δ]; ring
        _ = (∑' u : S, w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) -
              ∑' u : S, conj (w u) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) :=
            (summable_exp_sub_one_mul hw t).tsum_sub (summable_exp_sub_one_mul hw_star t)
        _ = 0 := by rw [htsum_eq t, sub_self]
    have hexpand : (∑' u : S, δ u * Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ))) -
        (∑' u : S, δ u) = 0 := by
      rw [← hs1.tsum_sub hδ.of_norm]; exact (tsum_congr fun _ ↦ by ring).trans hdiff0
    dsimp only [a]
    rw [sub_eq_add_neg, DiscreteConvolution.apFourierEval_add,
      ← neg_one_smul ℂ, DiscreteConvolution.apFourierEval_smul,
      DiscreteConvolution.apFourierEval_ofCountableSummable,
      DiscreteConvolution.apFourierEval_single, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, neg_one_mul, ← sub_eq_add_neg]
    exact hexpand
  have ha0 : a = 0 := DiscreteConvolution.eq_zero_of_forall_apFourierEval_eq_zero ha_eval
  intro u; have hu_ne : u.1 ≠ 0 := fun h0 ↦ hS0 (h0 ▸ u.2)
  have hval := congrArg (fun b ↦ b.ofConv u.1) ha0; dsimp only [a] at hval
  rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_sub_apply,
    DiscreteConvolution.ofConv_ofCountableSummable_mem hSc δ hδ u.2,
    DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne _ hu_ne, sub_zero,
    DiscreteConvolution.AddLpOneAlgebra.ofConv_zero_apply] at hval
  have him := congrArg Complex.im hval; dsimp only [δ] at him
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at him; linarith

/-- Under the hypotheses of `im_eq_zero_of_charFun_eq_exp_tsum`, every jump weight satisfies
`((w u).re : ℂ) = w u`. -/
theorem ofReal_re_eq_of_charFun_eq_exp_tsum {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : S.Countable)
    (hS0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ S) {γ : EuclideanSpace ℝ (Fin d)} {w : S → ℂ}
    (hw : Summable fun u : S ↦ ‖w u‖)
    (hchar : ∀ t : EuclideanSpace ℝ (Fin d), charFun μ t =
      Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
        ∑' u : S, w u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))) :
    ∀ u : S, ((w u).re : ℂ) = w u := fun u ↦
  Complex.ext rfl (by simp [im_eq_zero_of_charFun_eq_exp_tsum hSc hS0 hw hchar u])

private def jumpMeasureOfNonneg {S : Set (EuclideanSpace ℝ (Fin d))} (q : S → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun u : S ↦ ENNReal.ofReal (q u) • Measure.dirac u.1

private lemma jumpMeasureOfNonneg_props {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : S.Countable)
    (hS0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ S) {q : S → ℝ} (hq_nn : ∀ u : S, 0 ≤ q u)
    (hq_sum : Summable q) :
    IsFiniteMeasure (jumpMeasureOfNonneg q) ∧ (jumpMeasureOfNonneg q) {0} = 0 ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        ∫ z, (Complex.exp ((⟪z, t⟫_ℝ : ℂ) * Complex.I) - 1) ∂(jumpMeasureOfNonneg q) =
          ∑' u : S, (q u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) := by
  have : Countable S := hSc.to_subtype
  have hfin : IsFiniteMeasure (jumpMeasureOfNonneg q) := ⟨by
    change (Measure.sum _) Set.univ < ⊤; rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hq_nn hq_sum]; exact ENNReal.ofReal_lt_top⟩
  have h0 : (jumpMeasureOfNonneg q) {0} = 0 := by
    change (Measure.sum _) {0} = 0; rw [Measure.sum_apply _ (measurableSet_singleton 0)]
    refine tsum_eq_zero_iff.mpr fun u ↦ ?_
    have hnot : u.1 ∉ ({0} : Set (EuclideanSpace ℝ (Fin d))) :=
      fun hmem ↦ hS0 ((Set.mem_singleton_iff.mp hmem) ▸ u.2)
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]
  refine ⟨hfin, h0, fun t ↦ ?_⟩
  have hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ Complex.exp ((⟪z, t⟫_ℝ : ℂ) * Complex.I) - 1)
      (jumpMeasureOfNonneg q) :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun _ ↦
      (norm_sub_le _ _).trans (by norm_num [Complex.norm_exp_ofReal_mul_I]))
  change ∫ z, _ ∂(Measure.sum _) = _; rw [integral_sum_measure hint]
  refine tsum_congr fun u ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq_nn u), Complex.real_smul,
    cexp_inner_mul_I_eq]

private lemma summable_pos_neg_parts {ι : Type*} {w : ι → ℝ} (hw : Summable fun u : ι ↦ |w u|) :
    Summable (fun u : ι ↦ max (w u) 0) ∧ Summable (fun u : ι ↦ max (-w u) 0) :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)) hw,
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)) hw⟩

private lemma isInfinitelyDivisible_dirac_euclid (γ : EuclideanSpace ℝ (Fin d)) :
    IsInfinitelyDivisible (Measure.dirac γ) := by
  refine (isInfinitelyDivisible_iff _).mpr ⟨inferInstance, fun n hn ↦
    ⟨Measure.dirac ((n : ℝ)⁻¹ • γ), inferInstance, ?_⟩⟩
  rw [Measure.convolutionPower_dirac, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- **Sufficiency of a discrete signed compound-Poisson Lévy representation for QID**: any
probability measure $\mu$ on $\mathbb{R}^d$ whose characteristic function has the form
$\exp\bigl(i \langle t, \gamma \rangle + \sum_{u \in S} w_u (e^{i \langle t, u \rangle} - 1)\bigr)$
with $\gamma \in \mathbb{R}^d$, $S \subset \mathbb{R}^d$ countable, $0 \notin S$, and
$\sum_{u \in S} |w_u| < \infty$ is quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisible_of_charFun_eq_exp_tsum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : S.Countable)
    (hS0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ S) {γ : EuclideanSpace ℝ (Fin d)} {w : S → ℝ}
    (hw : Summable fun u : S ↦ |w u|)
    (hchar : ∀ t : EuclideanSpace ℝ (Fin d), charFun μ t =
      Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
        ∑' u : S, (w u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))) :
    IsQuasiInfinitelyDivisibleOn μ := by
  let wp : S → ℝ := fun u ↦ max (w u) 0; let wn : S → ℝ := fun u ↦ max (-w u) 0
  obtain ⟨hwp_sum, hwn_sum⟩ := summable_pos_neg_parts hw
  obtain ⟨hfin_p, -, hint_p⟩ := jumpMeasureOfNonneg_props hSc hS0 (fun _ ↦ le_max_right _ _) hwp_sum
  obtain ⟨hfin_n, -, hint_n⟩ := jumpMeasureOfNonneg_props hSc hS0 (fun _ ↦ le_max_right _ _) hwn_sum
  let μ₁ := Measure.dirac γ ∗ compoundPoissonSemigroup (jumpMeasureOfNonneg wp) 1
  let μ₂ := compoundPoissonSemigroup (jumpMeasureOfNonneg wn) 1
  have hID₁ : IsInfinitelyDivisible μ₁ := (isInfinitelyDivisible_dirac_euclid γ).conv
    ((isConvSemigroup_compoundPoissonSemigroup (jumpMeasureOfNonneg wp)).isInfinitelyDivisible 1)
  have hID₂ : IsInfinitelyDivisible μ₂ :=
    (isConvSemigroup_compoundPoissonSemigroup (jumpMeasureOfNonneg wn)).isInfinitelyDivisible 1
  have := hID₁.isProbabilityMeasure; have := hID₂.isProbabilityMeasure
  refine (isQuasiInfinitelyDivisibleOn_iff μ).mpr ⟨inferInstance, μ₁, μ₂, hID₁, hID₂, ?_⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hwC : Summable fun u : S ↦ ‖(w u : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hw
  have hwnC := summable_norm_ofReal_of_nonneg (fun _ ↦ le_max_right _ _) hwn_sum
  dsimp only [μ₁, μ₂]
  rw [charFun_conv, charFun_conv, hchar t, charFun_dirac, charFun_compoundPoissonSemigroup,
    charFun_compoundPoissonSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul, one_mul,
    hint_p t, hint_n t, cexp_inner_mul_I_eq, ← Complex.exp_add, ← Complex.exp_add, add_assoc,
    ← (summable_exp_sub_one_mul hwC t).tsum_add (summable_exp_sub_one_mul hwnC t)]
  congr 2; refine tsum_congr fun u ↦ ?_
  have hsplit_u : wp u = w u + wn u := by
    dsimp only [wp, wn]; rcases le_total 0 (w u) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), add_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith), add_neg_cancel]
  rw [← add_mul, ← Complex.ofReal_add, ← hsplit_u]

/-- **Characterization of infinite divisibility via nonnegativity of jump weights**: under a
discrete signed compound-Poisson Lévy representation
$\widehat{\mu}(t) = \exp\bigl(i \langle t, \gamma \rangle +
\sum_{u \in S} w_u (e^{i \langle t, u \rangle} - 1)\bigr)$ with $\gamma \in \mathbb{R}^d$,
$S \subset \mathbb{R}^d$ countable, $0 \notin S$, and $\sum_{u \in S} |w_u| < \infty$, the
probability measure $\mu$ is infinitely divisible if and only if $0 \le w_u$ for all $u \in S$. -/
theorem isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSc : S.Countable)
    (hS0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ S) {γ : EuclideanSpace ℝ (Fin d)} {w : S → ℝ}
    (hw : Summable fun u : S ↦ |w u|)
    (hchar : ∀ t : EuclideanSpace ℝ (Fin d), charFun μ t =
      Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
        ∑' u : S, (w u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))) :
    IsInfinitelyDivisible μ ↔ ∀ u : S, 0 ≤ w u := by
  have : Countable S := hSc.to_subtype
  constructor
  · intro hID
    let wp : S → ℝ := fun u ↦ max (w u) 0; let wn : S → ℝ := fun u ↦ max (-w u) 0
    obtain ⟨hwp_sum, hwn_sum⟩ := summable_pos_neg_parts hw
    obtain ⟨hfin_p, h0_p, hint_p⟩ :=
      jumpMeasureOfNonneg_props hSc hS0 (fun _ ↦ le_max_right _ _) hwp_sum
    obtain ⟨hfin_n, h0_n, hint_n⟩ :=
      jumpMeasureOfNonneg_props hSc hS0 (fun _ ↦ le_max_right _ _) hwn_sum
    let NegSet : Set (EuclideanSpace ℝ (Fin d)) := Set.range fun v : {u : S // w u < 0} ↦ v.1.1
    have hNm : MeasurableSet NegSet := (Set.countable_range _).measurableSet
    have hmut : jumpMeasureOfNonneg wp ⟂ₘ jumpMeasureOfNonneg wn := ⟨NegSet, hNm, by
      change (Measure.sum _) NegSet = 0; rw [Measure.sum_apply _ hNm]
      refine tsum_eq_zero_iff.mpr fun u ↦ ?_
      by_cases hu : u.1 ∈ NegSet
      · obtain ⟨v, hv⟩ := hu
        simp [show wp u = 0 from max_eq_right ((Subtype.ext hv.symm : u = v.1) ▸ v.2.le)]
      · rw [smul_apply, Measure.dirac_apply' _ hNm, Set.indicator_of_notMem hu, smul_eq_mul,
          mul_zero], by
      change (Measure.sum _) NegSetᶜ = 0; rw [Measure.sum_apply _ hNm.compl]
      refine tsum_eq_zero_iff.mpr fun u ↦ ?_
      by_cases hwu : w u < 0
      · have hmem : u.1 ∈ NegSet := ⟨⟨u, hwu⟩, rfl⟩
        rw [smul_apply, Measure.dirac_apply' _ hNm.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), smul_eq_mul, mul_zero]
      · simp [show wn u = 0 from max_eq_right (by linarith [not_lt.mp hwu])]⟩
    let τp := LevyTriplet.compoundPoisson (jumpMeasureOfNonneg wp) h0_p
    let τn := LevyTriplet.compoundPoisson (jumpMeasureOfNonneg wn) h0_n
    let τ₁ : QuasiLevyTriplet d :=
      { drift := γ + τp.drift - τn.drift, cov := 0, cov_isSymm := Matrix.isSymm_zero
        posJump := jumpMeasureOfNonneg wp, negJump := jumpMeasureOfNonneg wn
        posJump_isLevyMeasure := isLevyMeasure_of_isFiniteMeasure h0_p
        negJump_isLevyMeasure := isLevyMeasure_of_isFiniteMeasure h0_n
        mutuallySingular := hmut }
    have hexp₁ : ∀ t : EuclideanSpace ℝ (Fin d),
        charFun μ t = Complex.exp (quasiLevyExponent τ₁ t) := fun t ↦ by
      have hq : quasiLevyExponent τ₁ t =
          Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
            levyKhintchineExponent τp t - levyKhintchineExponent τn t := by
        rw [quasiLevyExponent_def, levyKhintchineExponent_def, levyKhintchineExponent_def]
        simp only [τ₁, τp, τn, LevyTriplet.compoundPoisson_drift,
          LevyTriplet.compoundPoisson_cov, LevyTriplet.compoundPoisson_levyMeasure,
          Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero,
          inner_sub_left, inner_add_left]
        rw [real_inner_comm γ t]; push_cast; ring
      have hwpC := summable_norm_ofReal_of_nonneg (fun _ ↦ le_max_right _ _) hwp_sum
      have hwnC := summable_norm_ofReal_of_nonneg (fun _ ↦ le_max_right _ _) hwn_sum
      rw [hq, levyKhintchineExponent_compoundPoisson, levyKhintchineExponent_compoundPoisson,
        hint_p t, hint_n t, hchar t]; congr 1
      rw [add_sub_assoc,
        ← (summable_exp_sub_one_mul hwpC t).tsum_sub (summable_exp_sub_one_mul hwnC t)]
      congr 1; refine tsum_congr fun u ↦ ?_
      have hdiff_u : wp u - wn u = w u := by
        dsimp only [wp, wn]; rcases le_total 0 (w u) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h0, max_eq_left (by linarith), zero_sub, neg_neg]
      rw [← sub_mul, ← Complex.ofReal_sub, hdiff_u]
    have htri : QuasiLevyTriplet.ofLevyTriplet (LevyTriplet.ofInfinitelyDivisible hID) = τ₁ :=
      (ofQuasiInfinitelyDivisibleOn_isInfinitelyDivisible hID).symm.trans
        (ofQuasiInfinitelyDivisibleOn_eq hID.isQuasiInfinitelyDivisibleOn hexp₁)
    have hneg_zero : (0 : Measure (EuclideanSpace ℝ (Fin d))) = jumpMeasureOfNonneg wn := by
      simpa using congrArg QuasiLevyTriplet.negJump htri
    intro u₀
    have hval0 : (jumpMeasureOfNonneg wn) {u₀.1} = 0 := by rw [← hneg_zero]; simp
    have hle : ENNReal.ofReal (wn u₀) ≤ (jumpMeasureOfNonneg wn) {u₀.1} := by
      change ENNReal.ofReal (wn u₀) ≤ (Measure.sum _) {u₀.1}
      rw [Measure.sum_apply _ (measurableSet_singleton u₀.1)]
      simpa using le_tsum (fun u : S ↦ (ENNReal.ofReal (wn u) • Measure.dirac u.1) {u₀.1}) u₀
    have hwn0 : wn u₀ ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm (hle.trans_eq hval0) bot_le)
    linarith [le_max_left (-w u₀) 0]
  · intro hnn
    have hw_sum : Summable w := (funext fun u ↦ (abs_of_nonneg (hnn u)).symm) ▸ hw
    obtain ⟨hfin, -, hint⟩ := jumpMeasureOfNonneg_props hSc hS0 hnn hw_sum
    let μ₁ := Measure.dirac γ ∗ compoundPoissonSemigroup (jumpMeasureOfNonneg w) 1
    have hID₁ : IsInfinitelyDivisible μ₁ :=
      (isInfinitelyDivisible_dirac_euclid γ).conv
        ((isConvSemigroup_compoundPoissonSemigroup (jumpMeasureOfNonneg w)).isInfinitelyDivisible 1)
    have := hID₁.isProbabilityMeasure
    have heq_μ : μ = μ₁ := Measure.ext_of_charFun <| funext fun t ↦ by
      dsimp only [μ₁]
      rw [hchar t, charFun_conv, charFun_dirac, charFun_compoundPoissonSemigroup,
        NNReal.coe_one, Complex.ofReal_one, one_mul, hint t, cexp_inner_mul_I_eq, ← Complex.exp_add]
    exact heq_μ ▸ hID₁

end DiscreteLevyRepresentation

end Papers.arxiv_2210_12313
