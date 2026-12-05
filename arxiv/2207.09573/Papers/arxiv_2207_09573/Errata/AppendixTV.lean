module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09573.Appendix

/-!
# Source Discrepancy 6: Squared Total-Variation Bayes Optimality in the Appendix

Formalization of the finite counterexample and repaired countable-partition $\ell^2$ Bayes
optimality theorem for Section 5 (Appendix, `main.tex`,
lines 474–475) of Agustin G. Nogales, *Consistency of the Bayes Estimator of a Regression Curve*
(`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.discrepancy6_counterexample`: on $\Theta = \mathrm{Fin}\,3$ and
  $\Omega = \mathrm{Fin}\,4$ with prior $(2/5, 2/5, 1/5)$, the posterior predictive kernel
  $(P_\omega^*)^P$ has strictly larger expected squared total-variation risk than an explicit
  Markov kernel $M$ (differing by $378 / 3125000$).
* `Papers.arxiv_2207_09573.integral_tsum_sq_sub_posteriorPredictive_le`: countable-partition
  $\ell^2$ Bayes optimality of the posterior predictive distribution among all Markov kernels.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

section Discrepancy6

/-- Total variation distance `⨆ A : {A : Set Ω // MeasurableSet A}, |(μ.real A.1 - ν.real A.1)|`
on a measurable space `Ω`. -/
noncomputable def tvDistReal {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) : ℝ :=
  ⨆ A : {A : Set Ω // MeasurableSet A}, |(μ.real A.1 - ν.real A.1)|

private lemma tvDistReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistReal μ ν ≤ 1 := by
  refine ciSup_le fun A ↦ ?_
  have h1 : 0 ≤ μ.real A.1 := measureReal_nonneg
  have h2 : μ.real A.1 ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ ν.real A.1 := measureReal_nonneg
  have h4 : ν.real A.1 ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

private lemma tvDistReal_eq_finset_sup {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistReal μ ν =
      ((Finset.univ : Finset (Finset Ω)).sup' Finset.univ_nonempty
        fun s : Finset Ω ↦ |μ.real (s : Set Ω) - ν.real (s : Set Ω)|) := by
  classical
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun A ↦ ?_
    have hA : (A.1.toFinset : Set Ω) = A.1 := Set.coe_toFinset A.1
    rw [← hA]
    exact Finset.le_sup' (fun s : Finset Ω ↦ |μ.real (s : Set Ω) - ν.real (s : Set Ω)|)
      (Finset.mem_univ A.1.toFinset)
  · obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s : Finset Ω ↦ |μ.real (s : Set Ω) - ν.real (s : Set Ω)|)
    rw [hs]
    have h_bdd : BddAbove
        (Set.range fun A : {A : Set Ω // MeasurableSet A} ↦ |μ.real A.1 - ν.real A.1|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨A, rfl⟩
      have h1 : 0 ≤ μ.real A.1 := measureReal_nonneg
      have h2 : μ.real A.1 ≤ 1 := measureReal_le_one
      have h3 : 0 ≤ ν.real A.1 := measureReal_nonneg
      have h4 : ν.real A.1 ≤ 1 := measureReal_le_one
      rw [abs_le]; constructor <;> linarith
    exact le_ciSup h_bdd ⟨(s : Set Ω), MeasurableSet.of_discrete⟩

private lemma tvDistReal_fin_eq_half_sum {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistReal μ ν = (1 / 2 : ℝ) * ∑ ω : Ω, |μ.real {ω} - ν.real {ω}| := by
  classical
  rw [tvDistReal_eq_finset_sup]
  have h_sum_zero : ∑ ω : Ω, (μ.real {ω} - ν.real {ω}) = 0 := by
    rw [Finset.sum_sub_distrib, ← measureReal_biUnion_finset
      (fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij) (fun _ _ ↦ MeasurableSet.of_discrete),
      ← measureReal_biUnion_finset
      (fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij) (fun _ _ ↦ MeasurableSet.of_discrete)]
    have huniv : (⋃ ω ∈ (Finset.univ : Finset Ω), ({ω} : Set Ω)) = Set.univ := by
      ext ω; simp
    rw [huniv, probReal_univ, probReal_univ, sub_self]
  have h_eval : ∀ s : Finset Ω, μ.real (s : Set Ω) - ν.real (s : Set Ω) =
      ∑ ω ∈ s, (μ.real {ω} - ν.real {ω}) := by
    intro s
    have hs_eq : (s : Set Ω) = ⋃ ω ∈ s, ({ω} : Set Ω) := by ext ω; simp
    rw [hs_eq, measureReal_biUnion_finset
      (fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij) (fun _ _ ↦ MeasurableSet.of_discrete),
      measureReal_biUnion_finset
      (fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij) (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.sum_sub_distrib]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun s _ ↦ ?_
    rw [h_eval s]
    have hsplit : ∑ ω ∈ s, (μ.real {ω} - ν.real {ω}) =
        (1 / 2 : ℝ) * ((∑ ω ∈ s, (μ.real {ω} - ν.real {ω})) -
          ∑ ω ∈ Finset.univ \ s, (μ.real {ω} - ν.real {ω})) := by
      have htot := Finset.sum_sdiff (Finset.subset_univ s) (f := fun ω ↦ μ.real {ω} - ν.real {ω})
      linarith
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    calc
      |(∑ ω ∈ s, (μ.real {ω} - ν.real {ω})) -
          ∑ ω ∈ Finset.univ \ s, (μ.real {ω} - ν.real {ω})|
          ≤ |∑ ω ∈ s, (μ.real {ω} - ν.real {ω})| +
            |∑ ω ∈ Finset.univ \ s, (μ.real {ω} - ν.real {ω})| := abs_sub _ _
      _ ≤ (∑ ω ∈ s, |μ.real {ω} - ν.real {ω}|) +
            ∑ ω ∈ Finset.univ \ s, |μ.real {ω} - ν.real {ω}| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ ω : Ω, |μ.real {ω} - ν.real {ω}| := by
          rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ s)
  · let sPos : Finset Ω := Finset.univ.filter fun ω ↦ 0 ≤ μ.real {ω} - ν.real {ω}
    refine (Finset.le_sup' (fun s : Finset Ω ↦ |μ.real (s : Set Ω) - ν.real (s : Set Ω)|)
      (Finset.mem_univ sPos)).trans_eq' ?_
    rw [h_eval sPos]
    have htot := Finset.sum_sdiff (Finset.subset_univ sPos) (f := fun ω ↦ μ.real {ω} - ν.real {ω})
    have h_abs_tot := Finset.sum_sdiff (Finset.subset_univ sPos)
      (f := fun ω ↦ |μ.real {ω} - ν.real {ω}|)
    have hpos_sum : ∑ ω ∈ sPos, |μ.real {ω} - ν.real {ω}| =
        ∑ ω ∈ sPos, (μ.real {ω} - ν.real {ω}) :=
      Finset.sum_congr rfl fun ω hω ↦ abs_of_nonneg (Finset.mem_filter.1 hω).2
    have hneg_sum : ∑ ω ∈ Finset.univ \ sPos, |μ.real {ω} - ν.real {ω}| =
        -(∑ ω ∈ Finset.univ \ sPos, (μ.real {ω} - ν.real {ω})) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω hω ↦ abs_of_neg ?_
      have hnot := (Finset.mem_sdiff.1 hω).2
      simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    have hnonneg : 0 ≤ ∑ ω ∈ sPos, (μ.real {ω} - ν.real {ω}) :=
      Finset.sum_nonneg fun ω hω ↦ (Finset.mem_filter.1 hω).2
    rw [abs_of_nonneg hnonneg]
    linarith

/-- Asymmetric prior `(2/5, 2/5, 1/5)` on `Fin 3`. -/
noncomputable def tvCounterPrior : Measure (Fin 3) :=
  ENNReal.ofReal (2 / 5) • Measure.dirac 0 +
  ENNReal.ofReal (2 / 5) • Measure.dirac 1 +
  ENNReal.ofReal (1 / 5) • Measure.dirac 2

instance instIsProbabilityMeasureTvCounterPrior : IsProbabilityMeasure tvCounterPrior := by
  refine ⟨?_⟩
  simp only [tvCounterPrior, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Component measure `P_θ` on `Fin 4` for Discrepancy 6. -/
noncomputable def tvCounterMeasure (θ : Fin 3) : Measure (Fin 4) :=
  match θ with
  | 0 => ENNReal.ofReal (152 / 250) • Measure.dirac 0 +
      ENNReal.ofReal (77 / 250) • Measure.dirac 1 + ENNReal.ofReal (21 / 250) • Measure.dirac 3
  | 1 => ENNReal.ofReal (77 / 250) • Measure.dirac 0 +
      ENNReal.ofReal (152 / 250) • Measure.dirac 1 + ENNReal.ofReal (21 / 250) • Measure.dirac 3
  | 2 => ENNReal.ofReal (77 / 250) • Measure.dirac 0 +
      ENNReal.ofReal (77 / 250) • Measure.dirac 1 + ENNReal.ofReal (75 / 250) • Measure.dirac 2 +
      ENNReal.ofReal (21 / 250) • Measure.dirac 3

/-- Sampling Markov kernel `P : Kernel (Fin 3) (Fin 4)` for Discrepancy 6. -/
noncomputable def tvCounterKernel : Kernel (Fin 3) (Fin 4) where
  toFun := tvCounterMeasure
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelTvCounterKernel : IsMarkovKernel tvCounterKernel := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  fin_cases θ
  · simp only [tvCounterKernel, Kernel.coe_mk, tvCounterMeasure, add_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [tvCounterKernel, Kernel.coe_mk, tvCounterMeasure, add_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [tvCounterKernel, Kernel.coe_mk, tvCounterMeasure, add_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Component measure `M(ω, ·)` on `Fin 4` for Discrepancy 6. -/
noncomputable def tvAltMeasure (ω : Fin 4) : Measure (Fin 4) :=
  match ω with
  | 3 => ENNReal.ofReal (229 / 500) • Measure.dirac 0 +
      ENNReal.ofReal (229 / 500) • Measure.dirac 1 + ENNReal.ofReal (21 / 250) • Measure.dirac 3
  | _ => posteriorPredictive tvCounterPrior tvCounterKernel ω

/-- Alternative Markov kernel `M : Kernel (Fin 4) (Fin 4)` strictly beating the posterior
predictive kernel in expected squared total-variation risk. -/
noncomputable def tvAltKernel : Kernel (Fin 4) (Fin 4) where
  toFun := tvAltMeasure
  measurable' := Measurable.of_discrete

instance instIsMarkovKernelTvAltKernel : IsMarkovKernel tvAltKernel := by
  refine ⟨fun ω ↦ ⟨?_⟩⟩
  fin_cases ω
  · simp [tvAltKernel, tvAltMeasure]
  · simp [tvAltKernel, tvAltMeasure]
  · simp [tvAltKernel, tvAltMeasure]
  · change tvAltMeasure 3 Set.univ = 1
    simp only [tvAltMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma tvCounterPrior_singleton (θ : Fin 3) :
    tvCounterPrior {θ} = ENNReal.ofReal (match θ with | 0 => 2 / 5 | 1 => 2 / 5 | 2 => 1 / 5) := by
  fin_cases θ <;>
    · simp only [tvCounterPrior, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff]
      norm_num

private lemma tvCounterKernel_singleton (θ : Fin 3) (ω : Fin 4) :
    tvCounterKernel θ {ω} = ENNReal.ofReal
      (match θ, ω with
       | 0, 0 => 152 / 250 | 0, 1 => 77 / 250 | 0, 2 => 0 | 0, 3 => 21 / 250
       | 1, 0 => 77 / 250 | 1, 1 => 152 / 250 | 1, 2 => 0 | 1, 3 => 21 / 250
       | 2, 0 => 77 / 250 | 2, 1 => 77 / 250 | 2, 2 => 75 / 250 | 2, 3 => 21 / 250) := by
  fin_cases θ <;> fin_cases ω <;>
    · simp only [tvCounterKernel, Kernel.coe_mk, tvCounterMeasure, add_apply, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff]
      norm_num

private lemma tvCounter_postPred_three :
    posteriorPredictive tvCounterPrior tvCounterKernel 3 =
      ENNReal.ofReal (2 / 5) • tvCounterKernel 0 +
      ENNReal.ofReal (2 / 5) • tvCounterKernel 1 +
      ENNReal.ofReal (1 / 5) • tvCounterKernel 2 := by
  have h_marg3 : priorPredictive tvCounterPrior tvCounterKernel {3} =
      ENNReal.ofReal (21 / 250) := by
    rw [priorPredictive_apply tvCounterPrior tvCounterKernel (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_three]
    simp only [tvCounterPrior_singleton, tvCounterKernel_singleton]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
    all_goals norm_num
  have h_post3 : posteriorKernel tvCounterPrior tvCounterKernel 3 = tvCounterPrior := by
    refine Measure.ext_iff_singleton.2 fun θ ↦ ?_
    have hcomp :
        (priorPredictive tvCounterPrior tvCounterKernel ⊗ₘ
          posteriorKernel tvCounterPrior tvCounterKernel) =
        bayesJoint tvCounterPrior tvCounterKernel :=
      compProd_posterior_eq_map_swap
    have heval := congrArg (fun ν : Measure (Fin 4 × Fin 3) ↦ ν ({3} ×ˢ {θ})) hcomp
    rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_four,
      bayesJoint_apply_prod tvCounterPrior tvCounterKernel
        (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_three] at heval
    have h_inter4 : ∀ a b : Fin 4, a ≠ b → ({a} : Set (Fin 4)) ∩ {b} = ∅ :=
      fun _ _ hab ↦ Set.singleton_inter_of_notMem hab
    have h_inter3 : ∀ a b : Fin 3, a ≠ b → ({a} : Set (Fin 3)) ∩ {b} = ∅ :=
      fun _ _ hab ↦ Set.singleton_inter_of_notMem hab
    simp only [Measure.restrict_apply' (measurableSet_singleton _),
      h_inter4 0 3 (by decide), h_inter4 1 3 (by decide), h_inter4 2 3 (by decide),
      Set.inter_self, measure_empty, h_marg3, tvCounterKernel_singleton] at heval
    fin_cases θ <;>
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          mul_zero, zero_add, add_zero, Set.inter_self,
          h_inter3 0 1 (by decide), h_inter3 0 2 (by decide),
          h_inter3 1 0 (by decide), h_inter3 1 2 (by decide),
          h_inter3 2 0 (by decide), h_inter3 2 1 (by decide),
          measure_empty] at heval
        rw [mul_comm (ENNReal.ofReal (21 / 250))] at heval
        exact (ENNReal.mul_left_inj
          (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 21 / 250)).ne'
          ENNReal.ofReal_ne_top).1 heval
  refine Measure.ext_iff_singleton.2 fun ω ↦ ?_
  rw [posteriorPredictive_apply tvCounterPrior tvCounterKernel 3 (measurableSet_singleton ω),
    h_post3, lintegral_fintype, Fin.sum_univ_three]
  fin_cases ω <;>
    · simp only [add_apply, smul_apply, smul_eq_mul, tvCounterPrior_singleton,
        tvCounterKernel_singleton]
      ring

private lemma toReal_linComb3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    (ENNReal.ofReal a₁ * ENNReal.ofReal b₁ + ENNReal.ofReal a₂ * ENNReal.ofReal b₂ +
      ENNReal.ofReal a₃ * ENNReal.ofReal b₃).toReal =
      max a₁ 0 * max b₁ 0 + max a₂ 0 * max b₂ 0 + max a₃ 0 * max b₃ 0 := by
  have h1 : ENNReal.ofReal a₁ * ENNReal.ofReal b₁ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h2 : ENNReal.ofReal a₂ * ENNReal.ofReal b₂ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h3 : ENNReal.ofReal a₃ * ENNReal.ofReal b₃ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h1, h2⟩) h3, ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']

private lemma tvCounter_tvDist_postPred_three (θ : Fin 3) :
    tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel 3) (tvCounterKernel θ) =
      match θ with | 0 => 9 / 50 | 1 => 9 / 50 | 2 => 6 / 25 := by
  rw [tvDistReal_fin_eq_half_sum, tvCounter_postPred_three, Fin.sum_univ_four]
  fin_cases θ <;>
    · simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul, tvCounterKernel_singleton,
        toReal_linComb3, ENNReal.toReal_ofReal']
      norm_num

private lemma tvCounter_tvDist_alt_three (θ : Fin 3) :
    tvDistReal (tvAltKernel 3) (tvCounterKernel θ) =
      match θ with | 0 => 3 / 20 | 1 => 3 / 20 | 2 => 3 / 10 := by
  rw [tvDistReal_fin_eq_half_sum, Fin.sum_univ_four]
  have halt : ∀ ω : Fin 4, (tvAltKernel 3).real {ω} =
      match ω with | 0 => 229 / 500 | 1 => 229 / 500 | 2 => 0 | 3 => 21 / 250 := by
    intro ω
    match ω with
    | 0 => simp [measureReal_def, tvAltKernel, tvAltMeasure]; norm_num
    | 1 => simp [measureReal_def, tvAltKernel, tvAltMeasure]; norm_num
    | 2 => simp [measureReal_def, tvAltKernel, tvAltMeasure]
    | 3 => simp [measureReal_def, tvAltKernel, tvAltMeasure]; norm_num
  fin_cases θ <;>
    · simp [halt, measureReal_def, tvCounterKernel_singleton]
      norm_num

/-- Counterexample showing that the squared total-variation Bayes optimality inequality of
Section 5 (Appendix, lines 474–475) fails on `Θ = Fin 3`, `Ω = Fin 4` with prior `(2/5, 2/5, 1/5)`:
the expected squared total-variation risk of `posteriorPredictive` exceeds that of `tvAltKernel`
by `378 / 3125000`. -/
theorem discrepancy6_counterexample :
    ∫ z : Fin 4 × Fin 3,
        (tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel z.1)
          (tvCounterKernel z.2)) ^ 2 ∂(bayesJoint tvCounterPrior tvCounterKernel) -
      ∫ z : Fin 4 × Fin 3,
        (tvDistReal (tvAltKernel z.1) (tvCounterKernel z.2)) ^ 2
          ∂(bayesJoint tvCounterPrior tvCounterKernel) =
      378 / 3125000 ∧
    ∫ z : Fin 4 × Fin 3,
        (tvDistReal (tvAltKernel z.1) (tvCounterKernel z.2)) ^ 2
          ∂(bayesJoint tvCounterPrior tvCounterKernel) <
      ∫ z : Fin 4 × Fin 3,
        (tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel z.1)
          (tvCounterKernel z.2)) ^ 2 ∂(bayesJoint tvCounterPrior tvCounterKernel) := by
  let joint := bayesJoint tvCounterPrior tvCounterKernel
  have _ : IsProbabilityMeasure joint := by dsimp only [joint]; infer_instance
  have h_int_eq :
      ∀ K : Kernel (Fin 4) (Fin 4),
        ∫ z : Fin 4 × Fin 3, (tvDistReal (K z.1) (tvCounterKernel z.2)) ^ 2 ∂joint =
          ∑ ω : Fin 4, ∑ θ : Fin 3,
            (joint {(ω, θ)}).toReal * (tvDistReal (K ω) (tvCounterKernel θ)) ^ 2 := by
    intro K
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [smul_eq_mul, measureReal_def]
  rw [h_int_eq (posteriorPredictive tvCounterPrior tvCounterKernel), h_int_eq tvAltKernel]
  have h_terms_012 : ∀ ω : Fin 4, ω ≠ 3 →
      (∑ θ : Fin 3, (joint {(ω, θ)}).toReal *
        (tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel ω)
          (tvCounterKernel θ)) ^ 2) =
      ∑ θ : Fin 3, (joint {(ω, θ)}).toReal *
        (tvDistReal (tvAltKernel ω) (tvCounterKernel θ)) ^ 2 := by
    intro ω hω
    fin_cases ω
    · simp [tvAltKernel, tvAltMeasure]
    · simp [tvAltKernel, tvAltMeasure]
    · simp [tvAltKernel, tvAltMeasure]
    · exact absurd rfl hω
  rw [Fin.sum_univ_four, Fin.sum_univ_four,
    h_terms_012 0 (by decide), h_terms_012 1 (by decide), h_terms_012 2 (by decide)]
  have hj0 : (joint {(3, (0 : Fin 3))}).toReal = 42 / 1250 := by
    have hsing : ({(3, (0 : Fin 3))} : Set (Fin 4 × Fin 3)) = {3} ×ˢ {(0 : Fin 3)} := by
      ext p; simp [Prod.ext_iff]
    dsimp only [joint]
    rw [hsing, bayesJoint_apply_prod tvCounterPrior tvCounterKernel
        (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_three]
    simp [tvCounterPrior_singleton, tvCounterKernel_singleton, ENNReal.toReal_mul]
    norm_num
  have hj1 : (joint {(3, (1 : Fin 3))}).toReal = 42 / 1250 := by
    have hsing : ({(3, (1 : Fin 3))} : Set (Fin 4 × Fin 3)) = {3} ×ˢ {(1 : Fin 3)} := by
      ext p; simp [Prod.ext_iff]
    dsimp only [joint]
    rw [hsing, bayesJoint_apply_prod tvCounterPrior tvCounterKernel
        (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_three]
    simp [tvCounterPrior_singleton, tvCounterKernel_singleton, ENNReal.toReal_mul]
    norm_num
  have hj2 : (joint {(3, (2 : Fin 3))}).toReal = 21 / 1250 := by
    have hsing : ({(3, (2 : Fin 3))} : Set (Fin 4 × Fin 3)) = {3} ×ˢ {(2 : Fin 3)} := by
      ext p; simp [Prod.ext_iff]
    dsimp only [joint]
    rw [hsing, bayesJoint_apply_prod tvCounterPrior tvCounterKernel
        (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_fintype, Fin.sum_univ_three]
    simp [tvCounterPrior_singleton, tvCounterKernel_singleton, ENNReal.toReal_mul]
    norm_num
  have hd_post0 :
      tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel 3)
        (tvCounterKernel 0) = 9 / 50 := tvCounter_tvDist_postPred_three 0
  have hd_post1 :
      tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel 3)
        (tvCounterKernel 1) = 9 / 50 := tvCounter_tvDist_postPred_three 1
  have hd_post2 :
      tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel 3)
        (tvCounterKernel 2) = 6 / 25 := tvCounter_tvDist_postPred_three 2
  have hd_alt0 :
      tvDistReal (tvAltKernel 3) (tvCounterKernel 0) = 3 / 20 :=
    tvCounter_tvDist_alt_three 0
  have hd_alt1 :
      tvDistReal (tvAltKernel 3) (tvCounterKernel 1) = 3 / 20 :=
    tvCounter_tvDist_alt_three 1
  have hd_alt2 :
      tvDistReal (tvAltKernel 3) (tvCounterKernel 2) = 3 / 10 :=
    tvCounter_tvDist_alt_three 2
  have h_sum_post :
      (∑ θ : Fin 3, (joint {(3, θ)}).toReal *
        (tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel 3)
          (tvCounterKernel θ)) ^ 2) = 9828 / 3125000 := by
    rw [Fin.sum_univ_three, hj0, hj1, hj2, hd_post0, hd_post1, hd_post2]
    norm_num
  have h_sum_alt :
      (∑ θ : Fin 3, (joint {(3, θ)}).toReal *
        (tvDistReal (tvAltKernel 3) (tvCounterKernel θ)) ^ 2) = 9450 / 3125000 := by
    rw [Fin.sum_univ_three, hj0, hj1, hj2, hd_alt0, hd_alt1, hd_alt2]
    norm_num
  have hdiff :
      (∑ θ : Fin 3, (joint {(3, θ)}).toReal *
        (tvDistReal (posteriorPredictive tvCounterPrior tvCounterKernel 3)
          (tvCounterKernel θ)) ^ 2) -
      (∑ θ : Fin 3, (joint {(3, θ)}).toReal *
        (tvDistReal (tvAltKernel 3) (tvCounterKernel θ)) ^ 2) = 378 / 3125000 := by
    rw [h_sum_post, h_sum_alt]
    norm_num
  refine ⟨by linarith, by linarith⟩

/-- Countable-partition $\ell^2$ Bayes optimality of the posterior predictive distribution: for
every sequence of pairwise disjoint measurable events `(A k)_{k : ℕ}` and every Markov kernel
`M : Kernel Ω Ω`, the posterior predictive kernel minimizes expected squared $\ell^2$-partition
distance under `bayesJoint Q P`. -/
theorem integral_tsum_sq_sub_posteriorPredictive_le {Θ Ω : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Ω]
    (Q : Measure Θ) (P : Kernel Θ Ω) [IsFiniteMeasure Q] [IsMarkovKernel P]
    {A : ℕ → Set Ω} (hA : ∀ k : ℕ, MeasurableSet (A k))
    (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (M : Kernel Ω Ω) [IsMarkovKernel M] :
    ∫ z : Ω × Θ,
        (∑' k : ℕ, ((posteriorPredictive Q P z.1).real (A k) - (P z.2).real (A k)) ^ 2)
          ∂(bayesJoint Q P) ≤
      ∫ z : Ω × Θ,
        (∑' k : ℕ, ((M z.1).real (A k) - (P z.2).real (A k)) ^ 2)
          ∂(bayesJoint Q P) := by
  have h_bound_kernel : ∀ (K : Kernel Ω Ω) [IsMarkovKernel K] (z : Ω × Θ),
      Summable (fun k : ℕ ↦ ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2) ∧
      (∑' k : ℕ, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2) ≤ 4 := by
    intro K _ z
    have h_partial : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2 ≤ 4 := by
      intro N
      have h_sq_le : ∀ k : ℕ,
          ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2 ≤
            2 * ((K z.1).real (A k) + (P z.2).real (A k)) := fun k ↦ by
        have h1 : 0 ≤ (K z.1).real (A k) := measureReal_nonneg
        have h2 : (K z.1).real (A k) ≤ 1 := measureReal_le_one
        have h3 : 0 ≤ (P z.2).real (A k) := measureReal_nonneg
        have h4 : (P z.2).real (A k) ≤ 1 := measureReal_le_one
        nlinarith [sq_nonneg ((K z.1).real (A k) + (P z.2).real (A k))]
      calc
        ∑ k ∈ Finset.range N, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2
            ≤ ∑ k ∈ Finset.range N, 2 * ((K z.1).real (A k) + (P z.2).real (A k)) :=
          Finset.sum_le_sum fun k _ ↦ h_sq_le k
        _ = 2 * ((∑ k ∈ Finset.range N, (K z.1).real (A k)) +
              (∑ k ∈ Finset.range N, (P z.2).real (A k))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 2 * ((K z.1).real (⋃ k ∈ Finset.range N, A k) +
              (P z.2).real (⋃ k ∈ Finset.range N, A k)) := by
          rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hA k),
            measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hA k)]
        _ ≤ 2 * (1 + 1) := by
          gcongr <;> exact measureReal_le_one
        _ = 4 := by norm_num
    refine ⟨summable_of_sum_range_le (c := 4) (fun _ ↦ sq_nonneg _) h_partial, ?_⟩
    exact Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) h_partial
  have h_term_int : ∀ (K : Kernel Ω Ω) [IsMarkovKernel K] (k : ℕ),
      Integrable (fun z : Ω × Θ ↦ ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2)
        (bayesJoint Q P) := by
    intro K _ k
    have hmeas : Measurable (fun z : Ω × Θ ↦ ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2) :=
      (((K.measurable_coe (hA k)).ennreal_toReal.comp measurable_fst).sub
        ((P.measurable_coe (hA k)).ennreal_toReal.comp measurable_snd)).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ (K z.1).real (A k) := measureReal_nonneg
    have h2 : (K z.1).real (A k) ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ (P z.2).real (A k) := measureReal_nonneg
    have h4 : (P z.2).real (A k) ≤ 1 := measureReal_le_one
    nlinarith
  have h_sum_int : ∀ (K : Kernel Ω Ω) [IsMarkovKernel K],
      Summable (fun k : ℕ ↦
        ∫ z : Ω × Θ, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2 ∂(bayesJoint Q P)) := by
    intro K _
    have h_range_int : ∀ N : ℕ,
        Integrable (fun z : Ω × Θ ↦
          ∑ k ∈ Finset.range N, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2)
          (bayesJoint Q P) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (h_term_int K m)
    refine summable_of_sum_range_le (c := 4 * (bayesJoint Q P).real Set.univ)
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_
    have h_fin_eq : ∑ k ∈ Finset.range N,
        ∫ z : Ω × Θ, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2 ∂(bayesJoint Q P) =
        ∫ z : Ω × Θ, ∑ k ∈ Finset.range N, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2
          ∂(bayesJoint Q P) := by
      induction N with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        rw [ih, integral_add (h_range_int m) (h_term_int K m)]
    rw [h_fin_eq]
    calc
      ∫ z : Ω × Θ, ∑ k ∈ Finset.range N, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2
          ∂(bayesJoint Q P)
          ≤ ∫ _ : Ω × Θ, (4 : ℝ) ∂(bayesJoint Q P) := by
        refine integral_mono (h_range_int N) (integrable_const 4) fun z ↦ ?_
        exact (h_bound_kernel K z).2.trans'
          ((h_bound_kernel K z).1.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _))
      _ = 4 * (bayesJoint Q P).real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]
  have h_tsum_eq : ∀ (K : Kernel Ω Ω) [IsMarkovKernel K],
      ∫ z : Ω × Θ, (∑' k : ℕ, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2)
          ∂(bayesJoint Q P) =
        ∑' k : ℕ, ∫ z : Ω × Θ, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2
          ∂(bayesJoint Q P) := by
    intro K _
    refine integral_tsum (fun k ↦ (h_term_int K k).aestronglyMeasurable) ?_
    have h_enorm : (∑' k : ℕ, ∫⁻ z : Ω × Θ,
        ‖((K z.1).real (A k) - (P z.2).real (A k)) ^ 2‖ₑ ∂(bayesJoint Q P)) =
        ∑' k : ℕ, ENNReal.ofReal
          (∫ z : Ω × Θ, ((K z.1).real (A k) - (P z.2).real (A k)) ^ 2 ∂(bayesJoint Q P)) := by
      congr 1; ext k
      rw [ofReal_integral_eq_lintegral_ofReal (h_term_int K k) (ae_of_all _ fun _ ↦ sq_nonneg _)]
      congr 1; ext z
      exact Real.eNorm_of_nonneg (sq_nonneg _)
    rw [h_enorm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (h_sum_int K)]
    exact ENNReal.ofReal_ne_top
  rw [h_tsum_eq (posteriorPredictive Q P), h_tsum_eq M]
  exact Summable.tsum_le_tsum (fun k ↦ integral_sq_sub_posteriorPredictive_event_le Q P (hA k) M)
    (h_sum_int (posteriorPredictive Q P)) (h_sum_int M)

end Discrepancy6

end Papers.arxiv_2207_09573
