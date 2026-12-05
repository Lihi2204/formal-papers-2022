module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding

/-!
# Gaussian Maximal Tail Inequalities and Product Representation

Probability and analytic helper results used in the upper-bound rate analysis for the Fréchet
least-squares isotonic estimator in Section 3 / Corollary 3.2 of `arXiv:2206.01447v1`:
1. **Product Gaussian representation** (`uniformUnitSampleMeasure`,
   `isotonicSampleLaw_one_eq_map_prod_gaussian`): decomposes `isotonicSampleLaw N 1 T₀ hT₀` as the
   pushforward of `uniformUnitSampleMeasure N × stdGaussianProdMeasure N` along
   `(X, Z) ↦ (X_i, T₀(X_i) + Z_i)`.
2. **Lévy reflection maximal inequality and Gaussian sum tail** (`levy_maximal_ineq_sum`,
   `gaussianReal_symm_neg`, `sum_stdGaussian_tail_le`): maximal tail bound for partial sums of
   independent symmetric real random variables via reflection on the first-hitting time, paired with
   the Gaussian Chernoff tail bound `exp (-a ^ 2 / (2 * n))`.
3. **Dyadic reversed-average Gaussian maximal tail bound** (`reversed_avg_gaussian_tail`):
   bounds `P(∃ m ∈ [k, M], (1/m) ∑_{j < m} Z_j > t / 2) ≤ 34 * exp (-k * t ^ 2 / 16)`.
4. **Binomial exponential expectation and level-set integral** (`expect_exp_binomial_indicator_le`,
   `one_sub_exp_neg_ge_of_le_one`, `integral_min_one_inv_cube_le`): expectation bound over `X_i`
   and the `O(N^{-2/3})` tail integral bound.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `uniformUnitSampleMeasure`, `isProbabilityMeasure_uniformUnitSampleMeasure`,
  `isotonicSampleLaw_one_eq_map_prod_gaussian`: product representation of `isotonicSampleLaw`.
- `levy_maximal_ineq_sum`, `gaussianReal_symm_neg`, `sum_stdGaussian_tail_le`: Lévy's reflection
  maximal inequality and standard Gaussian sum tail bound.
- `reversed_avg_gaussian_tail`: dyadic maximal inequality for running averages of i.i.d. standard
  Gaussians.
- `expect_exp_binomial_indicator_le`, `one_sub_exp_neg_ge_of_le_one`,
  `integral_min_one_inv_cube_le`: binomial exponential expectation and `N ^ (-2/3)` integral bound.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

/-! ### 1. Product Gaussian Representation of `isotonicSampleLaw` -/

section ProductRepresentation

/-- The i.i.d. uniform probability measure `Unif([0, 1])^{\otimes N}` on
`Fin N → DomainInterval 0 1`. -/
@[expose] def uniformUnitSampleMeasure (N : ℕ) : Measure (Fin N → DomainInterval 0 1) :=
  Measure.pi fun _ : Fin N ↦ unitIntervalUniform

/-- Definitional expansion of `uniformUnitSampleMeasure`. -/
theorem uniformUnitSampleMeasure_def (N : ℕ) :
    uniformUnitSampleMeasure N = Measure.pi fun _ : Fin N ↦ unitIntervalUniform :=
  rfl

/-- `uniformUnitSampleMeasure N` is a probability measure. -/
scoped instance isProbabilityMeasure_uniformUnitSampleMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformUnitSampleMeasure N) := by
  rw [uniformUnitSampleMeasure_def]
  infer_instance

private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Fin n → Measure E} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → E, ∏ i : Fin n, f i (x i) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, Measure.pi_empty_univ]
  | succ n ih =>
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
    calc
      ∫⁻ x : Fin (n + 1) → E, ∏ i : Fin (n + 1), f i (x i) ∂(Measure.pi μ)
          = ∫⁻ p : E × (Fin n → E), f 0 p.1 * ∏ i : Fin n, f (Fin.succ i) (p.2 i)
              ∂((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
            rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
            refine lintegral_congr fun p ↦ ?_
            simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove,
              Fin.cons_zero, Fin.cons_succ, cast_eq]
      _ = (∫⁻ x, f 0 x ∂(μ 0)) *
            ∫⁻ y : Fin n → E, ∏ i : Fin n, f (Fin.succ i) (y i)
              ∂(Measure.pi fun i : Fin n ↦ μ i.succ) :=
            lintegral_prod_mul (hf 0).aemeasurable
              (Finset.measurable_prod Finset.univ fun (i : Fin n) _ ↦
                (hf (Fin.succ i)).comp (measurable_pi_apply i)).aemeasurable
      _ = (∫⁻ x, f 0 x ∂(μ 0)) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
            rw [ih fun i ↦ hf i.succ]
      _ = ∏ i : Fin (n + 1), ∫⁻ x, f i x ∂(μ i) :=
            (Fin.prod_univ_succ fun i ↦ ∫⁻ x, f i x ∂(μ i)).symm

/-- Representation of the `N`-sample Gaussian isotonic regression law with unit noise variance as
the pushforward of `uniformUnitSampleMeasure N × stdGaussianProdMeasure N` via
`(X, Z) ↦ fun i ↦ (X i, T₀ (X i) + Z i)`. -/
theorem isotonicSampleLaw_one_eq_map_prod_gaussian (N : ℕ)
    {T₀ : DomainInterval 0 1 → DomainInterval 0 1} (hT₀ : Measurable T₀) :
    isotonicSampleLaw N 1 T₀ hT₀ =
      ((uniformUnitSampleMeasure N).prod (stdGaussianProdMeasure N)).map
        (fun p : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) ↦
          fun i ↦ (p.1 i, (T₀ (p.1 i) : ℝ) + p.2 i)) := by
  let φ : (Fin N → DomainInterval 0 1) × (Fin N → ℝ) → (Fin N → DomainInterval 0 1 × ℝ) :=
    fun p i ↦ (p.1 i, (T₀ (p.1 i) : ℝ) + p.2 i)
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i |>.comp measurable_fst).prodMk
        (((continuous_subtype_val.measurable.comp hT₀).comp
          (measurable_pi_apply i |>.comp measurable_fst)).add
          (measurable_pi_apply i |>.comp measurable_snd))
  change Measure.pi (fun _ : Fin N ↦ isotonicPairLaw 1 T₀ hT₀) = _
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hφ)]
  have hslice : ∀ x : Fin N → DomainInterval 0 1,
      stdGaussianProdMeasure N (Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin N, gaussianCondKernel 1 T₀ hT₀ (x i) (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i : Fin N ↦ {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i} := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, φ]
    have hpi : stdGaussianProdMeasure N
        (Set.univ.pi fun i : Fin N ↦ {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i}) =
        ∏ i : Fin N, gaussianReal 0 1 {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i} :=
      Measure.pi_pi _ _
    rw [hpre, hpi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hpre_i : {z : ℝ | (x i, (T₀ (x i) : ℝ) + z) ∈ s i} =
        ((T₀ (x i) : ℝ) + ·) ⁻¹' (Prod.mk (x i) ⁻¹' s i) := rfl
    rw [hpre_i, ← Measure.map_apply (measurable_const_add _) (measurable_prodMk_left (hs i)),
      gaussianReal_map_const_add, zero_add]
    rfl
  simp_rw [hslice]
  rw [uniformUnitSampleMeasure_def, lintegral_fin_nat_prod_eq_prod
    (fun i ↦ ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.compProd_apply (hs i)).symm

end ProductRepresentation

/-! ### 2. Lévy Reflection Maximal Inequality and Gaussian Sum Tail -/

section LevyAndGaussianTail

private lemma map_neg_finset_sum_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {Z : Fin n → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z μ)
    (hZ_symm : ∀ j, Measure.map (fun ω ↦ -(Z j ω)) μ = Measure.map (Z j) μ)
    (T : Finset (Fin n)) :
    Measure.map (fun ω ↦ -(∑ j ∈ T, Z j ω)) μ = Measure.map (fun ω ↦ ∑ j ∈ T, Z j ω) μ := by
  let Zneg : Fin n → Ω → ℝ := fun j ω ↦ -(Z j ω)
  have hZ_neg_meas : ∀ j, Measurable (Zneg j) := fun j ↦ measurable_neg.comp (hZ_meas j)
  have hmap_vec : μ.map (fun ω j ↦ Zneg j ω) = μ.map (fun ω j ↦ Z j ω) := by
    rw [(hZ_indep.comp (fun _ z ↦ -z) (fun _ ↦ measurable_neg)).map_fun_eq_pi_map
        (fun j ↦ (hZ_neg_meas j).aemeasurable),
      hZ_indep.map_fun_eq_pi_map (fun j ↦ (hZ_meas j).aemeasurable)]
    congr 1; ext1 j; exact hZ_symm j
  let g : (Fin n → ℝ) → ℝ := fun v ↦ ∑ j ∈ T, v j
  have hg : Measurable g := Finset.measurable_sum T fun j _ ↦ measurable_pi_apply j
  have hpush := congrArg (Measure.map g) hmap_vec
  rw [Measure.map_map hg (measurable_pi_iff.mpr hZ_neg_meas),
    Measure.map_map hg (measurable_pi_iff.mpr hZ_meas)] at hpush
  have hcomp_neg : (g ∘ fun ω j ↦ Zneg j ω) = fun ω ↦ -(∑ j ∈ T, Z j ω) := by
    ext ω; simp only [Function.comp_apply, g, Zneg, Finset.sum_neg_distrib]
  exact hcomp_neg ▸ hpush

private lemma half_le_measureReal_nonneg_of_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R : Ω → ℝ} (hR : Measurable R)
    (hR_symm : Measure.map (fun ω ↦ -(R ω)) μ = Measure.map R μ) :
    (1 : ℝ) / 2 ≤ μ.real {ω | 0 ≤ R ω} := by
  have h_eq : μ.real {ω | R ω ≤ 0} = μ.real {ω | 0 ≤ R ω} := by
    have hset : {ω | R ω ≤ 0} = (fun ω ↦ -(R ω)) ⁻¹' Set.Ici 0 := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, neg_nonneg]
    have hmap1 : μ ((fun ω ↦ -(R ω)) ⁻¹' Set.Ici 0) =
        Measure.map (fun ω ↦ -(R ω)) μ (Set.Ici 0) :=
      (Measure.map_apply (measurable_neg.comp hR) measurableSet_Ici).symm
    rw [hset, show {ω | 0 ≤ R ω} = R ⁻¹' Set.Ici 0 from rfl, measureReal_def, measureReal_def,
      hmap1, hR_symm, Measure.map_apply hR measurableSet_Ici]
  have h1 : (1 : ℝ) ≤ μ.real {ω | 0 ≤ R ω} * 2 := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real ({ω | R ω ≤ 0} ∪ {ω | 0 ≤ R ω}) :=
            measureReal_mono (fun ω _ ↦ le_total (R ω) 0)
      _ ≤ μ.real {ω | R ω ≤ 0} + μ.real {ω | 0 ≤ R ω} := measureReal_union_le _ _
      _ = μ.real {ω | 0 ≤ R ω} * 2 := by rw [h_eq, ← mul_two]
  exact div_le_of_le_mul₀ (by norm_num) measureReal_nonneg h1

private lemma levy_first_hit_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Fin n → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z μ)
    (hZ_symm : ∀ j, Measure.map (fun ω ↦ -(Z j ω)) μ = Measure.map (Z j) μ)
    (a : ℝ) (m : Fin n) :
    let S : Fin n → Ω → ℝ := fun k ω ↦ ∑ j : Fin n, if (j : ℕ) ≤ (k : ℕ) then Z j ω else 0
    let A : Set Ω := {ω | a < S m ω ∧ ∀ k : Fin n, (k : ℕ) < (m : ℕ) → S k ω ≤ a}
    μ.real A ≤ 2 * μ.real (A ∩ {ω | a < ∑ j : Fin n, Z j ω}) := by
  classical
  intro S A
  let P : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ (m : ℕ)
  let Q : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (m : ℕ) < (j : ℕ)
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun j hjP hjQ ↦
    absurd (Finset.mem_filter.mp hjQ).2 (not_lt_of_ge (Finset.mem_filter.mp hjP).2)
  have hPQ_univ : P ∪ Q = Finset.univ := by
    ext j; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_or_gt (j : ℕ) (m : ℕ)
  let R : Ω → ℝ := fun ω ↦ ∑ j ∈ Q, Z j ω
  have hSR_eq : ∀ ω, S m ω + R ω = ∑ j : Fin n, Z j ω := fun ω ↦ by
    have hSm : S m ω = ∑ j ∈ P, Z j ω := by simp only [S, P, Finset.sum_filter]
    rw [hSm]; change (∑ j ∈ P, Z j ω) + (∑ j ∈ Q, Z j ω) = ∑ j : Fin n, Z j ω
    rw [← Finset.sum_union hPQ, hPQ_univ]
  let B : Set (P → ℝ) := {v | a < (∑ j : P, v j) ∧
    ∀ k : Fin n, (k : ℕ) < (m : ℕ) →
      (∑ j : P, if (j.1 : ℕ) ≤ (k : ℕ) then v j else 0) ≤ a}
  have hB_meas : MeasurableSet B := by
    have hset : B = {v : P → ℝ | a < ∑ j : P, v j} ∩
        ⋂ k : Fin n, {v : P → ℝ | (k : ℕ) < (m : ℕ) →
          (∑ j : P, if (j.1 : ℕ) ≤ (k : ℕ) then v j else 0) ≤ a} := by
      ext v; simp only [B, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    refine (measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)).inter
      (MeasurableSet.iInter fun k ↦ ?_)
    by_cases hk : (k : ℕ) < (m : ℕ)
    · simp only [hk, forall_true_left]
      exact measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦ by
        split_ifs
        · exact measurable_pi_apply j
        · exact measurable_const) measurable_const
    · simp only [hk, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]
  have hA_pre : A = (fun ω (j : P) ↦ Z j.1 ω) ⁻¹' B := by
    ext ω
    have hSm : S m ω = ∑ j : P, Z j.1 ω := by
      rw [Finset.sum_coe_sort P (fun j ↦ Z j ω)]; exact (Finset.sum_filter _ _).symm
    have hSk : ∀ k : Fin n, (k : ℕ) < (m : ℕ) →
        S k ω = ∑ j : P, if (j.1 : ℕ) ≤ (k : ℕ) then Z j.1 ω else 0 := fun k hk ↦ by
      rw [Finset.sum_coe_sort P (fun j ↦ if (j : ℕ) ≤ (k : ℕ) then Z j ω else 0)]
      exact (Finset.sum_subset (Finset.subset_univ P) fun j _ hjP ↦
        ite_eq_right_iff.mpr fun hjk ↦
          False.elim (hjP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk.trans hk.le⟩))).symm
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [← hSm], fun k hk ↦ by rw [← hSk k hk]; exact h2 k hk⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rwa [hSm], fun k hk ↦ by rw [hSk k hk]; exact h2 k hk⟩⟩
  let g : (Q → ℝ) → ℝ := fun w ↦ ∑ j : Q, w j
  have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hR_pre : {ω | 0 ≤ R ω} = (fun ω (j : Q) ↦ Z j.1 ω) ⁻¹' (g ⁻¹' Set.Ici 0) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, R, g]
    rw [Finset.sum_coe_sort Q (fun j ↦ Z j ω)]
  have hind_meas : μ (A ∩ {ω | 0 ≤ R ω}) = μ A * μ {ω | 0 ≤ R ω} := by
    rw [hA_pre, hR_pre]
    exact (hZ_indep.indepFun_finset P Q hPQ hZ_meas).measure_inter_preimage_eq_mul
      B (g ⁻¹' Set.Ici 0) hB_meas (measurableSet_Ici.preimage hg_meas)
  have hind_real : μ.real (A ∩ {ω | 0 ≤ R ω}) = μ.real A * μ.real {ω | 0 ≤ R ω} := by
    rw [measureReal_def, measureReal_def, measureReal_def, hind_meas, ENNReal.toReal_mul]
  have h_half : (1 : ℝ) / 2 ≤ μ.real {ω | 0 ≤ R ω} :=
    half_le_measureReal_nonneg_of_symm (Finset.measurable_sum Q fun j _ ↦ hZ_meas j)
      (map_neg_finset_sum_eq hZ_meas hZ_indep hZ_symm Q)
  have hsub : A ∩ {ω | 0 ≤ R ω} ⊆ A ∩ {ω | a < ∑ j : Fin n, Z j ω} := by
    rintro ω ⟨hωA, hωR⟩
    refine ⟨hωA, ?_⟩
    change a < ∑ j : Fin n, Z j ω
    rw [← hSR_eq ω]
    exact hωA.1.trans_le (le_add_of_nonneg_right hωR)
  have hle : μ.real A * (1 / 2) ≤ μ.real (A ∩ {ω | a < ∑ j : Fin n, Z j ω}) := by
    have h1 := mul_le_mul_of_nonneg_left h_half (measureReal_nonneg (μ := μ) (s := A))
    rw [← hind_real] at h1
    exact h1.trans (measureReal_mono hsub)
  rw [mul_one_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm] at hle
  exact hle

/-- **Lévy's reflection maximal inequality** for partial sums of mutually independent symmetric
real-valued random variables. -/
theorem levy_maximal_ineq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Fin n → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z μ)
    (hZ_symm : ∀ j, Measure.map (fun ω ↦ -(Z j ω)) μ = Measure.map (Z j) μ) (a : ℝ) :
    μ.real {ω | ∃ m : Fin n, a < ∑ j : Fin n, if (j : ℕ) ≤ (m : ℕ) then Z j ω else 0} ≤
      2 * μ.real {ω | a < ∑ j : Fin n, Z j ω} := by
  classical
  let S : Fin n → Ω → ℝ := fun m ω ↦ ∑ j : Fin n, if (j : ℕ) ≤ (m : ℕ) then Z j ω else 0
  let Sfull : Ω → ℝ := fun ω ↦ ∑ j : Fin n, Z j ω
  let A : Fin n → Set Ω := fun m ↦ {ω | a < S m ω ∧ ∀ k : Fin n, (k : ℕ) < (m : ℕ) → S k ω ≤ a}
  have hS_meas : ∀ m, Measurable (S m) := fun m ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ by
      split_ifs
      · exact hZ_meas j
      · exact measurable_const
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ by
    have hset : A m = {ω | a < S m ω} ∩ ⋂ k : Fin n, {ω | (k : ℕ) < (m : ℕ) → S k ω ≤ a} := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    refine (measurableSet_lt measurable_const (hS_meas m)).inter (MeasurableSet.iInter fun k ↦ ?_)
    by_cases hk : (k : ℕ) < (m : ℕ)
    · simp only [hk, forall_true_left]; exact measurableSet_le (hS_meas k) measurable_const
    · simp only [hk, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun m₁ m₂ hm ↦
    Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ by
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hm) with hlt | hlt
      · exact absurd hω₁.1 (not_lt_of_ge (hω₂.2 m₁ hlt))
      · exact absurd hω₂.1 (not_lt_of_ge (hω₁.2 m₂ hlt))
  have hE_eq : {ω | ∃ m : Fin n, a < S m ω} = ⋃ m : Fin n, A m := by
    ext ω; constructor
    · rintro ⟨m₀, hm₀⟩
      let s := Finset.univ.filter fun m : Fin n ↦ a < S m ω
      have hs : s.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
      refine Set.mem_iUnion.mpr ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, fun k hk ↦ ?_⟩
      by_contra hgt; push Not at hgt
      exact absurd hk (not_lt_of_ge (Fin.le_def.mp
        (s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))))
    · rintro ⟨_, ⟨m, rfl⟩, hm⟩; exact ⟨m, hm.1⟩
  have hInter_disj : Pairwise (Function.onFun Disjoint fun m ↦ A m ∩ {ω | a < Sfull ω}) :=
    fun _ _ hm ↦ (hA_disj hm).mono Set.inter_subset_left Set.inter_subset_left
  have hInter_meas : ∀ m, MeasurableSet (A m ∩ {ω | a < Sfull ω}) := fun m ↦
    (hA_meas m).inter (measurableSet_lt measurable_const
      (Finset.measurable_sum Finset.univ fun j _ ↦ hZ_meas j))
  calc μ.real {ω | ∃ m : Fin n, a < S m ω}
      = ∑ m : Fin n, μ.real (A m) := by rw [hE_eq, measureReal_iUnion_fintype hA_disj hA_meas]
    _ ≤ ∑ m : Fin n, 2 * μ.real (A m ∩ {ω | a < Sfull ω}) :=
          Finset.sum_le_sum fun m _ ↦ levy_first_hit_bound hZ_meas hZ_indep hZ_symm a m
    _ = 2 * μ.real (⋃ m : Fin n, A m ∩ {ω | a < Sfull ω}) := by
          rw [← Finset.mul_sum, measureReal_iUnion_fintype hInter_disj hInter_meas]
    _ ≤ 2 * μ.real {ω | a < Sfull ω} :=
          mul_le_mul_of_nonneg_left
            (measureReal_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)) (by norm_num)

/-- Symmetry of the standard normal distribution `gaussianReal 0 1` under negation. -/
theorem gaussianReal_symm_neg :
    Measure.map (fun z : ℝ ↦ -z) (gaussianReal 0 1) = gaussianReal 0 1 := by
  simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)

/-- Chernoff tail bound for the sum of `n` mutually independent standard Gaussian random
variables. -/
theorem sum_stdGaussian_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Fin n → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ j, Measure.map (Z j) μ = gaussianReal 0 1) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a < ∑ j : Fin n, Z j ω} ≤ Real.exp (-(a ^ 2 / (2 * (n : ℝ)))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {ω | a < ∑ j : Fin 0, Z j ω} = ∅ := by
      ext ω
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_lt]
      exact ha
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · let t : ℝ := a / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h_int_j : ∀ j : Fin n, Integrable (fun ω ↦ Real.exp (t * Z j ω)) μ := fun j ↦ by
      refine (integrable_map_measure (Real.measurable_exp.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
        (hZ_meas j).aemeasurable).mp ?_
      rw [hZ_law j]; exact integrable_exp_mul_gaussianReal t
    have h_int_sum : Integrable (fun ω ↦ Real.exp (t * ∑ j : Fin n, Z j ω)) μ := by
      have h_eq : (fun ω ↦ Real.exp (t * (∑ j ∈ Finset.univ, Z j) ω)) =
          fun ω ↦ Real.exp (t * ∑ j : Fin n, Z j ω) := by
        ext ω; simp only [Finset.sum_apply]
      exact h_eq ▸ hZ_indep.integrable_exp_mul_sum hZ_meas (s := Finset.univ) fun j _ ↦ h_int_j j
    have hmgf_sum : mgf (fun ω ↦ ∑ j : Fin n, Z j ω) μ t =
        Real.exp ((n : ℝ) * (t ^ 2 / 2)) := by
      have hfn : (fun ω ↦ ∑ j : Fin n, Z j ω) = ∑ j : Fin n, Z j :=
        funext fun ω ↦ by simp only [Finset.sum_apply]
      have h2 : ∀ j : Fin n, mgf (Z j) μ t = Real.exp (t ^ 2 / 2) := fun j ↦ by
        rw [mgf_gaussianReal ⟨(hZ_meas j).aemeasurable, hZ_law j⟩ t]
        simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
      rw [hfn, hZ_indep.mgf_sum hZ_meas Finset.univ]
      simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    calc μ.real {ω | a < ∑ j : Fin n, Z j ω}
        ≤ μ.real {ω | a ≤ ∑ j : Fin n, Z j ω} :=
            measureReal_mono fun _ (h : a < _) ↦ le_of_lt h
      _ ≤ Real.exp (-t * a) * mgf (fun ω ↦ ∑ j : Fin n, Z j ω) μ t :=
            measure_ge_le_exp_mul_mgf a (div_nonneg ha hn_pos.le) h_int_sum
      _ = Real.exp (-t * a + (n : ℝ) * (t ^ 2 / 2)) := by rw [hmgf_sum, ← Real.exp_add]
      _ = Real.exp (-(a ^ 2 / (2 * (n : ℝ)))) := by
            congr 1; dsimp only [t]; field_simp [hn_pos.ne']; ring

end LevyAndGaussianTail

/-! ### 3. Dyadic Reversed-Average Gaussian Maximal Tail Bound -/

section ReversedAvgGaussianTail

private lemma reversed_avg_block_bound {M : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M)
    {t : ℝ} (ht : 0 < t) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin M → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ j, Measure.map (Z j) μ = gaussianReal 0 1) (r : ℕ) :
    μ.real {ω | ∃ m : ℕ, 2 ^ r * k ≤ m ∧ m < 2 ^ (r + 1) * k ∧
      m ≤ M ∧ t / 2 < (∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0) / (m : ℝ)} ≤
      2 * (Real.exp (-((k : ℝ) * t ^ 2 / 16))) ^ (r + 1) := by
  let n := min M (2 ^ (r + 1) * k)
  have hn_le_M : n ≤ M := min_le_left M _
  have hn_pos : 1 ≤ n :=
    le_min (hk.trans hkM) (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by norm_num)) hk)
  let W : Fin n → Ω → ℝ := fun j ω ↦ Z (Fin.castLE hn_le_M j) ω
  have hW_meas : ∀ j, Measurable (W j) := fun j ↦ hZ_meas _
  have hW_indep : iIndepFun W μ := hZ_indep.precomp (Fin.castLE_injective hn_le_M)
  have hW_law : ∀ j, Measure.map (W j) μ = gaussianReal 0 1 := fun j ↦ hZ_law _
  have hW_symm : ∀ j, Measure.map (fun ω ↦ -(W j ω)) μ = Measure.map (W j) μ := fun j ↦ by
    have hcomp : (fun ω ↦ -(W j ω)) = (fun z : ℝ ↦ -z) ∘ W j := rfl
    rw [hcomp, ← Measure.map_map measurable_neg (hW_meas j), hW_law j, gaussianReal_symm_neg]
  let a_r : ℝ := ((2 : ℝ) ^ r * (k : ℝ)) * t / 2
  have ha_r : 0 ≤ a_r :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) r) (Nat.cast_nonneg k)) ht.le)
      (by norm_num)
  have hEblk_sub :
      {ω | ∃ m : ℕ, 2 ^ r * k ≤ m ∧ m < 2 ^ (r + 1) * k ∧ m ≤ M ∧
        t / 2 < (∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0) / (m : ℝ)} ⊆
      {ω | ∃ m' : Fin n, a_r < ∑ j : Fin n, if (j : ℕ) ≤ (m' : ℕ) then W j ω else 0} := by
    rintro ω ⟨m, hlow, hhigh, hmM, hineq⟩
    have hm_pos : 1 ≤ m :=
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by norm_num)) hk).trans hlow
    have hm_le_n : m ≤ n := le_min hmM hhigh.le
    refine ⟨⟨m - 1, (Nat.sub_lt hm_pos zero_lt_one).trans_le hm_le_n⟩, ?_⟩
    have hsum_eq :
        (∑ j : Fin n, if (j : ℕ) ≤ m - 1 then W j ω else 0) =
          ∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0 := by
      have hfin_lt : ∀ j : ℕ, (j ≤ m - 1 ↔ j < m) := fun j ↦
        ⟨fun hj ↦ Nat.lt_of_le_pred hm_pos hj, fun hj ↦ Nat.le_pred_of_lt hj⟩
      calc (∑ j : Fin n, if (j : ℕ) ≤ m - 1 then W j ω else 0)
          = ∑ j ∈ (Finset.univ.image (Fin.castLE hn_le_M) : Finset (Fin M)),
              if (j : ℕ) < m then Z j ω else 0 := by
            rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hn_le_M h)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [W, hfin_lt (j : ℕ), Fin.val_castLE]
        _ = ∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
            have hj_ge : n ≤ (j : ℕ) := by
              by_contra hlt; push Not at hlt
              exact hj_not (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
            simp only [not_lt_of_ge (hm_le_n.trans hj_ge), ↓reduceIte]
    rw [hsum_eq]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_ge_r : (2 : ℝ) ^ r * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlow
    have hmul : (m : ℝ) * (t / 2) < ∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0 := by
      rw [mul_comm]; exact (lt_div_iff₀ hm_pos_r).mp hineq
    calc a_r = ((2 : ℝ) ^ r * (k : ℝ)) * (t / 2) := by ring
      _ ≤ (m : ℝ) * (t / 2) := mul_le_mul_of_nonneg_right hm_ge_r (div_nonneg ht.le (by norm_num))
      _ < ∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0 := hmul
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_le_r : (n : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (k : ℝ) := by exact_mod_cast min_le_right M _
  have hr_le_pow : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hexp_le : ((r + 1 : ℕ) : ℝ) * ((k : ℝ) * t ^ 2 / 16) ≤ a_r ^ 2 / (2 * (n : ℝ)) := by
    have hstep1 : ((r + 1 : ℕ) : ℝ) * ((k : ℝ) * t ^ 2 / 16) ≤
        (2 : ℝ) ^ r * ((k : ℝ) * t ^ 2 / 16) :=
      mul_le_mul_of_nonneg_right hr_le_pow
        (div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg t)) (by norm_num))
    have hstep2 : (2 : ℝ) ^ r * ((k : ℝ) * t ^ 2 / 16) =
        a_r ^ 2 / (2 * ((2 : ℝ) ^ (r + 1) * (k : ℝ))) := by
      dsimp only [a_r]; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      field_simp [hk_pos.ne']; ring
    refine hstep1.trans ?_
    rw [hstep2]
    exact div_le_div_of_nonneg_left (sq_nonneg a_r) (mul_pos (by norm_num) hn_pos_r)
      (mul_le_mul_of_nonneg_left hn_le_r (by norm_num))
  calc μ.real {ω | ∃ m : ℕ, 2 ^ r * k ≤ m ∧ m < 2 ^ (r + 1) * k ∧ m ≤ M ∧
          t / 2 < (∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0) / (m : ℝ)}
      ≤ μ.real {ω | ∃ m' : Fin n,
          a_r < ∑ j : Fin n, if (j : ℕ) ≤ (m' : ℕ) then W j ω else 0} :=
            measureReal_mono hEblk_sub
    _ ≤ 2 * μ.real {ω | a_r < ∑ j : Fin n, W j ω} :=
          levy_maximal_ineq_sum hW_meas hW_indep hW_symm a_r
    _ ≤ 2 * Real.exp (-(a_r ^ 2 / (2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_stdGaussian_tail_le hW_meas hW_indep hW_law ha_r)
            (by norm_num)
    _ ≤ 2 * Real.exp (-(((r + 1 : ℕ) : ℝ) * ((k : ℝ) * t ^ 2 / 16))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_le)) (by norm_num)
    _ = 2 * (Real.exp (-((k : ℝ) * t ^ 2 / 16))) ^ (r + 1) := by
          congr 1; rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Dyadic reversed-average Gaussian maximal tail inequality**: for i.i.d. standard Gaussian
variables `Z_0, ..., Z_{M-1}` and `1 ≤ k ≤ M`,
`P(∃ m ∈ [k, M], (1/m) ∑_{j < m} Z_j > t / 2) ≤ 34 * exp (-k * t ^ 2 / 16)`. -/
theorem reversed_avg_gaussian_tail {M : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M)
    {t : ℝ} (ht : 0 < t) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin M → Ω → ℝ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z μ)
    (hZ_law : ∀ j, Measure.map (Z j) μ = gaussianReal 0 1) :
    μ.real {ω | ∃ m : ℕ, k ≤ m ∧ m ≤ M ∧
      t / 2 < (∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0) / (m : ℝ)} ≤
      34 * Real.exp (-((k : ℝ) * t ^ 2 / 16)) := by
  let E : Set Ω := {ω | ∃ m : ℕ, k ≤ m ∧ m ≤ M ∧
    t / 2 < (∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0) / (m : ℝ)}
  by_cases hkt : (k : ℝ) * t ^ 2 < 1
  · have hle_arg : -(1 / 16 : ℝ) ≤ -((k : ℝ) * t ^ 2 / 16) :=
      neg_le_neg (div_le_div_of_nonneg_right hkt.le (by norm_num : (0 : ℝ) ≤ 16))
    have hle : (15 : ℝ) / 16 ≤ Real.exp (-((k : ℝ) * t ^ 2 / 16)) :=
      ((by norm_num : (15 : ℝ) / 16 ≤ -(1 / 16 : ℝ) + 1).trans
        (Real.add_one_le_exp (-(1 / 16 : ℝ)))).trans (Real.exp_le_exp.mpr hle_arg)
    exact (measureReal_mono (Set.subset_univ E)).trans
      (probReal_univ.le.trans ((by norm_num : (1 : ℝ) ≤ 34 * (15 / 16)).trans
        (mul_le_mul_of_nonneg_left hle (by norm_num))))
  · push Not at hkt
    let q : ℝ := Real.exp (-((k : ℝ) * t ^ 2 / 16))
    have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
    have hq_le : q ≤ 16 / 17 := by
      have hexp1 : (17 : ℝ) / 16 ≤ Real.exp (1 / 16 : ℝ) :=
        (by norm_num : (17 : ℝ) / 16 ≤ 1 / 16 + 1).trans (Real.add_one_le_exp (1 / 16 : ℝ))
      have hexp2 : Real.exp (-(1 / 16 : ℝ)) ≤ 16 / 17 := by
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num)
          ((by norm_num : (16 / 17 : ℝ)⁻¹ ≤ 17 / 16).trans hexp1)
      exact (Real.exp_le_exp.mpr
        (neg_le_neg (div_le_div_of_nonneg_right hkt (by norm_num : (0 : ℝ) ≤ 16)))).trans hexp2
    let Eblk : ℕ → Set Ω := fun r ↦ {ω | ∃ m : ℕ, 2 ^ r * k ≤ m ∧ m < 2 ^ (r + 1) * k ∧
      m ≤ M ∧ t / 2 < (∑ j : Fin M, if (j : ℕ) < m then Z j ω else 0) / (m : ℝ)}
    have hE_sub : E ⊆ ⋃ r ∈ Finset.range (M + 1), Eblk r := by
      rintro ω ⟨m, hkm, hmM, hm_ineq⟩
      have hq_pos : 0 < m / k := Nat.div_pos hkm hk
      let r : ℕ := Nat.log 2 (m / k)
      have h_low : 2 ^ r * k ≤ m := (Nat.le_div_iff_mul_le hk).mp (Nat.pow_log_le_self 2 hq_pos.ne')
      have h_high : m < 2 ^ (r + 1) * k :=
        (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_pow_succ_log_self (by norm_num) (m / k))
      have hr_lt : r < M + 1 :=
        (Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_right (2 ^ r) hk).trans h_low)).trans_le
          (hmM.trans (Nat.le_succ M))
      exact Set.mem_biUnion (Finset.mem_range.mpr hr_lt) ⟨m, h_low, h_high, hmM, hm_ineq⟩
    have hgeom : (∑ r ∈ Finset.range (M + 1), q ^ r) ≤ 17 := by
      have h1 : (∑ r ∈ Finset.range (M + 1), q ^ r) * (1 / 17 : ℝ) ≤ 1 := by
        have hq1 : (1 / 17 : ℝ) ≤ 1 - q :=
          (by norm_num : (1 / 17 : ℝ) ≤ 1 - 16 / 17).trans (sub_le_sub_left hq_le 1)
        have hmul_eq : (∑ r ∈ Finset.range (M + 1), q ^ r) * (1 - q) = 1 - q ^ (M + 1) := by
          rw [mul_comm]; exact mul_neg_geom_sum q (M + 1)
        calc (∑ r ∈ Finset.range (M + 1), q ^ r) * (1 / 17 : ℝ)
            ≤ (∑ r ∈ Finset.range (M + 1), q ^ r) * (1 - q) :=
              mul_le_mul_of_nonneg_left hq1 (Finset.sum_nonneg fun r _ ↦ pow_nonneg hq_nonneg r)
          _ = 1 - q ^ (M + 1) := hmul_eq
          _ ≤ 1 := sub_le_self 1 (pow_nonneg hq_nonneg (M + 1))
      calc ∑ r ∈ Finset.range (M + 1), q ^ r
          = ((∑ r ∈ Finset.range (M + 1), q ^ r) * (1 / 17 : ℝ)) * 17 := by ring
        _ ≤ 1 * 17 := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ = 17 := one_mul 17
    have hsum_eq : ∑ r ∈ Finset.range (M + 1), 2 * q ^ (r + 1) =
        2 * q * ∑ r ∈ Finset.range (M + 1), q ^ r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    calc μ.real E
        ≤ μ.real (⋃ r ∈ Finset.range (M + 1), Eblk r) :=
          measureReal_mono hE_sub (measure_ne_top μ _)
      _ ≤ ∑ r ∈ Finset.range (M + 1), μ.real (Eblk r) :=
            measureReal_biUnion_finset_le (Finset.range (M + 1)) Eblk
      _ ≤ ∑ r ∈ Finset.range (M + 1), 2 * q ^ (r + 1) :=
            Finset.sum_le_sum fun r _ ↦
              reversed_avg_block_bound k hk hkM ht hZ_meas hZ_indep hZ_law r
      _ = 2 * q * ∑ r ∈ Finset.range (M + 1), q ^ r := hsum_eq
      _ ≤ 2 * q * 17 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) hq_nonneg)
      _ = 34 * q := by ring

end ReversedAvgGaussianTail

/-! ### 4. Binomial Expectation and Level-Set Integral Helpers -/

section BinomialExp

/-- Expectation bound over `uniformUnitSampleMeasure N` for the exponential count of samples
falling in a measurable set `S`. -/
theorem expect_exp_binomial_indicator_le {N : ℕ} (S : Set (DomainInterval 0 1))
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c) :
    ∫ X : Fin N → DomainInterval 0 1,
      (if (Finset.univ.filter fun i ↦ X i ∈ S).card = 0 then (1 : ℝ)
        else 34 * Real.exp (-(((Finset.univ.filter fun i ↦ X i ∈ S).card : ℝ) * c)))
      ∂(uniformUnitSampleMeasure N) ≤
      34 * Real.exp (-((N : ℝ) * unitIntervalUniform.real S * (1 - Real.exp (-c)))) := by
  let f : DomainInterval 0 1 → ℝ := fun x ↦ if x ∈ S then Real.exp (-c) else 1
  have hf_meas : Measurable f := Measurable.ite hS measurable_const measurable_const
  have hf_bdd : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp only [f]; split_ifs
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hf_int : Integrable f unitIntervalUniform :=
    Integrable.of_mem_Icc 0 1 hf_meas.aemeasurable (Filter.Eventually.of_forall hf_bdd)
  let g : (Fin N → DomainInterval 0 1) → ℝ := fun X ↦
    if (Finset.univ.filter fun i ↦ X i ∈ S).card = 0 then (1 : ℝ)
    else 34 * Real.exp (-(((Finset.univ.filter fun i ↦ X i ∈ S).card : ℝ) * c))
  have hcard_eq : (fun X : Fin N → DomainInterval 0 1 ↦
      (Finset.univ.filter fun i ↦ X i ∈ S).card) =
      fun X ↦ ∑ i : Fin N, if X i ∈ S then (1 : ℕ) else 0 :=
    funext fun X ↦ Finset.card_filter _ _
  have hcard_meas : Measurable fun X : Fin N → DomainInterval 0 1 ↦
      (Finset.univ.filter fun i ↦ X i ∈ S).card := by
    rw [hcard_eq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (hS.preimage (measurable_pi_apply i)) measurable_const measurable_const
  have hcast_meas : Measurable (fun X : Fin N → DomainInterval 0 1 ↦
      ((Finset.univ.filter fun i ↦ X i ∈ S).card : ℝ)) :=
    (measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp hcard_meas
  have hg_meas : Measurable g :=
    Measurable.ite ((measurableSet_singleton 0).preimage hcard_meas) measurable_const
      (measurable_const.mul (Real.measurable_exp.comp (hcast_meas.mul measurable_const).neg))
  have hg_bdd : ∀ X, g X ∈ Set.Icc (0 : ℝ) 34 := fun X ↦ by
    dsimp only [g]; split_ifs
    · exact ⟨zero_le_one, by norm_num⟩
    · exact ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le,
        mul_le_of_le_one_right (by norm_num)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hc)))⟩
  have hg_int : Integrable g (uniformUnitSampleMeasure N) :=
    Integrable.of_mem_Icc 0 34 hg_meas.aemeasurable (Filter.Eventually.of_forall hg_bdd)
  have hprod_eq : ∀ X : Fin N → DomainInterval 0 1,
      (∏ i : Fin N, f (X i)) =
        Real.exp (-(((Finset.univ.filter fun i ↦ X i ∈ S).card : ℝ) * c)) := fun X ↦ by
    dsimp only [f]
    rw [Finset.prod_ite (p := fun i : Fin N ↦ X i ∈ S)
        (fun _ ↦ Real.exp (-c)) (fun _ ↦ (1 : ℝ)),
      Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
    congr 1; ring
  have hpt : ∀ X : Fin N → DomainInterval 0 1, g X ≤ 34 * ∏ i : Fin N, f (X i) := fun X ↦ by
    rw [hprod_eq X]; dsimp only [g]; split_ifs with h0
    · simp only [h0, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]; norm_num
    · exact le_rfl
  have hprod_int : Integrable (fun X : Fin N → DomainInterval 0 1 ↦ 34 * ∏ i : Fin N, f (X i))
      (uniformUnitSampleMeasure N) := by
    rw [uniformUnitSampleMeasure_def]
    exact (Integrable.fintype_prod fun _ ↦ hf_int).const_mul 34
  have hint_f : ∫ x : DomainInterval 0 1, f x ∂unitIntervalUniform =
      1 - unitIntervalUniform.real S * (1 - Real.exp (-c)) := by
    have hf_eq : ∀ x, f x =
        (1 : ℝ) - (1 - Real.exp (-c)) * Set.indicator S (1 : DomainInterval 0 1 → ℝ) x :=
        fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [f, hx, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, mul_one, sub_sub_cancel]
      · simp only [f, hx, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true, mul_zero,
          sub_zero]
    have hind_int : Integrable (fun x : DomainInterval 0 1 ↦
        (1 - Real.exp (-c)) * Set.indicator S (1 : DomainInterval 0 1 → ℝ) x)
        unitIntervalUniform :=
      ((integrable_const (1 : ℝ)).indicator hS).const_mul _
    have hind_val : ∫ x : DomainInterval 0 1,
        Set.indicator S (1 : DomainInterval 0 1 → ℝ) x ∂unitIntervalUniform =
        unitIntervalUniform.real S :=
      integral_indicator_one hS
    simp_rw [hf_eq]
    rw [integral_sub (integrable_const (1 : ℝ)) hind_int, integral_const,
      integral_const_mul, hind_val]
    simp only [probReal_univ, smul_eq_mul, one_mul]; ring
  have hint_f_exp : ∫ x : DomainInterval 0 1, f x ∂unitIntervalUniform ≤
      Real.exp (-(unitIntervalUniform.real S * (1 - Real.exp (-c)))) := by
    rw [hint_f, sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp _
  calc ∫ X : Fin N → DomainInterval 0 1, g X ∂(uniformUnitSampleMeasure N)
      ≤ ∫ X : Fin N → DomainInterval 0 1, 34 * ∏ i : Fin N, f (X i)
          ∂(uniformUnitSampleMeasure N) := integral_mono hg_int hprod_int hpt
    _ = 34 * (∫ x : DomainInterval 0 1, f x ∂unitIntervalUniform) ^ N := by
          rw [integral_const_mul, uniformUnitSampleMeasure_def,
            integral_fintype_prod_eq_pow f, Fintype.card_fin]
    _ ≤ 34 * (Real.exp (-(unitIntervalUniform.real S * (1 - Real.exp (-c))))) ^ N :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (integral_nonneg fun x ↦ (hf_bdd x).1) hint_f_exp N) (by norm_num)
    _ = 34 * Real.exp (-((N : ℝ) * unitIntervalUniform.real S * (1 - Real.exp (-c)))) := by
          rw [← Real.exp_nat_mul]; congr 2; ring

end BinomialExp

section IntegralHelpers

/-- Concavity lower bound `x / 2 ≤ 1 - exp (-x)` for `x ∈ [0, 1]`. -/
theorem one_sub_exp_neg_ge_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hq : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx0
  have hq_pos : 0 < 1 + x + x ^ 2 / 2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hx0)
      (div_nonneg (sq_nonneg x) (by norm_num))
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hdiff : 0 ≤ x * (2 - x ^ 2) / 4 :=
    div_nonneg (mul_nonneg hx0 (sub_nonneg.mpr (hx2.trans (by norm_num)))) (by norm_num)
  have hmul : 1 ≤ (1 - x / 2) * (1 + x + x ^ 2 / 2) := by
    rw [show (1 - x / 2) * (1 + x + x ^ 2 / 2) = 1 + x * (2 - x ^ 2) / 4 by ring]
    exact le_add_of_nonneg_right hdiff
  have hexp : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (one_div_le_one_div_of_le hq_pos hq).trans ((div_le_iff₀ hq_pos).mpr hmul)
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  exact hexp

/-- Level-set integral bound `∫ t in [0, 1], 2 * t * min 1 (C / (N * t^3)) ≤ (1 + 2 * C) * N^(-2/3)`
for `C ≥ 0` and `N ≥ 1`. -/
theorem integral_min_one_inv_cube_le {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in Set.Icc (0 : ℝ) 1, 2 * t * min 1 (C / ((N : ℝ) * t ^ 3)) ≤
      (1 + 2 * C) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let t₀ : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  have ht₀_le1 : t₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  let f : ℝ → ℝ := fun t ↦ 2 * t * min 1 (C / ((N : ℝ) * t ^ 3))
  have hf_meas : Measurable f :=
    (measurable_const.mul measurable_id).mul
      (measurable_const.min
        (measurable_const.div (measurable_const.mul (measurable_id.pow_const 3))))
  have hf_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦
    mul_nonneg (mul_nonneg (by norm_num) ht.1)
      (le_min zero_le_one (div_nonneg hC (mul_nonneg hN_pos.le (pow_nonneg ht.1 3))))
  have hf_le_two_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ 2 * t := fun t ht ↦
    mul_le_of_le_one_right (mul_nonneg (by norm_num) ht.1) (min_le_left _ _)
  have hf_intOn : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := (2 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (hf_nonneg t ht)]
    exact (hf_le_two_t t ht).trans (mul_le_of_le_one_right (by norm_num) ht.2)
  have hf_iv_01 : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hf_intOn.mono_set Set.Ioc_subset_Icc_self)
  have ht₀_mem : t₀ ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht₀_pos.le, ht₀_le1⟩
  have hf_iv_0t₀ : IntervalIntegrable f volume 0 t₀ :=
    hf_iv_01.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht₀_mem)
  have hf_iv_t₀1 : IntervalIntegrable f volume t₀ 1 :=
    hf_iv_01.mono_set (Set.uIcc_subset_uIcc ht₀_mem Set.right_mem_uIcc)
  have h_part1 : ∫ t in (0 : ℝ)..t₀, f t ≤ t₀ ^ 2 := by
    have hint2t : IntervalIntegrable (fun t : ℝ ↦ 2 * t) volume 0 t₀ :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hderiv1 : ∀ t ∈ Set.uIcc (0 : ℝ) t₀, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; norm_num
    calc ∫ t in (0 : ℝ)..t₀, f t
        ≤ ∫ t in (0 : ℝ)..t₀, 2 * t :=
          intervalIntegral.integral_mono_on ht₀_pos.le hf_iv_0t₀ hint2t
            fun t ht ↦ hf_le_two_t t ⟨ht.1, ht.2.trans ht₀_le1⟩
      _ = t₀ ^ 2 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint2t]; ring
  have h_part2 : ∫ t in t₀..1, f t ≤ (2 * C / (N : ℝ)) * t₀⁻¹ := by
    let g : ℝ → ℝ := fun t ↦ (2 * C / (N : ℝ)) * (t ^ 2)⁻¹
    have hne_uIcc : ∀ t ∈ Set.uIcc t₀ 1, t ≠ 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le ht₀_le1] at ht; exact (ht₀_pos.trans_le ht.1).ne'
    have hinv_iv : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹) volume t₀ 1 :=
      ContinuousOn.intervalIntegrable
        ((continuous_id.pow 2).continuousOn.inv₀ fun t ht ↦ pow_ne_zero 2 (hne_uIcc t ht))
    have hderiv2 : ∀ t ∈ Set.uIcc t₀ 1, HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((t ^ 2)⁻¹) t :=
      fun t ht ↦ by convert (hasDerivAt_inv (hne_uIcc t ht)).fun_neg using 1; ring
    calc ∫ t in t₀..1, f t
        ≤ ∫ t in t₀..1, g t := by
          refine intervalIntegral.integral_mono_on ht₀_le1 hf_iv_t₀1 (hinv_iv.const_mul _)
            fun t ht ↦ ?_
          have ht_pos : 0 < t := ht₀_pos.trans_le ht.1
          calc f t ≤ 2 * t * (C / ((N : ℝ) * t ^ 3)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (by norm_num) ht_pos.le)
            _ = g t := by dsimp only [g]; field_simp [ht_pos.ne', hN_pos.ne']
      _ = (2 * C / (N : ℝ)) * (t₀⁻¹ - 1) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hinv_iv]; ring
      _ ≤ (2 * C / (N : ℝ)) * t₀⁻¹ :=
          mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
            (div_nonneg (mul_nonneg (by norm_num) hC) hN_pos.le)
  have ht₀_sq : t₀ ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    dsimp only [t₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have hN_t₀_inv : (2 * C / (N : ℝ)) * t₀⁻¹ = 2 * C * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    dsimp only [t₀]
    rw [← Real.rpow_neg hN_pos.le, neg_neg, div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]; norm_num
  calc ∫ t in Set.Icc (0 : ℝ) 1, f t
      = ∫ t in (0 : ℝ)..1, f t := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    _ = (∫ t in (0 : ℝ)..t₀, f t) + (∫ t in t₀..1, f t) :=
        (intervalIntegral.integral_add_adjacent_intervals hf_iv_0t₀ hf_iv_t₀1).symm
    _ ≤ t₀ ^ 2 + (2 * C / (N : ℝ)) * t₀⁻¹ := add_le_add h_part1 h_part2
    _ = (1 + 2 * C) * (N : ℝ) ^ (-(2 / 3 : ℝ)) := by rw [ht₀_sq, hN_t₀_inv]; ring

end IntegralHelpers

end Papers.arxiv_2206_01447
