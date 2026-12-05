module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Test Error Estimation in the Poisson Means Problem via Coupled
   Bootstrap Techniques", arXiv:2212.01943 (v1), https://arxiv.org/abs/2212.01943. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2212_01943.Basic
public import Papers.arxiv_2212_01943.BiasAndVariance
public import Papers.arxiv_2212_01943.CoupledBootstrap
public import Papers.arxiv_2212_01943.ReducibleVariance
public import Papers.arxiv_2212_01943.SmoothnessAndLimit

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Irreducible Variance Bound and Joint Section 4 Non-Vacuity

Section 4.4 and Appendix C.3 of `arXiv:2212.01943v1` under standard Lean axioms: gradient envelope
`gradEnvelope` (`Φ_{g,i}(y) = sup_{0 ≤ z ≤ y} |∇_i φ(g(z))|`), `p → 0⁺` irreducible variance
bound (`cbIVar_limsup_le`, `cbIVar_limit_le`), and joint intended-domain non-vacuity witness
`nonvacuity_biasAndVariance_sqPotential`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2212_01943

private lemma variance_sub_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    variance (fun ω ↦ A ω - B ω) P ≤ 2 * variance A P + 2 * variance B P := by
  have hsub := variance_fun_sub hA hB; have hcs := abs_covariance_le_sqrt_variance_mul hA hB
  have h2ab : 2 * (√(variance A P) * √(variance B P)) ≤ variance A P + variance B P := by
    nlinarith [Real.sq_sqrt (variance_nonneg A P), Real.sq_sqrt (variance_nonneg B P),
      sq_nonneg (√(variance A P) - √(variance B P))]
  linarith [neg_abs_le (cov[A, B; P])]

/-- Componentwise gradient envelope `Φ_{g,i}(y) = sup_{0 ≤ z ≤ y} |∇_i φ(g(z))|`. -/
def gradEnvelope {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (i : Fin n) (y : Fin n → ℕ) : ℝ :=
  Finset.sup' (Fintype.piFinset fun j ↦ Finset.Iic (y j))
    ⟨y, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Iic.mpr le_rfl⟩ fun z ↦ |partialDeriv φ i (g z)|
/-- Definitional unfolding of `gradEnvelope`. -/
theorem gradEnvelope_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (i : Fin n) (y : Fin n → ℕ) :
    gradEnvelope φ g i y = Finset.sup' (Fintype.piFinset fun j ↦ Finset.Iic (y j))
      ⟨y, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Iic.mpr le_rfl⟩
      fun z ↦ |partialDeriv φ i (g z)| := rfl
/-- `gradEnvelope φ g i y` dominates `|partialDeriv φ i (g z)|` for all `z ≤ y` componentwise. -/
theorem abs_partialDeriv_le_gradEnvelope {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (i : Fin n) {y z : Fin n → ℕ}
    (hzy : ∀ j : Fin n, z j ≤ y j) : |partialDeriv φ i (g z)| ≤ gradEnvelope φ g i y := by
  rw [gradEnvelope_def]; exact Finset.le_sup' (fun w ↦ |partialDeriv φ i (g w)|)
    (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Iic.mpr (hzy j))
/-- `gradEnvelope` is everywhere nonnegative. -/
theorem gradEnvelope_nonneg {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (i : Fin n) (y : Fin n → ℕ) :
    0 ≤ gradEnvelope φ g i y :=
  (abs_nonneg _).trans (abs_partialDeriv_le_gradEnvelope φ g i fun _ ↦ le_rfl)

/-- `sSup` characterization of `gradEnvelope`. -/
theorem gradEnvelope_eq_sSup {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (i : Fin n) (y : Fin n → ℕ) :
    gradEnvelope φ g i y =
      sSup {r : ℝ | ∃ z : Fin n → ℕ, (∀ j : Fin n, z j ≤ y j) ∧ r = |partialDeriv φ i (g z)|} := by
  have hne : {r : ℝ | ∃ z : Fin n → ℕ, (∀ j, z j ≤ y j) ∧ r = |partialDeriv φ i (g z)|}.Nonempty :=
    ⟨|partialDeriv φ i (g y)|, y, fun _ ↦ le_rfl, rfl⟩
  have hbdd : BddAbove
      {r : ℝ | ∃ z : Fin n → ℕ, (∀ j, z j ≤ y j) ∧ r = |partialDeriv φ i (g z)|} :=
    ⟨gradEnvelope φ g i y, fun _ ⟨_, hz, hr⟩ ↦ hr ▸ abs_partialDeriv_le_gradEnvelope φ g i hz⟩
  refine le_antisymm ?_ (csSup_le hne fun r ⟨z, hz, hr⟩ ↦
    hr ▸ abs_partialDeriv_le_gradEnvelope φ g i hz)
  rw [gradEnvelope_def]; exact Finset.sup'_le _ _ fun z hz ↦
    le_csSup hbdd ⟨z, fun j ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hz j), rfl⟩

private lemma measurePreserving_fst_poissonBinomJoint {n : ℕ} (μ : Fin n → ℝ≥0) (p : unitInterval) :
    MeasurePreserving Prod.fst (poissonBinomJoint μ p) (poissonVecMeasure μ) :=
  ⟨measurable_fst, by
    change (poissonBinomJoint μ p).fst = _
    rw [poissonBinomJoint_def]; exact Measure.fst_compProd _ _⟩

private lemma ae_le_binomVecLaw {n : ℕ} (y : Fin n → ℕ) (p : unitInterval) :
    ∀ᵐ ω : Fin n → ℕ ∂binomVecLaw y p, ∀ i : Fin n, ω i ≤ y i :=
  ae_all_iff.mpr fun i ↦ ae_le_of_hasLaw_binomial ⟨Measurable.of_discrete.aemeasurable, by
    rw [binomVecLaw_def]; exact (measurePreserving_eval (fun j ↦ binomial (y j) p) i).map_eq⟩

/-- Under the hypotheses of `cbIVar_limsup_le`, `cbEstimator B φ g p ∈ L²(cbJointMeasure μ p)`. -/
theorem memLp_cbEstimator_of_gradEnvelope {n B : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hD2 : MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2 (poissonVecMeasure μ))
    (hG2 : MemLp (fun y ↦ ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) 2 (poissonVecMeasure μ))
    (hEnv : Integrable (fun y ↦ (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2)
      (poissonVecMeasure μ)) (p : unitInterval) :
    MemLp (cbEstimator B φ g p) 2 (cbJointMeasure μ p) := by
  have hScore_p : MemLp (cbNoiselessDiagScore φ g) 2
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)) := by
    rw [← shrunkRate_coe_unitInterval]
    exact memLp_shrunk_poissonVecMeasure (hD2.add hG2)
      ⟨unitInterval.nonneg p, unitInterval.le_one p⟩
  have hdom_sq := ((measurePreserving_fst_poissonBinomJoint μ p).integrable_comp
    Measurable.of_discrete.aestronglyMeasurable).mpr hEnv
  have hae : ∀ᵐ q : (Fin n → ℕ) × (Fin n → ℕ) ∂poissonBinomJoint μ p, ∀ i, q.2 i ≤ q.1 i :=
    poissonBinomJoint_def _ _ ▸ Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
      (.of_forall fun y ↦ ae_le_binomVecLaw y p)
  have hsq_int : Integrable (fun q ↦
      (∑ i : Fin n, (q.2 i : ℝ) * partialDeriv φ i (g (thinTrainCount q))) ^ 2)
      (poissonBinomJoint μ p) := by
    refine hdom_sq.mono' Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards [hae] with q hq
    have habs : |∑ i : Fin n, (q.2 i : ℝ) * partialDeriv φ i (g (thinTrainCount q))| ≤
        ∑ i : Fin n, gradEnvelope φ g i q.1 * (q.1 i : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (gradEnvelope φ g i q.1)]
        exact mul_le_mul (Nat.cast_le.mpr (hq i))
          (abs_partialDeriv_le_gradEnvelope φ g i fun _ ↦ Nat.sub_le _ _)
          (abs_nonneg _) (Nat.cast_nonneg _))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hSingle : MemLp (cbSingleScore φ g p) 2 (poissonBinomJoint μ p) := by
    rw [show cbSingleScore φ g p = fun q ↦ cbNoiselessDiagScore φ g (thinTrainCount q) -
        ((1 - (p : ℝ)) / (p : ℝ)) *
          ∑ i : Fin n, (q.2 i : ℝ) * partialDeriv φ i (g (thinTrainCount q))
      from funext (cbSingleScore_eq_diag_sub_noise φ g p)]
    exact (memLp_comp_thinTrainCount hScore_p).sub
      (((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
        hsq_int).const_mul _)
  exact memLp_cbEstimator_of_memLp_singleScore hSingle

private lemma memLp_and_variance_condExp_fst_binomVecLaw_le {n : ℕ} (μ : Fin n → ℝ≥0)
    (p : unitInterval) {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF : MemLp F 2 (poissonBinomJoint μ p)) :
    MemLp (fun y ↦ ∫ ω : Fin n → ℕ, F (y, ω) ∂binomVecLaw y p) 2 (poissonVecMeasure μ) ∧
    variance (fun y ↦ ∫ ω : Fin n → ℕ, F (y, ω) ∂binomVecLaw y p) (poissonVecMeasure μ) ≤
      variance F (poissonBinomJoint μ p) := by
  let A : (Fin n → ℕ) → ℝ := fun y ↦ ∫ ω : Fin n → ℕ, F (y, ω) ∂binomVecLaw y p
  have hA_Lp : MemLp A 2 (poissonVecMeasure μ) := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    have houter := hF.integrable_sq.integral_compProd
    simp only [Kernel.prodMkLeft_apply, Kernel.const_apply, binomVecKernel_apply] at houter
    refine houter.mono' Measurable.of_discrete.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hv := variance_eq_sub (memLp_binomVecLaw y p (fun ω ↦ F (y, ω)))
    simp only [Pi.pow_apply] at hv; linarith [variance_nonneg (fun ω ↦ F (y, ω)) (binomVecLaw y p)]
  refine ⟨hA_Lp, ?_⟩
  have hsigma1_le :
      MeasurableSpace.comap (Prod.fst : (Fin n → ℕ) × (Fin n → ℕ) → Fin n → ℕ) inferInstance ≤
        (inferInstance : MeasurableSpace ((Fin n → ℕ) × (Fin n → ℕ))) := measurable_fst.comap_le
  have hltv := integral_condVar_add_variance_condExp hsigma1_le hF
  have hce : (poissonBinomJoint μ p)[F | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[poissonBinomJoint μ p] fun q ↦ A q.1 := by
    have hA_int_fst : Integrable (fun q ↦ A q.1) (poissonBinomJoint μ p) :=
      ((measurePreserving_fst_poissonBinomJoint μ p).integrable_comp
        Measurable.of_discrete.aestronglyMeasurable).mpr (hA_Lp.integrable one_le_two)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hsigma1_le (hF.integrable one_le_two)
      (fun _ _ _ ↦ hA_int_fst.integrableOn) ?_ ?_).symm
    · rintro s ⟨t, _, rfl⟩ _
      have hs_eq : (Prod.fst ⁻¹' t : Set ((Fin n → ℕ) × (Fin n → ℕ))) = t ×ˢ univ := by
        ext ⟨y, ω⟩; simp
      rw [hs_eq, poissonBinomJoint_def, Measure.setIntegral_compProd MeasurableSet.of_discrete
          MeasurableSet.univ hA_int_fst.integrableOn, Measure.setIntegral_compProd
          MeasurableSet.of_discrete MeasurableSet.univ (hF.integrable one_le_two).integrableOn]
      refine setIntegral_congr_fun MeasurableSet.of_discrete fun y _ ↦ ?_
      dsimp only; rw [Measure.restrict_univ, integral_const, probReal_univ, one_smul]; rfl
    · exact ((Measurable.of_discrete (f := A)).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable
  have hcond_nn : 0 ≤ ∫ q, condVar (MeasurableSpace.comap Prod.fst inferInstance) F
      (poissonBinomJoint μ p) q ∂poissonBinomJoint μ p := by
    rw [← setIntegral_univ, setIntegral_condVar (hm := hsigma1_le)
      ((hF.sub (hF.condExp one_le_two)).integrable_sq) MeasurableSet.univ]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_A : variance A (poissonVecMeasure μ) = variance
      ((poissonBinomJoint μ p)[F | MeasurableSpace.comap Prod.fst inferInstance])
      (poissonBinomJoint μ p) := by
    rw [variance_congr hce]
    exact ((measurePreserving_fst_poissonBinomJoint μ p).variance_fun_comp
      Measurable.of_discrete.aemeasurable).symm
  linarith

/-- **Irreducible variance limit bound**: for `0 < B`, if `D_φ(Y, g(Y))`, `⟨Y, ∇ φ(g(Y))⟩ ∈ L²`
and `⟨Φ_g(Y), Y⟩² ∈ L¹`, then `limsup_{p → 0⁺} IVar(CB_p(g)) ≤ 2 Var[h_score] + 2 E[⟨Φ_g, Y⟩²]`. -/
theorem cbIVar_limsup_le {n B : ℕ} (hB : 0 < B) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hD2 : MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2 (poissonVecMeasure μ))
    (hG2 : MemLp (fun y ↦ ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) 2 (poissonVecMeasure μ))
    (hEnv : Integrable (fun y ↦ (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2)
      (poissonVecMeasure μ)) :
    limsup (fun p : ℝ ↦ cbIVar B φ μ (projIcc 0 1 zero_le_one p) g) (𝓝[>] (0 : ℝ)) ≤
      2 * variance (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y) +
          ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) (poissonVecMeasure μ) +
        2 * ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2
          ∂poissonVecMeasure μ := by
  set P := poissonVecMeasure μ; let h := cbNoiselessDiagScore φ g; have hScore := hD2.add hG2
  let v : ℝ → ℝ := fun t ↦ variance h (poissonVecMeasure (shrunkRate μ t))
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hv_tend : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (variance h P)) := by
    have hcont : ContinuousOn v (Ico (0 : ℝ) 1) :=
      ((continuousOn_expect_shrunk (hScore.integrable_sq.comp_fst P)).sub
        ((continuousOn_expect_shrunk ((hScore.integrable one_le_two).comp_fst P)).pow 2)).congr
        fun s hs ↦ (variance_shrunk_eq_moments μ hScore ⟨hs.1, hs.2.le⟩).symm
    have hv0 : v 0 = variance h P := by dsimp only [v, P]; rw [shrunkRate_zero]
    rw [← hv0]; exact (hcont 0 ⟨le_rfl, zero_lt_one⟩).mono_left (le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.mpr (mem_of_superset hIoo_mem fun _ hx ↦ ⟨hx.1.le, hx.2⟩)))
  let rhs : ℝ → ℝ := fun t ↦ 2 * v t + 2 * (1 - t) ^ 2 *
      ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2 ∂P
  let L : ℝ := 2 * variance h P +
      2 * ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2 ∂P
  have hrhs_tend : Tendsto rhs (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hpow : Tendsto (fun t : ℝ ↦ (1 - t) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) ^ 2) := (continuous_const.sub continuous_id).pow 2
      simpa using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ (1 - t) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (0 : ℝ)) ^ 2)))
    simpa [rhs, L] using (tendsto_const_nhds.mul hv_tend).add
      ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
  have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), cbIVar B φ μ (projIcc 0 1 zero_le_one t) g ≤ rhs t := by
    filter_upwards [hIoo_mem] with t ht
    set pt : unitInterval := projIcc 0 1 zero_le_one t; have hpt_val : (pt : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
    have hp : 0 < (pt : ℝ) := hpt_val ▸ ht.1; rw [cbIVar_eq_variance_cbInfEstimator hB
      ((memLp_cbEstimator_of_gradEnvelope (B := B) hD2 hG2 hEnv pt).integrable one_le_two)]
    let A : (Fin n → ℕ) → ℝ := fun y ↦ ∫ ω : Fin n → ℕ, h (y - ω) ∂binomVecLaw y pt
    let Bterm : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, ((1 - (pt : ℝ)) / (pt : ℝ)) *
        ∫ ω : Fin n → ℕ, (ω i : ℝ) * partialDeriv φ i (g (y - ω)) ∂binomVecLaw y pt
    have hsplit : cbInfEstimator φ g pt = fun y ↦ A y - Bterm y := by
      ext y; simpa only [A, Bterm, h, binomVecLaw_def, cbNoiselessDiagScore_def] using
        cbInfEstimator_eq_bregman_split φ g pt y
    have hScore_p : MemLp h 2
        (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm pt) * μ i)) := by
      rw [← shrunkRate_coe_unitInterval]
      exact memLp_shrunk_poissonVecMeasure hScore ⟨unitInterval.nonneg pt, unitInterval.le_one pt⟩
    obtain ⟨hA_Lp, hA_var0⟩ := memLp_and_variance_condExp_fst_binomVecLaw_le μ pt
      (memLp_comp_thinTrainCount hScore_p)
    have hB_bound : ∀ y : Fin n → ℕ,
        |Bterm y| ≤ (1 - (pt : ℝ)) * ∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ) := fun y ↦ by
      have hterm_le : ∀ i : Fin n,
          |∫ ω, (ω i : ℝ) * partialDeriv φ i (g (y - ω)) ∂binomVecLaw y pt| ≤
            gradEnvelope φ g i y * ((pt : ℝ) * (y i : ℝ)) := fun i ↦ by
        have hae_le : ∀ᵐ ω ∂binomVecLaw y pt,
            ‖(ω i : ℝ) * partialDeriv φ i (g (y - ω))‖ ≤ gradEnvelope φ g i y * (ω i : ℝ) := by
          filter_upwards [ae_le_binomVecLaw y pt] with ω _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            mul_comm (gradEnvelope φ g i y)]
          exact mul_le_mul_of_nonneg_left
            (abs_partialDeriv_le_gradEnvelope φ g i fun _ ↦ Nat.sub_le _ _) (Nat.cast_nonneg _)
        have hmean_i : ∫ ω : Fin n → ℕ, (ω i : ℝ) ∂binomVecLaw y pt = (pt : ℝ) * (y i : ℝ) := by
          have h1 : MeasurePreserving (fun ω ↦ ω i) (binomVecLaw y pt) (binomial (y i) pt) := by
            rw [binomVecLaw_def]; exact measurePreserving_eval (fun j ↦ binomial (y j) pt) i
          have hmp : MeasurePreserving (fun ω ↦ (ω i : ℝ)) (binomVecLaw y pt) Bin(ℝ, y i, pt) :=
            ⟨Measurable.of_discrete.comp h1.measurable, by
              change ((binomVecLaw y pt).map ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ω i)) = _
              rw [← Measure.map_map Measurable.of_discrete h1.measurable, h1.map_eq]⟩
          exact integral_of_hasLaw_binomial hmp.hasLaw
        calc |∫ ω, (ω i : ℝ) * partialDeriv φ i (g (y - ω)) ∂binomVecLaw y pt|
            ≤ ∫ ω, gradEnvelope φ g i y * (ω i : ℝ) ∂binomVecLaw y pt :=
              norm_integral_le_of_norm_le ((memLp_binomVecLaw y pt _).integrable one_le_two) hae_le
          _ = gradEnvelope φ g i y * ((pt : ℝ) * (y i : ℝ)) := by rw [integral_const_mul, hmean_i]
      have hcoeff_nn := div_nonneg (unitInterval.one_sub_nonneg pt) (unitInterval.nonneg pt)
      calc |Bterm y|
          ≤ ∑ i : Fin n, |((1 - (pt : ℝ)) / (pt : ℝ)) *
              ∫ ω, (ω i : ℝ) * partialDeriv φ i (g (y - ω)) ∂binomVecLaw y pt| :=
                Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ((1 - (pt : ℝ)) / (pt : ℝ)) *
              (gradEnvelope φ g i y * ((pt : ℝ) * (y i : ℝ))) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg hcoeff_nn]
            exact mul_le_mul_of_nonneg_left (hterm_le i) hcoeff_nn
        _ = (1 - (pt : ℝ)) * ∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hp.ne']
    have hB_Lp : MemLp Bterm 2 P := by
      rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
      refine (hEnv.const_mul ((1 - (pt : ℝ)) ^ 2)).mono'
        Measurable.of_discrete.aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB_bound y) 2
    have hA_var : variance A P ≤ variance h (poissonVecMeasure (shrunkRate μ (pt : ℝ))) := by
      refine hA_var0.trans_eq ?_; rw [shrunkRate_coe_unitInterval]
      exact ((poisson_binomial_thinning_hasLaw_train μ pt).measurePreserving
        Measurable.of_discrete).variance_fun_comp Measurable.of_discrete.aemeasurable
    have hB_var : variance Bterm P ≤ (1 - (pt : ℝ)) ^ 2 *
        ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2 ∂P := by
      have hmono := integral_mono hB_Lp.integrable_sq (hEnv.const_mul ((1 - (pt : ℝ)) ^ 2))
        fun y ↦ by
          dsimp only; rw [← sq_abs (Bterm y), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB_bound y) 2
      rw [integral_const_mul] at hmono
      exact (variance_le_expectation_sq hB_Lp.aestronglyMeasurable).trans hmono
    rw [hsplit]
    calc variance (fun y ↦ A y - Bterm y) P ≤ 2 * variance A P + 2 * variance Bterm P :=
            variance_sub_le_two_mul_add hA_Lp hB_Lp
      _ ≤ 2 * variance h (poissonVecMeasure (shrunkRate μ (pt : ℝ))) + 2 * ((1 - (pt : ℝ)) ^ 2 *
            ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2 ∂P) := by gcongr
      _ = rhs t := by simp only [rhs, v, hpt_val]; ring
  have hcobdd : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≤ ·)
      (fun p : ℝ ↦ cbIVar B φ μ (projIcc 0 1 zero_le_one p) g) :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ))
      (Eventually.of_forall fun p ↦ variance_nonneg _ _)
  have hle_lim := limsup_le_limsup hev_le hcobdd hrhs_tend.isBoundedUnder_le
  rwa [hrhs_tend.limsup_eq] at hle_lim

/-- `Tendsto` corollary of `cbIVar_limsup_le` when `IVar(CB_p(g)) → L` as `p → 0⁺`. -/
theorem cbIVar_limit_le {n B : ℕ} (hB : 0 < B) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hD2 : MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2 (poissonVecMeasure μ))
    (hG2 : MemLp (fun y ↦ ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) 2 (poissonVecMeasure μ))
    (hEnv : Integrable (fun y ↦ (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2)
      (poissonVecMeasure μ))
    (hlim : Tendsto (fun p : ℝ ↦ cbIVar B φ μ (projIcc 0 1 zero_le_one p) g) (𝓝[>] 0) (𝓝 L)) :
    L ≤ 2 * variance (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y) +
        ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) (poissonVecMeasure μ) +
      2 * ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2
        ∂poissonVecMeasure μ := by
  rw [← hlim.limsup_eq]; exact cbIVar_limsup_le hB hD2 hG2 hEnv

/-! ### Joint intended-domain non-vacuity witness (`sqPotential`) -/

private lemma integrable_coord_pow_poissonVecMeasure {n : ℕ} (ν : Fin n → ℝ≥0) (i : Fin n)
    (k : ℕ) : Integrable (fun y ↦ (y i : ℝ) ^ k) (poissonVecMeasure ν) := by
  rw [show (fun y : Fin n → ℕ ↦ (y i : ℝ) ^ k) = fun y ↦ (y i : ℝ) ^ (k : ℝ) from
    funext fun y ↦ (Real.rpow_natCast _ k).symm, poissonVecMeasure_def]
  exact ((measurePreserving_eval (fun j : Fin n ↦ poissonMeasure (ν j)) i).integrable_comp
    Measurable.of_discrete.aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (ν i) (Nat.cast_nonneg k))

private lemma integrable_coord_mul_pow_poissonVecMeasure {n : ℕ} (ν : Fin n → ℝ≥0)
    (i j : Fin n) (a b : ℕ) :
    Integrable (fun y ↦ (y i : ℝ) ^ a * (y j : ℝ) ^ b) (poissonVecMeasure ν) := by
  refine ((integrable_coord_pow_poissonVecMeasure ν i (2 * a)).add
    (integrable_coord_pow_poissonVecMeasure ν j (2 * b))).mono'
    Measurable.of_discrete.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
  have hp1 : ((y i : ℝ) ^ a) ^ 2 = (y i : ℝ) ^ (2 * a) := by rw [← pow_mul]; ring_nf
  have hp2 : ((y j : ℝ) ^ b) ^ 2 = (y j : ℝ) ^ (2 * b) := by rw [← pow_mul]; ring_nf
  nlinarith [sq_nonneg ((y i : ℝ) ^ a - (y j : ℝ) ^ b), sq_nonneg ((y i : ℝ) ^ a),
    sq_nonneg ((y j : ℝ) ^ b)]

private lemma integrable_sum_fourth_poissonVecMeasure {n : ℕ} (ν : Fin n → ℝ≥0) :
    Integrable (fun y ↦ (∑ i : Fin n, (y i : ℝ) ^ 2) ^ 2) (poissonVecMeasure ν) := by
  rw [show (fun y : Fin n → ℕ ↦ (∑ i : Fin n, (y i : ℝ) ^ 2) ^ 2) =
      fun y ↦ ∑ j : Fin n, ∑ i : Fin n, (y i : ℝ) ^ 2 * (y j : ℝ) ^ 2 by
    ext y; simp only [sq, Finset.sum_mul, Finset.mul_sum]]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_mul_pow_poissonVecMeasure ν i j 2 2

/-- **Joint intended-domain non-vacuity witness**: on `n = 2`, `μ = ![2, 3]`, `p = 1 / 4`, `B = 4`,
`g y = (1 / 2) • natVecToEuclid y`, `φ = sqPotential`, and `q = 1 / 2`, the hypotheses and
conclusions of `cb_mse_decomp`, `cbBias_eq_integral`, `cbRVar_bound`, and `cbIVar_limsup_le` hold
jointly. -/
theorem nonvacuity_biasAndVariance_sqPotential :
    let n : ℕ := 2; let μ : Fin n → ℝ≥0 := ![2, 3]; let B : ℕ := 4; let q : ℝ := 1 / 2
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) := fun y ↦ (1 / 2 : ℝ) • natVecToEuclid y
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := sqPotential
    let νp : Fin n → ℝ≥0 := fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i
    (0 < B ∧ 0 < (p : ℝ) ∧ MemLp (cbEstimator B φ g p) 2 (cbJointMeasure μ p) ∧
      Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure νp) ∧
      Integrable (fun r ↦ φ (thinTestEuclid p r)) (poissonBinomJoint μ p) ∧
      Integrable (fun y ↦ φ (g y)) (poissonVecMeasure νp) ∧
      Integrable (fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i) (poissonVecMeasure νp) ∧
      (∀ i : Fin n, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure νp)) ∧
      Integrable (fun r ↦ bregmanDivergence φ (thinTestEuclid p r) (g (thinTrainCount r)))
        (poissonBinomJoint μ p)) ∧
    ((p : ℝ) < 1 ∧ MemLp (shrunkLoss φ g) 2 ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) ∧
    (q ∈ Ioo (0 : ℝ) 1 ∧ (p : ℝ) ≤ q ∧ MemLp (cbNoiselessDiagScore φ g) 2 (poissonVecMeasure μ) ∧
      Integrable (fun y ↦ (cbNoiselessDiagScore φ g y) ^ 2 * ∑ i : Fin n, (y i : ℝ))
        (poissonVecMeasure μ) ∧
      (∀ i : Fin n, MemLp (fun y ↦ partialDeriv φ i (g y)) 2 (poissonVecMeasure μ))) ∧
    (0 < B ∧ MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2 (poissonVecMeasure μ) ∧
      MemLp (fun y ↦ ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) 2 (poissonVecMeasure μ) ∧
      Integrable (fun y ↦ (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2)
        (poissonVecMeasure μ)) ∧
    (∫ z, (cbEstimator B φ g p z - testError φ μ g) ^ 2 ∂cbJointMeasure μ p =
        (cbBias φ μ p g) ^ 2 + cbRVar B φ μ p g + cbIVar B φ μ p g) ∧
    (cbBias φ μ p g = -√(2 * muSum μ) * ∫ t in (0 : ℝ)..(p : ℝ),
        (√(1 - t))⁻¹ * shrunkLossTotalCountCorr φ μ t g * √(shrunkLossVar φ μ t g)) ∧
    (∃ C ≥ (0 : ℝ), cbRVar B φ μ p g ≤
        (2 / (B : ℝ)) * variance (cbNoiselessDiagScore φ g) (poissonVecMeasure μ) +
        (2 / ((B : ℝ) * (p : ℝ))) * ∑ i : Fin n, (μ i : ℝ) * ∫ y, (partialDeriv φ i (g y)) ^ 2
          ∂poissonVecMeasure νp +
        (2 / (B : ℝ)) * ∑ i : Fin n, (μ i : ℝ) ^ 2 * variance (fun y ↦ partialDeriv φ i (g y))
          (poissonVecMeasure νp) + C * ((p : ℝ) / (B : ℝ))) ∧
    (limsup (fun t : ℝ ↦ cbIVar B φ μ (projIcc 0 1 zero_le_one t) g) (𝓝[>] (0 : ℝ)) ≤
        2 * variance (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y) +
            ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) (poissonVecMeasure μ) +
        2 * ∫ y : Fin n → ℕ, (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2
          ∂poissonVecMeasure μ) := by
  dsimp only; set n : ℕ := 2; set μ : Fin n → ℝ≥0 := ![2, 3]; set q : ℝ := 1 / 2
  set p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩; set B : ℕ := 4
  set g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) := fun y ↦ (1 / 2 : ℝ) • natVecToEuclid y
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := sqPotential
  set Pp := poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)
  set Qp := poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i)
  have hB : 0 < B := by norm_num [B]
  have hp_pos : 0 < (p : ℝ) := by norm_num [p]
  have hp_lt : (p : ℝ) < 1 := by norm_num [p]
  have hq_mem : q ∈ Ioo (0 : ℝ) 1 := by norm_num [q]
  have hpq : (p : ℝ) ≤ q := by norm_num [p, q]
  have hgrad_id : ∀ i y, partialDeriv φ i (g y) = (y i : ℝ) := fun i y ↦ by
    simp only [φ, g, partialDeriv_sqPotential, PiLp.smul_apply, smul_eq_mul, natVecToEuclid_apply]
    ring
  have hD_diag : ∀ y,
      bregmanDivergence φ (natVecToEuclid y) (g y) = (1 / 4 : ℝ) * ∑ i : Fin n, (y i : ℝ) ^ 2 :=
    fun y ↦ by
      simp only [φ, g, bregmanDivergence_sqPotential, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, natVecToEuclid_apply, Real.norm_eq_abs, sq_abs,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hG_dot : ∀ y, (∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) = ∑ i, (y i : ℝ) ^ 2 :=
    fun y ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hgrad_id i y, sq]
  have henv_eq : ∀ i y, gradEnvelope φ g i y = (y i : ℝ) := fun i y ↦ le_antisymm (by
      rw [gradEnvelope_def]; refine Finset.sup'_le _ _ fun z hz ↦ ?_
      rw [hgrad_id i z, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hz i)))
      (by have h := abs_partialDeriv_le_gradEnvelope φ g i (y := y) (z := y) fun _ ↦ le_rfl
          rwa [hgrad_id i y, abs_of_nonneg (Nat.cast_nonneg _)] at h)
  have hD2 : MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2
      (poissonVecMeasure μ) := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    simp_rw [hD_diag, mul_pow]; exact (integrable_sum_fourth_poissonVecMeasure μ).const_mul _
  have hG2 : MemLp (fun y ↦ ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)) 2
      (poissonVecMeasure μ) := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    simp_rw [hG_dot]; exact integrable_sum_fourth_poissonVecMeasure μ
  have hEnv : Integrable (fun y ↦ (∑ i : Fin n, gradEnvelope φ g i y * (y i : ℝ)) ^ 2)
      (poissonVecMeasure μ) := by
    simp_rw [henv_eq, ← sq]; exact integrable_sum_fourth_poissonVecMeasure μ
  have hMem := memLp_cbEstimator_of_gradEnvelope (B := B) hD2 hG2 hEnv p
  have hsum_sq : ∀ ν : Fin n → ℝ≥0,
      Integrable (fun y : Fin n → ℕ ↦ ∑ i : Fin n, (y i : ℝ) ^ 2) (poissonVecMeasure ν) :=
    fun ν ↦ integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_pow_poissonVecMeasure ν i 2
  have hPp_sq : ∀ (c : ℝ) (f : (Fin n → ℕ) → ℝ),
      (∀ y, f y = c * ∑ i : Fin n, (y i : ℝ) ^ 2) → Integrable f Pp := fun c f hf ↦
    (show f = fun y ↦ c * ∑ i : Fin n, (y i : ℝ) ^ 2 from funext hf) ▸ (hsum_sq _).const_mul c
  have hφY := hPp_sq 1 (fun y ↦ φ (natVecToEuclid y)) fun y ↦ by
    simp [φ, sqPotential_def, EuclideanSpace.norm_sq_eq]
  have hφW : Integrable (fun r ↦ φ (thinTestEuclid p r)) (poissonBinomJoint μ p) := by
    rw [show (fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦ φ (thinTestEuclid p r)) =
        (fun ω : Fin n → ℕ ↦ ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 * ∑ i : Fin n, (ω i : ℝ) ^ 2) ∘
          Prod.snd by ext r; simp only [Function.comp_apply, φ, sqPotential_def,
            EuclideanSpace.norm_sq_eq, thinTestEuclid_apply, Real.norm_eq_abs, sq_abs, mul_pow,
            ← Finset.mul_sum]]
    exact (poisson_binomial_thinning_hasLaw_noise μ p).integrable_comp ((hsum_sq _).const_mul _)
  have hφg := hPp_sq (1 / 4) (fun y ↦ φ (g y)) fun y ↦ by
    simp only [φ, g, sqPotential_def, EuclideanSpace.norm_sq_eq, PiLp.smul_apply, smul_eq_mul,
      natVecToEuclid_apply, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgg := hPp_sq (1 / 2) (fun y ↦ ∑ i : Fin n, partialDeriv φ i (g y) * (g y) i) fun y ↦ by
    simp_rw [hgrad_id _ y]; simp only [g, PiLp.smul_apply, smul_eq_mul, natVecToEuclid_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad : ∀ i : Fin n, Integrable (fun y : Fin n → ℕ ↦ partialDeriv φ i (g y)) Pp :=
    fun i ↦ by simp_rw [hgrad_id i]; exact integrable_coord_poissonVecMeasure _ i
  have hDW : Integrable (fun r ↦ bregmanDivergence φ (thinTestEuclid p r) (g (thinTrainCount r)))
      (poissonBinomJoint μ p) := by
    have hpair : HasLaw (fun r ↦ (thinTrainCount r, r.2)) (Pp.prod Qp) (poissonBinomJoint μ p) :=
      ⟨Measurable.of_discrete.aemeasurable, poisson_binomial_thinning_map_eq μ p⟩
    have h3 : Integrable (fun r ↦ ∑ i : Fin n, partialDeriv φ i (g (thinTrainCount r)) *
        (thinTestEuclid p r i - g (thinTrainCount r) i)) (poissonBinomJoint μ p) := by
      have heq : (fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦ ∑ i : Fin n,
          partialDeriv φ i (g (thinTrainCount r)) * (thinTestEuclid p r i - g (thinTrainCount r) i))
          = (fun q ↦ ∑ i : Fin n, (((1 - (p : ℝ)) / (p : ℝ)) * ((q.1 i : ℝ) * (q.2 i : ℝ)) -
              (1 / 2 : ℝ) * (q.1 i : ℝ) ^ 2)) ∘ (fun r ↦ (thinTrainCount r, r.2)) := by
        ext r; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgrad_id i, thinTestEuclid_apply]; simp [g]; ring
      rw [heq]; refine hpair.integrable_comp (integrable_finsetSum Finset.univ fun i _ ↦ ?_)
      exact (((integrable_coord_poissonVecMeasure _ i).mul_prod
        (integrable_coord_poissonVecMeasure _ i)).const_mul _).sub
        (((integrable_coord_pow_poissonVecMeasure _ i 2).comp_fst Qp).const_mul _)
    simp_rw [bregmanDivergence_eq_sum]
    exact (hφW.sub ((poisson_binomial_thinning_hasLaw_train μ p).integrable_comp hφg)).sub h3
  have hF2 : MemLp (shrunkLoss φ g) 2 ((poissonVecMeasure μ).prod (poissonVecMeasure μ)) := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    refine (((integrable_sum_fourth_poissonVecMeasure μ).const_mul 8).comp_snd _ |>.add
      (((integrable_sum_fourth_poissonVecMeasure μ).const_mul 2).comp_fst _)).mono'
      Measurable.of_discrete.aestronglyMeasurable (.of_forall fun r ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hloss : shrunkLoss φ g r = ∑ i : Fin n, ((r.2 i : ℝ) - 1 / 2 * (r.1 i : ℝ)) ^ 2 := by
      simp [shrunkLoss_def, φ, g, bregmanDivergence_sqPotential, EuclideanSpace.norm_sq_eq]
    have hs : shrunkLoss φ g r ≤
        2 * ∑ i : Fin n, (r.2 i : ℝ) ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin n, (r.1 i : ℝ) ^ 2 := by
      rw [hloss, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg ((r.2 i : ℝ) + 1 / 2 * (r.1 i : ℝ))]
    have hsq := pow_le_pow_left₀ (hloss ▸ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hs 2
    nlinarith [sq_nonneg
      (2 * ∑ i : Fin n, (r.2 i : ℝ) ^ 2 - (1 / 2 : ℝ) * ∑ i : Fin n, (r.1 i : ℝ) ^ 2)]
  have hScore := hD2.add hG2
  have hScoreCount : Integrable (fun y ↦ (cbNoiselessDiagScore φ g y) ^ 2 * ∑ i : Fin n, (y i : ℝ))
      (poissonVecMeasure μ) := by
    rw [show (fun y : Fin n → ℕ ↦ (cbNoiselessDiagScore φ g y) ^ 2 * ∑ i : Fin n, (y i : ℝ)) =
        fun y ↦ (5 / 4 : ℝ) ^ 2 * ∑ j : Fin n, ∑ k : Fin n,
          ∑ i : Fin n, (y i : ℝ) ^ 2 * (y k : ℝ) ^ 2 * (y j : ℝ) by
      ext y; rw [cbNoiselessDiagScore_def, hD_diag y, hG_dot y,
        show (1 / 4 : ℝ) * ∑ i : Fin n, (y i : ℝ) ^ 2 + ∑ i, (y i : ℝ) ^ 2 =
          (5 / 4 : ℝ) * ∑ i : Fin n, (y i : ℝ) ^ 2 by ring, mul_pow, mul_assoc]
      simp only [sq, Finset.sum_mul, Finset.mul_sum]]
    refine (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    refine ((integrable_coord_mul_pow_poissonVecMeasure μ i k 4 4).add
      (integrable_coord_pow_poissonVecMeasure μ j 2)).mono'
      Measurable.of_discrete.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ((y i : ℝ) ^ 2 * (y k : ℝ) ^ 2 - (y j : ℝ)) ^ 2 =
        (y i : ℝ) ^ 4 * (y k : ℝ) ^ 4 - 2 * ((y i : ℝ) ^ 2 * (y k : ℝ) ^ 2 * (y j : ℝ)) +
          (y j : ℝ) ^ 2 := by ring
    nlinarith [sq_nonneg ((y i : ℝ) ^ 2 * (y k : ℝ) ^ 2 - (y j : ℝ)),
      sq_nonneg ((y i : ℝ) ^ 2 * (y k : ℝ) ^ 2), sq_nonneg (y j : ℝ)]
  have hGrad2 : ∀ i, MemLp (fun y ↦ partialDeriv φ i (g y)) 2 (poissonVecMeasure μ) := fun i ↦ by
    simp_rw [hgrad_id i]; exact memLp_coord_poissonVecMeasure μ i 2
  obtain ⟨C, hC0, hC⟩ := cbRVar_bound hq_mem hScore hScoreCount hGrad2
  exact ⟨⟨hB, hp_pos, hMem, hφY, hφW, hφg, hgg, hgrad, hDW⟩, ⟨hp_lt, hF2⟩,
    ⟨hq_mem, hpq, hScore, hScoreCount, hGrad2⟩, ⟨hB, hD2, hG2, hEnv⟩,
    cb_mse_decomp hB hp_pos hMem hφY hφW hφg hgg hgrad hDW, cbBias_eq_integral hp_lt hF2,
    ⟨C, hC0, hC B p hB hp_pos hpq⟩, cbIVar_limsup_le hB hD2 hG2 hEnv⟩

end Papers.arxiv_2212_01943
