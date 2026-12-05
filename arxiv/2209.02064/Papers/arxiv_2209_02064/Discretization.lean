module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02064.Defs
public import Papers.arxiv_2209_02064.DivergenceAndSampling
public import Papers.arxiv_2209_02064.BernsteinIdentities
public import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# GRASP Discretization Theory (`arXiv:2209.02064v1`)

Formalization of the multinomial discretization theory, rank-probability identities,
$f$-divergence bounds, and `K → ∞`, `L → ∞` limits of Javanmard and Mehrabi,
*GRASP: A Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`), using
standard Lean axioms: multinomial counts (`hasLaw_graspCounts_multinomial`), rank-label
probabilities (`prob_graspLabel_eq_bernsteinBlock_integral`), $f$-divergence density bridges,
distribution-free Proposition 3, Theorem 1, and Proposition 4, and Model-X Proposition 7 and
Theorem 3.
-/

namespace Papers.arxiv_2209_02064

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

public section

/-! ### Part 1: Multinomial Law, Rank Probabilities, and $f$-Divergence Bridge -/

/-- For i.i.d. `labels : Fin n → Ω → Fin L` with categorical law `p`, `labelCounts` has law
`multinomialMeasure n p` (Propositions 3 and 7 of `arXiv:2209.02064v1`). -/
theorem hasLaw_graspCounts_multinomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n L : ℕ} {labels : Fin n → Ω → Fin L} {p : Convexity.StdSimplex ℝ≥0 (Fin L)}
    (hind : iIndepFun labels P)
    (hlaw : ∀ j : Fin n, HasLaw (labels j) (TauCeti.Probability.categoricalMeasure p) P) :
    HasLaw (fun ω => labelCounts (fun j => labels j ω))
      (TauCeti.Probability.multinomialMeasure n p) P := by
  rw [show (fun ω => labelCounts (fun j => labels j ω)) = fun ω i =>
      (Finset.univ.filter fun j => labels j ω = i).card from
    funext fun ω => funext fun i => labelCounts_def (fun j => labels j ω) i]
  simpa using hind.hasLaw_card_filter_multinomialMeasure hlaw Finset.univ

private lemma integrableOn_psi_and_integral_eq_one {lawO lawC : Measure ℝ}
    [IsProbabilityMeasure lawO] {psi : ℝ → ℝ} (hpsi_nn : ∀ u, 0 ≤ psi u)
    (hpsi_m : Measurable psi) (hmap : lawO.map (cdf lawC) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (psi u))) :
    IntegrableOn psi (Icc (0 : ℝ) 1) volume ∧ ∫ u in (0 : ℝ)..1, psi u = 1 := by
  have h1 : (1 : ℝ≥0∞) = ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (psi u) := by
    have h := congrArg (fun μ : Measure ℝ => μ Set.univ) hmap
    rwa [Measure.map_apply (cdf lawC).mono.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact ⟨⟨hpsi_m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hpsi_nn)).mpr (h1 ▸ ENNReal.one_lt_top)⟩,
    by rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall hpsi_nn) hpsi_m.aestronglyMeasurable, ← h1]; simp⟩

private lemma integral_bernsteinBlockMeasure_eq {K L : ℕ} (_hL : 0 < L) (ℓ : Fin L) (g : ℝ → ℝ) :
    ∫ u, g u ∂((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
        fun u => ENNReal.ofReal ((L : ℝ) * bernsteinBlock K L ℓ u)) =
      (L : ℝ) * ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * g u := by
  change ∫ u, g u ∂((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      fun u => (Real.toNNReal ((L : ℝ) * bernsteinBlock K L ℓ u) : ℝ≥0∞)) = _
  have hm : Measurable (fun u => Real.toNNReal ((L : ℝ) * bernsteinBlock K L ℓ u)) :=
    (measurable_const.mul (continuous_bernsteinBlock K L ℓ).measurable).real_toNNReal
  rw [integral_withDensity_eq_integral_smul hm, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_; filter_upwards with u hu
  rw [Set.uIoc_of_le zero_le_one] at hu
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _)
    (bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩)), mul_assoc]

private lemma bin_Ioc_subset {L : ℕ} (hL : 0 < L) (ℓ : Fin L) :
    Ioc ((ℓ.val : ℝ) / (L : ℝ)) (((ℓ.val : ℝ) + 1) / (L : ℝ)) ⊆ Ioc (0 : ℝ) 1 := fun _ hu =>
  ⟨lt_of_le_of_lt (by positivity) hu.1,
    hu.2.trans ((div_le_one (Nat.cast_pos.mpr hL)).mpr (by exact_mod_cast ℓ.isLt))⟩

/-- Rank-label probability identity (Equations (14) and (26) of `arXiv:2209.02064v1`). -/
theorem prob_graspLabel_eq_bernsteinBlock_integral {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L)
    {lawO lawC : Measure ℝ} [IsProbabilityMeasure lawC] {psi : ℝ → ℝ}
    (hpsi_nonneg : ∀ u, 0 ≤ psi u) (hpsi_meas : Measurable psi) (hmap : lawO.map (cdf lawC) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun u => ENNReal.ofReal (psi u))) :
    (lawO.prod (Measure.pi fun _ : Fin (K * L - 1) => lawC)).real
        {z : ℝ × (Fin (K * L - 1) → ℝ) | graspLabelOfRank K hL (graspRank z.1 z.2) = ℓ} =
      ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * psi u := by
  classical
  set M : ℕ := K * L - 1; set πC : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => lawC
  have hKL : M + 1 = K * L := Nat.sub_add_cancel (Nat.mul_pos hK hL)
  have hmeas_card (j : ℕ) : MeasurableSet {z : ℝ × (Fin M → ℝ) |
      (Finset.univ.filter fun i : Fin M => z.2 i ≤ z.1).card = j} :=
    (show Measurable fun z : ℝ × (Fin M → ℝ) =>
        (Finset.univ.filter fun i : Fin M => z.2 i ≤ z.1).card by
      simp only [Finset.card_filter]; exact Finset.measurable_sum _ fun i _ => Measurable.ite
        (measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
        measurable_const measurable_const) (measurableSet_singleton j)
  have hslice_j (t : ℝ) (j : ℕ) :
      πC {tc : Fin M → ℝ | (Finset.univ.filter fun i : Fin M => tc i ≤ t).card = j} =
        ENNReal.ofReal (bernsteinPoly M j (cdf lawC t)) := by
    let E_S (S : Finset (Fin M)) := Set.univ.pi fun i => if i ∈ S then Iic t else Ioi t
    have hEqSet : {tc : Fin M → ℝ | (Finset.univ.filter fun i : Fin M => tc i ≤ t).card = j} =
        ⋃ S ∈ (Finset.univ : Finset (Fin M)).powersetCard j, E_S S := by
      ext tc; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, E_S, Set.mem_univ_pi]
      exact ⟨fun hc => ⟨_, hc, fun i => by by_cases h : tc i ≤ t <;> simp [h, not_le.mp]⟩,
        fun ⟨S, _, hS⟩ => by rwa [show (Finset.univ.filter fun i : Fin M => tc i ≤ t) = S by
          ext i; have hi := hS i; by_cases h : i ∈ S <;> simp_all]⟩
    have hIic : lawC (Iic t) = ENNReal.ofReal (cdf lawC t) := by
      rw [ProbabilityTheory.cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hIoi : lawC (Ioi t) = ENNReal.ofReal (1 - cdf lawC t) := by
      rw [show Ioi t = (Iic t)ᶜ by ext; simp, measure_compl measurableSet_Iic
        (measure_ne_top _ _), measure_univ, hIic, ← ENNReal.ofReal_one,
        ENNReal.ofReal_sub 1 (cdf_nonneg lawC t)]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
        πC (E_S S) = ENNReal.ofReal ((cdf lawC t) ^ j * (1 - cdf lawC t) ^ (M - j)) :=
      fun S hS => by
      rw [Finset.mem_powersetCard] at hS; rw [Measure.pi_pi,
        show ∏ i : Fin M, lawC (if i ∈ S then Iic t else Ioi t) = (∏ _i ∈ S,
          ENNReal.ofReal (cdf lawC t)) * (∏ _i ∈ Sᶜ, ENNReal.ofReal (1 - cdf lawC t)) by
          rw [← Finset.prod_mul_prod_compl S]; congr 1 <;> refine Finset.prod_congr rfl
            fun i hi => ?_
          · simp [hi, hIic]
          · simp [Finset.mem_compl.mp hi, hIoi],
        Finset.prod_const, Finset.prod_const, hS.2, Finset.card_compl, Fintype.card_fin, hS.2,
        ENNReal.ofReal_mul (pow_nonneg (cdf_nonneg lawC t) j), ENNReal.ofReal_pow
        (cdf_nonneg lawC t), ENNReal.ofReal_pow (sub_nonneg.mpr (cdf_le_one lawC t))]
    rw [hEqSet, measure_biUnion_finset (fun S₁ _ S₂ _ hne => Set.disjoint_left.mpr fun tc h₁ h₂ =>
        hne <| Finset.ext fun i => by
          have hi₁ := h₁ i (Set.mem_univ i); have hi₂ := h₂ i (Set.mem_univ i)
          by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all <;> linarith)
      (fun S _ => MeasurableSet.univ_pi fun i => by
        split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]),
      Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, bernsteinPoly_def, ENNReal.ofReal_mul (mul_nonneg
        (Nat.cast_nonneg _) (pow_nonneg (cdf_nonneg lawC t) j)), ENNReal.ofReal_mul
        (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul (pow_nonneg
        (cdf_nonneg lawC t) j), mul_assoc]
  set ASet : Set (ℝ × (Fin M → ℝ)) := {z | graspLabelOfRank K hL (graspRank z.1 z.2) = ℓ}
  have hASet_eq : ASet = ⋃ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
      {z : ℝ × (Fin M → ℝ) | (Finset.univ.filter fun i : Fin M => z.2 i ≤ z.1).card = j} := by
    ext ⟨t, tc⟩; simp only [ASet, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico]
    have hr := graspRank_mem_Icc t tc; rw [hKL] at hr
    rw [graspLabelOfRank_eq_iff hK hL hr.1 hr.2, graspRank_def, mul_comm ℓ.val K,
      mul_comm (ℓ.val + 1) K]
    exact ⟨fun ⟨h1, h2⟩ => ⟨_, ⟨by omega, by omega⟩, rfl⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
  have hprod_meas : (lawO.prod πC) ASet =
      ∫⁻ t, ENNReal.ofReal (bernsteinBlock K L ℓ (cdf lawC t)) ∂lawO := by
    rw [Measure.prod_apply (hASet_eq ▸ Finset.measurableSet_biUnion _ fun j _ => hmeas_card j)]
    refine lintegral_congr fun t => ?_
    have hdisj : Set.PairwiseDisjoint (Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)) : Set ℕ)
        (fun j => {tc : Fin M → ℝ | (Finset.univ.filter fun i : Fin M => tc i ≤ t).card = j}) :=
      fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ => hne (h₁.symm.trans h₂)
    rw [show Prod.mk t ⁻¹' ASet = ⋃ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
        {tc : Fin M → ℝ | (Finset.univ.filter fun i : Fin M => tc i ≤ t).card = j} by
        rw [hASet_eq]; ext; simp, measure_biUnion_finset hdisj fun j _ =>
        (hmeas_card j).preimage (measurable_const.prodMk measurable_id), Finset.sum_congr rfl
        fun j _ => hslice_j t j, bernsteinBlock_def, ENNReal.ofReal_sum_of_nonneg fun j _ =>
        bernsteinPoly_nonneg M j ⟨cdf_nonneg lawC t, cdf_le_one lawC t⟩]
  rw [Measure.real, hprod_meas, ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      fun t => bernsteinBlock_nonneg K L ℓ ⟨cdf_nonneg lawC t, cdf_le_one lawC t⟩)
      ((continuous_bernsteinBlock K L ℓ).measurable.comp
        (cdf lawC).mono.measurable).aestronglyMeasurable, ← MeasureTheory.integral_map
      (cdf lawC).mono.measurable.aemeasurable
      (continuous_bernsteinBlock K L ℓ).measurable.aestronglyMeasurable, hmap]
  change ∫ u, bernsteinBlock K L ℓ u ∂((volume.restrict (Icc 0 1)).withDensity
      fun u => (Real.toNNReal (psi u) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hpsi_meas.real_toNNReal,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_congr fun u _ => by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hpsi_nonneg u), mul_comm]

/-- Each distribution-free bin probability `distFreeBinProb A K L ℓ` is nonnegative. -/
theorem distFreeBinProb_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    (A : DistFreeCdfAssumption 𝒳 P_X) (K L : ℕ) (ℓ : Fin L) : 0 ≤ distFreeBinProb A K L ℓ := by
  rw [distFreeBinProb_def]; refine integral_nonneg fun x => ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
    mul_nonneg (bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩) (A.psi_nonneg x u)

private lemma integrableOn_bernsteinBlock_mul_psi {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L)
    {psi : ℝ → ℝ} (hpsi_nonneg : ∀ u, 0 ≤ psi u) (hpsi_meas : Measurable psi)
    (hpsi_int : IntegrableOn psi (Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun u => bernsteinBlock K L ℓ u * psi u) (Ioc (0 : ℝ) 1) volume :=
  (hpsi_int.mono_set Set.Ioc_subset_Icc_self).mono'
    ((continuous_bernsteinBlock K L ℓ).measurable.mul hpsi_meas).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩) (hpsi_nonneg u))]
      exact mul_le_of_le_one_left (hpsi_nonneg u) (bernsteinBlock_le_one hK hL ℓ ⟨hu.1.le, hu.2⟩))

/-- Distribution-free bin probabilities sum to `1` across `ℓ : Fin L`. -/
theorem sum_distFreeBinProb_eq_one {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) : ∑ ℓ : Fin L, distFreeBinProb A K L ℓ = 1 := by
  have h1 (x : 𝒳) := have := A.isProb_lawO x; integrableOn_psi_and_integral_eq_one
    (A.psi_nonneg x) (A.measurable_psi.comp (measurable_const.prodMk measurable_id))
    (A.map_cdf_lawO x)
  have hint_in (ℓ : Fin L) : Integrable (fun x =>
      ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi x u) P_X := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine Integrable.of_bound ((((continuous_bernsteinBlock K L ℓ).measurable.comp
      measurable_snd).mul A.measurable_psi).stronglyMeasurable.integral_prod_right
      |>.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun u hu =>
      mul_nonneg (bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩) (A.psi_nonneg x u))]
    exact (setIntegral_mono_on (integrableOn_bernsteinBlock_mul_psi hK hL ℓ (A.psi_nonneg x)
      (A.measurable_psi.comp (measurable_const.prodMk measurable_id)) (h1 x).1)
      ((h1 x).1.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun u hu =>
        mul_le_of_le_one_left (A.psi_nonneg x u)
          (bernsteinBlock_le_one hK hL ℓ ⟨hu.1.le, hu.2⟩)).trans_eq
      (by rw [← intervalIntegral.integral_of_le zero_le_one]; exact (h1 x).2)
  simp_rw [distFreeBinProb_def]; rw [← integral_finset_sum_real Finset.univ fun ℓ _ => hint_in ℓ]
  simp [show ∀ x, ∑ ℓ : Fin L, ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * A.psi x u = 1 from
    fun x => by
      rw [← intervalIntegral_finset_sum _ fun ℓ _ =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (integrableOn_bernsteinBlock_mul_psi hK hL ℓ (A.psi_nonneg x)
            (A.measurable_psi.comp (measurable_const.prodMk measurable_id)) (h1 x).1),
        show (fun u => ∑ ℓ : Fin L, bernsteinBlock K L ℓ u * A.psi x u) = A.psi x by
          ext u; rw [← Finset.sum_mul, sum_bernsteinBlock_eq_one hK hL, one_mul]]; exact (h1 x).2]

/-- Unconditional bin probabilities in the Model-X setting are nonnegative. -/
theorem modelXBinProb_nonneg (A : ModelXCdfAssumption) (K L : ℕ) (ℓ : Fin L) :
    0 ≤ modelXBinProb A K L ℓ := by
  rw [modelXBinProb_def, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
    mul_nonneg (bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩) (A.psi_nonneg u)

/-- Model-X bin probabilities sum to `1` across `ℓ : Fin L`. -/
theorem sum_modelXBinProb_eq_one (A : ModelXCdfAssumption) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) : ∑ ℓ : Fin L, modelXBinProb A K L ℓ = 1 := by
  have := A.isProb_lawO
  have h1 := integrableOn_psi_and_integral_eq_one A.psi_nonneg A.measurable_psi A.map_cdf_lawO
  simp_rw [modelXBinProb_def]
  rw [← intervalIntegral_finset_sum (g := fun ℓ u => bernsteinBlock K L ℓ u * A.psi u) _
    (fun ℓ _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_bernsteinBlock_mul_psi hK hL ℓ A.psi_nonneg A.measurable_psi h1.1))]
  simp_rw [← Finset.sum_mul, sum_bernsteinBlock_eq_one hK hL, one_mul]; exact h1.2

/-- Distribution-free rank-label probability equals `distFreeBinProb A K L ℓ` (Eq. (14)). -/
theorem prob_graspLabel_eq_distFreeBinProb {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    (A : DistFreeCdfAssumption 𝒳 P_X) {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) :
    ∫ x, (A.lawO x |>.prod (Measure.pi fun _ : Fin (K * L - 1) => A.lawC x)).real
        {z : ℝ × (Fin (K * L - 1) → ℝ) | graspLabelOfRank K hL (graspRank z.1 z.2) = ℓ} ∂P_X =
      distFreeBinProb A K L ℓ :=
  (distFreeBinProb_def A K L ℓ).symm ▸ integral_congr_ae (Filter.Eventually.of_forall fun x =>
    have := A.isProb_lawC x
    prob_graspLabel_eq_bernsteinBlock_integral hK hL ℓ (A.psi_nonneg x)
      (A.measurable_psi.comp (measurable_const.prodMk measurable_id)) (A.map_cdf_lawO x))

/-- Model-X rank-label probability equals `modelXBinProb A K L ℓ` (Eq. (26)). -/
theorem prob_graspLabel_eq_modelXBinProb (A : ModelXCdfAssumption) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) :
    (A.lawO.prod (Measure.pi fun _ : Fin (K * L - 1) => A.lawC)).real
        {z : ℝ × (Fin (K * L - 1) → ℝ) | graspLabelOfRank K hL (graspRank z.1 z.2) = ℓ} =
      modelXBinProb A K L ℓ :=
  have := A.isProb_lawC
  (modelXBinProb_def A K L ℓ).symm ▸ prob_graspLabel_eq_bernsteinBlock_integral hK hL ℓ
    A.psi_nonneg A.measurable_psi A.map_cdf_lawO

/-- Change-of-variables identity relating `∫_0^1 f(ψ(u)) du` to `fDivDensity f volume fO fC`. -/
theorem integral_f_psi_eq_fDivDensity {f : ℝ → ℝ} (hf_cont : Continuous f)
    {lawC : Measure ℝ} [IsProbabilityMeasure lawC] {fO fC psi : ℝ → ℝ}
    (hlawC : lawC = volume.withDensity (fun t => ENNReal.ofReal (fC t)))
    (hfC_nonneg : ∀ t, 0 ≤ fC t) (hfC_meas : Measurable fC) (hpsi_meas : Measurable psi)
    (hpsi_ae : (fun t => psi (cdf lawC t)) =ᵐ[lawC] (fun t => fO t / fC t)) :
    ∫ u in (0 : ℝ)..1, f (psi u) = fDivDensity f volume fO fC := by
  have : NullSingletonClass lawC :=
    ⟨fun t => (hlawC ▸ withDensity_absolutelyContinuous _ _) (by simp)⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← Measure.cdf_map_eq_volume_restrict lawC, MeasureTheory.integral_map (f := fun u => f (psi u))
      (cdf lawC).mono.measurable.aemeasurable
      (hf_cont.measurable.comp hpsi_meas).aestronglyMeasurable,
    integral_congr_ae (hpsi_ae.mono fun t ht => congrArg f ht), hlawC]
  change ∫ t, f (fO t / fC t) ∂(volume.withDensity fun t => (Real.toNNReal (fC t) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hfC_meas.real_toNNReal, fDivDensity_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    dsimp only; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hfC_nonneg t)])

private lemma rnDeriv_eq_div_ae {lawO lawC : Measure ℝ} [IsProbabilityMeasure lawC] {fO fC : ℝ → ℝ}
    (hlawO : lawO = volume.withDensity (fun t => ENNReal.ofReal (fO t)))
    (hlawC : lawC = volume.withDensity (fun t => ENNReal.ofReal (fC t)))
    (hfO_nonneg : ∀ t, 0 ≤ fO t) (hfC_nonneg : ∀ t, 0 ≤ fC t)
    (hfO_meas : Measurable fO) (hfC_meas : Measurable fC) (hac : lawO ≪ lawC) :
    (fun t => (lawO.rnDeriv lawC t).toReal) =ᵐ[lawC] (fun t => fO t / fC t) := by
  have hm : Measurable (fun t => ENNReal.ofReal (fO t / fC t)) :=
    ENNReal.measurable_ofReal.comp (hfO_meas.div hfC_meas)
  have hs0 : MeasurableSet (fC ⁻¹' {0}) := hfC_meas (measurableSet_singleton 0)
  have hzero_null : lawO (fC ⁻¹' {0}) = 0 := hac (by
    rw [hlawC, withDensity_apply _ hs0, setLIntegral_eq_zero_iff hs0
      (show Measurable fun t => ENNReal.ofReal (fC t) from ENNReal.measurable_ofReal.comp hfC_meas)]
    exact Filter.Eventually.of_forall fun t ht => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at ht; simp [ht])
  rw [hlawO, withDensity_apply _ hs0, setLIntegral_eq_zero_iff hs0
    (show Measurable fun t => ENNReal.ofReal (fO t) from ENNReal.measurable_ofReal.comp hfO_meas)]
    at hzero_null
  have hwd : lawC.withDensity (fun t => ENNReal.ofReal (fO t / fC t)) = lawO := by
    have hmul : (volume.withDensity fun t => ENNReal.ofReal (fC t)).withDensity
        (fun t => ENNReal.ofReal (fO t / fC t)) =
        volume.withDensity (fun t => ENNReal.ofReal (fC t) * ENNReal.ofReal (fO t / fC t)) :=
      (withDensity_mul volume (ENNReal.measurable_ofReal.comp hfC_meas) hm).symm
    rw [hlawC, hmul, hlawO]
    refine withDensity_congr_ae (hzero_null.mono fun t ht => ?_); dsimp only
    by_cases h0 : fC t = 0
    · simp [h0, le_antisymm (ENNReal.ofReal_eq_zero.mp (ht (by simpa using h0))) (hfO_nonneg t)]
    · rw [← ENNReal.ofReal_mul (hfC_nonneg t), mul_div_cancel₀ _ h0]
  exact (hwd ▸ Measure.rnDeriv_withDensity lawC hm).mono fun t ht => by
    dsimp only at ht ⊢; rw [ht, ENNReal.toReal_ofReal (div_nonneg (hfO_nonneg t) (hfC_nonneg t))]

private lemma fDiv_shift_eq_ofReal_integral_density {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) {d : ℝ → ℝ}
    (hd_eq : (fun t => (μ.rnDeriv ν t).toReal) =ᵐ[ν] d) (hint_d : Integrable (fun t => f (d t)) ν) :
    InformationTheory.fDiv (fun t => f t - f 1) μ ν =
      ENNReal.ofReal ((∫ t, f (d t) ∂ν) - f 1) ∧ 0 ≤ (∫ t, f (d t) ∂ν) - f 1 := by
  have hcongr : (fun t => f (μ.rnDeriv ν t).toReal) =ᵐ[ν] (fun t => f (d t)) :=
    hd_eq.mono fun _ ht => congrArg f ht
  have hint := hint_d.congr hcongr.symm
  set g : ℝ → ℝ := fun t => f t - f 1; set a : ℝ := InformationTheory.fDivSubgrad g
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g :=
    (hf_cvx.sub (concaveOn_const (f 1) convex_univ)).subset (Set.subset_univ _) (convex_Ioi 0)
  have hg_cont : Continuous g := hf_cont.sub continuous_const; have hg1 : g 1 = 0 := sub_self (f 1)
  have ha_pos : ∀ t > 0, a * (t - 1) ≤ g t := fun _ => InformationTheory.fDivSubgrad_spec hg_cvx hg1
  have ha_nn (t : ℝ) (ht : 0 ≤ t) : a * (t - 1) ≤ g t := ht.eq_or_lt.elim (fun h => by
    subst h; exact sub_nonneg.mp (ge_of_tendsto (((hg_cont.sub (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (by filter_upwards [self_mem_nhdsWithin] with s hs using sub_nonneg.mpr (ha_pos s hs))))
    (ha_pos t)
  have hrn_1 : ∫⁻ x, ENNReal.ofReal (μ.rnDeriv ν x).toReal ∂ν = 1 := by
    rw [lintegral_congr_ae ((μ.rnDeriv_ne_top ν).mono fun _ hx => ENNReal.ofReal_toReal hx),
      Measure.lintegral_rnDeriv hμν, measure_univ]
  have hrn_int : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    ⟨(μ.measurable_rnDeriv ν).ennreal_toReal.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ =>
        ENNReal.toReal_nonneg)).mpr (hrn_1 ▸ ENNReal.one_lt_top)⟩
  have hdiff_int :
      Integrable (fun x => g (μ.rnDeriv ν x).toReal - a * ((μ.rnDeriv ν x).toReal - 1)) ν :=
    (hint.sub (integrable_const (f 1))).sub ((hrn_int.sub (integrable_const 1)).const_mul a)
  have hdiff_eq : ∫ x, (g (μ.rnDeriv ν x).toReal - a * ((μ.rnDeriv ν x).toReal - 1)) ∂ν =
      (∫ x, f (d x) ∂ν) - f 1 := by
    have hmean : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ =>
        ENNReal.toReal_nonneg) (μ.measurable_rnDeriv ν).ennreal_toReal.aestronglyMeasurable,
        hrn_1]; simp
    rw [integral_sub (show Integrable (fun x => g (μ.rnDeriv ν x).toReal) ν from
          hint.sub (integrable_const (f 1)))
        (show Integrable (fun x => a * ((μ.rnDeriv ν x).toReal - 1)) ν from
          (hrn_int.sub (integrable_const 1)).const_mul a),
      show ∫ x, g (μ.rnDeriv ν x).toReal ∂ν = (∫ x, f (μ.rnDeriv ν x).toReal ∂ν) - f 1 by
        dsimp only [g]; rw [integral_sub hint (integrable_const (f 1)), integral_const]; simp,
      integral_const_mul, integral_sub hrn_int (integrable_const 1), integral_const, hmean,
      integral_congr_ae hcongr]; simp
  refine ⟨?_, by rw [← hdiff_eq]; exact integral_nonneg fun _ =>
    sub_nonneg.mpr (ha_nn _ ENNReal.toReal_nonneg)⟩
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hg_cvx hg1 ha_pos hμν,
    lintegral_congr fun x =>
      ((ENNReal.toReal_nonneg : 0 ≤ (μ.rnDeriv ν x).toReal).eq_or_lt.elim (fun h => by
        rw [← h]; exact tendsto_nhds_unique (((InformationTheory.continuousOn_fDivShifted
          hg_cvx hg1 ha_pos 0 (show (0 : ℝ) ∈ Ici 0 from le_rfl)).tendsto.mono_left
          (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)).congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact InformationTheory.fDivShifted_of_pos g a hs))
          (((ENNReal.continuous_ofReal.comp (hg_cont.sub (continuous_const.mul
            (continuous_id.sub continuous_const)))).continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds)) (InformationTheory.fDivShifted_of_pos g a)),
    ← ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun _ => sub_nonneg.mpr (ha_nn _ ENNReal.toReal_nonneg)),
    hdiff_eq]

/-- Bridge between `fDivDensity` and `InformationTheory.fDiv` for shifted convex generators. -/
theorem fDiv_shift_eq_ofReal_fDivDensity {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {lawO lawC : Measure ℝ} [IsProbabilityMeasure lawO]
    [IsProbabilityMeasure lawC] {fO fC : ℝ → ℝ}
    (hlawO : lawO = volume.withDensity (fun t => ENNReal.ofReal (fO t)))
    (hlawC : lawC = volume.withDensity (fun t => ENNReal.ofReal (fC t)))
    (hfO_nonneg : ∀ t, 0 ≤ fO t) (hfC_nonneg : ∀ t, 0 ≤ fC t)
    (hfO_meas : Measurable fO) (hfC_meas : Measurable fC) (hac : lawO ≪ lawC)
    (hint : Integrable (fun t => f (fO t / fC t)) lawC) :
    InformationTheory.fDiv (fun t => f t - f 1) lawO lawC =
      ENNReal.ofReal (fDivDensity f volume fO fC - f 1) ∧
      0 ≤ fDivDensity f volume fO fC - f 1 := by
  have hres := fDiv_shift_eq_ofReal_integral_density hf_cvx hf_cont hac
    (rnDeriv_eq_div_ae hlawO hlawC hfO_nonneg hfC_nonneg hfO_meas hfC_meas hac) hint
  rwa [show ∫ t, f (fO t / fC t) ∂lawC = fDivDensity f volume fO fC by
    rw [hlawC, fDivDensity_def]; change ∫ t, f (fO t / fC t) ∂(volume.withDensity fun t =>
      (Real.toNNReal (fC t) : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul hfC_meas.real_toNNReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hfC_nonneg t)])] at hres

private lemma graspCondDensity_ae_Ioc (η ηHat : ℝ) :
    (∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) ηHat), graspCondDensity η ηHat w = η / ηHat) ∧
      (∀ᵐ w ∂volume.restrict (Ioc ηHat 1),
        graspCondDensity η ηHat w = (1 - η) / (1 - ηHat)) :=
  ⟨by filter_upwards [ae_restrict_of_ae (show ∀ᵐ w ∂volume, w ≠ ηHat by rw [ae_iff]; simp),
        ae_restrict_mem measurableSet_Ioc] with w hw hm
      simp [graspCondDensity_def, show w ∈ Ico (0 : ℝ) ηHat from ⟨hm.1.le, lt_of_le_of_ne hm.2 hw⟩],
   by filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hm
      simp [graspCondDensity_def, show w ∉ Ico (0 : ℝ) ηHat from fun h => not_lt.mpr hm.1.le h.2,
        show w ∈ Icc ηHat 1 from ⟨hm.1.le, hm.2⟩]⟩

private lemma intervalIntegrable_f_graspCondDensity (f : ℝ → ℝ) {η ηHat : ℝ}
    (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) :
    IntervalIntegrable (fun w => f (graspCondDensity η ηHat w)) volume 0 ηHat ∧
      IntervalIntegrable (fun w => f (graspCondDensity η ηHat w)) volume ηHat 1 :=
  ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hHat0.le).mpr
    ((integrableOn_const (C := f (η / ηHat)) (hs := measure_Ioc_lt_top.ne)).congr_fun_ae
      ((graspCondDensity_ae_Ioc η ηHat).1.mono fun _ hw => (congrArg f hw).symm)),
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hHat1.le).mpr
    ((integrableOn_const (C := f ((1 - η) / (1 - ηHat)))
      (hs := measure_Ioc_lt_top.ne)).congr_fun_ae
      ((graspCondDensity_ae_Ioc η ηHat).2.mono fun _ hw => (congrArg f hw).symm))⟩

/-- Canonical $f$-divergence between `graspCondLaw η ηHat` and `uniformMeasure 0 1`. -/
theorem fDiv_shift_graspCondLaw_uniformMeasure {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {η ηHat : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) :
    InformationTheory.fDiv (fun t => f t - f 1) (graspCondLaw η ηHat)
        (TauCeti.Probability.uniformMeasure 0 1) =
      ENNReal.ofReal (bernFDiv f η ηHat - f 1) ∧ 0 ≤ bernFDiv f η ηHat - f 1 := by
  have := isProbabilityMeasure_graspCondLaw hη0 hη1 hHat0 hHat1
  have hwd := graspCondLaw_eq_withDensity_uniform η hHat0 hHat1
  have hrn' := Measure.rnDeriv_withDensity (TauCeti.Probability.uniformMeasure 0 1)
    (show Measurable fun w => ENNReal.ofReal (graspCondDensity η ηHat w) from
      ENNReal.measurable_ofReal.comp (measurable_graspCondDensity η ηHat))
  rw [← hwd] at hrn'
  obtain ⟨hi1, hi2⟩ := intervalIntegrable_f_graspCondDensity f hHat0 hHat1
  have hres := fDiv_shift_eq_ofReal_integral_density hf_cvx hf_cont
    (hwd ▸ withDensity_absolutelyContinuous _ _) (hrn'.mono fun w hw => by
      dsimp only at hw ⊢
      rw [hw, ENNReal.toReal_ofReal (graspCondDensity_nonneg hη0 hη1 hHat0 hHat1 w)])
    (TauCeti.Probability.integrable_uniformMeasure
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hi1.trans hi2)))
  rwa [show ∫ w, f (graspCondDensity η ηHat w) ∂TauCeti.Probability.uniformMeasure 0 1 =
      bernFDiv f η ηHat by
    rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simpa using intervalIntegral_f_graspCondDensity f η ⟨hHat0, hHat1⟩] at hres

/-! ### Part 2: Distribution-Free Discretization (Proposition 3, Theorem 1, Proposition 4) -/

/-- **Proposition 3 (`propo: discretize-distance`), Part 1**: discrete $f$-divergence of
distribution-free bin probabilities is bounded above by the expected score $f$-divergence. -/
theorem distFree_discrete_fDiv_le_score_fDiv {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L) (hint : Integrable (fun z : 𝒳 × ℝ => f (A.psi z.1 z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * distFreeBinProb A K L ℓ) ≤
        ∫ x, (∫ u in (0 : ℝ)..1, f (A.psi x u)) ∂P_X ∧
      ∫ x, (∫ u in (0 : ℝ)..1, f (A.psi x u)) ∂P_X =
        ∫ x, fDivDensity f volume (A.fO x) (A.fC x) ∂P_X := by
  refine ⟨?_, integral_congr_ae (Filter.Eventually.of_forall fun x => have := A.isProb_lawC x;
    integral_f_psi_eq_fDivDensity hf_cont (A.lawC_eq_withDensity x) (A.fC_nonneg x)
      (A.measurable_fC x) (A.measurable_psi.comp (measurable_const.prodMk measurable_id))
      (A.psi_comp_cdf_ae x))⟩
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  set ρ : Fin L → Measure ℝ := fun ℓ => (volume.restrict (Ioc 0 1)).withDensity
    fun u => ENNReal.ofReal ((L : ℝ) * bernsteinBlock K L ℓ u)
  have hρ_le (ℓ : Fin L) : ρ ℓ ≤ ENNReal.ofReal (L : ℝ) • volume.restrict (Ioc 0 1) := fun s => by
    rw [withDensity_apply' _ s, smul_apply, smul_eq_mul,
      show ENNReal.ofReal (L : ℝ) * volume.restrict (Ioc 0 1) s =
        ∫⁻ _u in s, ENNReal.ofReal (L : ℝ) ∂volume.restrict (Ioc 0 1) by
        rw [lintegral_const, Measure.restrict_apply_univ]]
    exact setLIntegral_mono_ae (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioc
      fun u hu _ => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (bernsteinBlock_le_one hK hL ℓ ⟨hu.1.le, hu.2⟩)))
  have hprod_eq (ℓ : Fin L) {g : 𝒳 × ℝ → ℝ} (hg : Integrable g (P_X.prod (ρ ℓ))) :
      ∫ z, g z ∂(P_X.prod (ρ ℓ)) = (L : ℝ) *
        ∫ x, (∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * g (x, u)) ∂P_X := by
    have := bernsteinBlockMeasure_isProb hK hL ℓ
    rw [MeasureTheory.integral_prod _ hg, show (fun x => ∫ u, g (x, u) ∂(ρ ℓ)) = fun x =>
      (L : ℝ) * ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * g (x, u) from funext fun x =>
        integral_bernsteinBlockMeasure_eq hL ℓ (fun u => g (x, u)), integral_const_mul]
  have hf_int_prod (ℓ : Fin L) : Integrable (fun z : 𝒳 × ℝ => f (A.psi z.1 z.2))
      (P_X.prod (ρ ℓ)) := (hint.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (by rw [← Measure.prod_smul_right]; exact Measure.prod_mono le_rfl (hρ_le ℓ))
  have hf_int_fib (ℓ : Fin L) : Integrable
      (fun x => ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * f (A.psi x u)) P_X := by
    have := bernsteinBlockMeasure_isProb hK hL ℓ
    refine (((hf_int_prod ℓ).integral_prod_left).const_mul (L : ℝ)⁻¹).congr
      (Filter.Eventually.of_forall fun x => by dsimp only; rw [integral_bernsteinBlockMeasure_eq
        hL ℓ (fun u => f (A.psi x u)), ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul])
  have hℓ_le (ℓ : Fin L) : f ((L : ℝ) * distFreeBinProb A K L ℓ) ≤ (L : ℝ) *
      ∫ x, (∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * f (A.psi x u)) ∂P_X := by
    have := bernsteinBlockMeasure_isProb hK hL ℓ
    have hpsi_int : Integrable (fun z : 𝒳 × ℝ => A.psi z.1 z.2) (P_X.prod (ρ ℓ)) := by
      refine ⟨A.measurable_psi.aestronglyMeasurable, ?_⟩
      change HasFiniteIntegral (fun z : 𝒳 × ℝ => A.psi z.1 z.2) (P_X.prod (ρ ℓ))
      rw [hasFiniteIntegral_iff_ofReal (f := fun z : 𝒳 × ℝ => A.psi z.1 z.2)
        (Filter.Eventually.of_forall fun z => A.psi_nonneg z.1 z.2), MeasureTheory.lintegral_prod
          (fun z : 𝒳 × ℝ => ENNReal.ofReal (A.psi z.1 z.2))
          (ENNReal.measurable_ofReal.comp A.measurable_psi).aemeasurable]
      refine (lintegral_mono fun x : 𝒳 => (lintegral_mono' (hρ_le ℓ) le_rfl).trans_eq (by
        have h1 := have := A.isProb_lawO x; integrableOn_psi_and_integral_eq_one (A.psi_nonneg x)
          (A.measurable_psi.comp (measurable_const.prodMk measurable_id)) (A.map_cdf_lawO x)
        rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal
          (h1.1.mono_set Set.Ioc_subset_Icc_self) (Filter.Eventually.of_forall (A.psi_nonneg x)),
          ← intervalIntegral.integral_of_le zero_le_one, h1.2, ENNReal.ofReal_one,
          mul_one])).trans_lt (by simp)
    have hjen := hf_cvx.map_integral_le hf_cont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hpsi_int (hf_int_prod ℓ)
    rwa [hprod_eq ℓ hpsi_int, ← distFreeBinProb_def, hprod_eq ℓ (hf_int_prod ℓ)] at hjen
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hℓ_le ℓ)
    (inv_nonneg.mpr hLpos.le)).trans_eq ?_
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul,
    ← integral_finset_sum_real Finset.univ fun ℓ _ => hf_int_fib ℓ]
  refine integral_congr_ae ((((MeasureTheory.integrable_prod_iff
    hint.aestronglyMeasurable).mp hint).1).mono fun x hx => ?_)
  dsimp only at hx ⊢
  have hf_x (ℓ : Fin L) : IntervalIntegrable
      (fun u => bernsteinBlock K L ℓ u * f (A.psi x u)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hx.norm.mono'
      ((continuous_bernsteinBlock K L ℓ).measurable.aestronglyMeasurable.mul
        hx.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bernsteinBlock_nonneg K L ℓ
            ⟨hu.1.le, hu.2⟩)]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (bernsteinBlock_le_one hK hL ℓ ⟨hu.1.le, hu.2⟩)))
  rw [← intervalIntegral_finset_sum Finset.univ fun ℓ _ => hf_x ℓ]
  exact intervalIntegral.integral_congr fun u _ => by
    simp_rw [← Finset.sum_mul, sum_bernsteinBlock_eq_one hK hL, one_mul]

/-- **Proposition 3 (`propo: discretize-distance`), Part 2** (Data processing inequality). -/
theorem distFree_score_fDiv_le_bernFDiv {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {η ηHat : 𝒳 → ℝ} {T : 𝒳 → ℝ → ℝ} (x : 𝒳)
    (hη0 : 0 ≤ η x) (hη1 : η x ≤ 1) (hHat0 : 0 < ηHat x) (hHat1 : ηHat x < 1)
    (hT : Measurable (T x)) (hO : A.lawO x = (graspCondLaw (η x) (ηHat x)).map (T x))
    (hC : A.lawC x = (TauCeti.Probability.uniformMeasure 0 1).map (T x))
    (hint : Integrable (fun t => f (A.fO x t / A.fC x t)) (A.lawC x)) :
    fDivDensity f volume (A.fO x) (A.fC x) ≤ bernFDiv f (η x) (ηHat x) := by
  have := A.isProb_lawO x; have := A.isProb_lawC x
  have := isProbabilityMeasure_graspCondLaw hη0 hη1 hHat0 hHat1
  have hdpi := InformationTheory.fDiv_map_le ((hf_cvx.sub (concaveOn_const (f 1)
    convex_univ)).subset (Set.subset_univ _) (convex_Ioi 0)) (sub_self (f 1))
    (graspCondLaw (η x) (ηHat x)) (TauCeti.Probability.uniformMeasure 0 1) hT
  have h1 := fDiv_shift_eq_ofReal_fDivDensity hf_cvx hf_cont (A.lawO_eq_withDensity x)
    (A.lawC_eq_withDensity x) (A.fO_nonneg x) (A.fC_nonneg x) (A.measurable_fO x)
    (A.measurable_fC x) (A.ac_lawO_lawC x) hint
  have h2 := fDiv_shift_graspCondLaw_uniformMeasure hf_cvx hf_cont hη0 hη1 hHat0 hHat1
  change InformationTheory.fDiv (fun t => f t - f 1) ((graspCondLaw (η x) (ηHat x)).map (T x))
      ((TauCeti.Probability.uniformMeasure 0 1).map (T x)) ≤
    InformationTheory.fDiv (fun t => f t - f 1) (graspCondLaw (η x) (ηHat x))
      (TauCeti.Probability.uniformMeasure 0 1) at hdpi
  rw [← hO, ← hC, h1.1, h2.1, ENNReal.ofReal_le_ofReal_iff h2.2] at hdpi; linarith

/-- **Theorem 1 (`thm: discretize-distance`)** for general score `T`. -/
theorem distFree_discrete_fDiv_le_expectedBernFDiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X)
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {K L : ℕ} (hK : 0 < K) (hL : 0 < L) {η ηHat : 𝒳 → ℝ} {T : 𝒳 → ℝ → ℝ}
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hHat0 : ∀ x, 0 < ηHat x)
    (hHat1 : ∀ x, ηHat x < 1) (hT : ∀ x, Measurable (T x))
    (hO : ∀ x, A.lawO x = (graspCondLaw (η x) (ηHat x)).map (T x))
    (hC : ∀ x, A.lawC x = (TauCeti.Probability.uniformMeasure 0 1).map (T x))
    (hint : Integrable (fun z : 𝒳 × ℝ => f (A.psi z.1 z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hint_fib : ∀ x, Integrable (fun t => f (A.fO x t / A.fC x t)) (A.lawC x))
    (hint_bern : Integrable (fun x => bernFDiv f (η x) (ηHat x)) P_X) :
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * distFreeBinProb A K L ℓ) ≤
      expectedBernFDiv f P_X η ηHat := by
  have hprop3 := distFree_discrete_fDiv_le_score_fDiv A hf_cvx hf_cont hK hL hint
  have hint_score : Integrable (fun x => fDivDensity f volume (A.fO x) (A.fC x)) P_X :=
    (by simpa only [intervalIntegral.integral_of_le zero_le_one] using hint.integral_prod_left :
      Integrable (fun x => ∫ u in (0 : ℝ)..1, f (A.psi x u)) P_X).congr (Filter.Eventually.of_forall
      fun x => have := A.isProb_lawC x; integral_f_psi_eq_fDivDensity hf_cont
        (A.lawC_eq_withDensity x) (A.fC_nonneg x) (A.measurable_fC x)
        (A.measurable_psi.comp (measurable_const.prodMk measurable_id)) (A.psi_comp_cdf_ae x))
  rw [expectedBernFDiv_def]; exact (hprop3.2 ▸ hprop3.1).trans (integral_mono hint_score hint_bern
    fun x => distFree_score_fDiv_le_bernFDiv A hf_cvx hf_cont x (hη0 x) (hη1 x) (hHat0 x)
      (hHat1 x) (hT x) (hO x) (hC x) (hint_fib x))

/-- Bin probabilities `p_ℓ` for Algorithm 2 (simple score `T(x, w) = w`). -/
noncomputable def simpleScoreBinProb {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    (η ηHat : 𝒳 → ℝ) (L : ℕ) (ℓ : Fin L) : ℝ :=
  ∫ x, (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
    graspCondDensity (η x) (ηHat x) u) ∂P_X

/-- Definitional expansion of `simpleScoreBinProb`. -/
theorem simpleScoreBinProb_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    (η ηHat : 𝒳 → ℝ) (L : ℕ) (ℓ : Fin L) :
    simpleScoreBinProb P_X η ηHat L ℓ = ∫ x, (∫ u in
      ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
        graspCondDensity (η x) (ηHat x) u) ∂P_X := by rfl

/-- Under `graspCondLaw η ηHat`, the probability of `simpleLabel hL w = ℓ` equals the bin
integral of `graspCondDensity η ηHat`. -/
theorem prob_simpleLabel_eq_integral {L : ℕ} (hL : 0 < L) (ℓ : Fin L) {η ηHat : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) :
    (graspCondLaw η ηHat).real {w : ℝ | simpleLabel hL w = ℓ} =
      ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
        graspCondDensity η ηHat u := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  set a := (ℓ.val : ℝ) / L; set b := ((ℓ.val : ℝ) + 1) / L
  have hsdiff : volume (symmDiff ({w | simpleLabel hL w = ℓ} ∩ Ioc 0 1) (Ioc a b)) = 0 :=
    measure_mono_null (fun w hw => by
      by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
      push Not at hnot; rcases hnot with ⟨hna, hnb, hn1⟩
      rcases hw with ⟨⟨hlbl, h0, h1⟩, hm⟩ | ⟨⟨hgt, hle⟩, hm⟩
      · have hltL : ⌊(L : ℝ) * w⌋₊ < L :=
          (Nat.floor_lt (mul_nonneg hLpos.le h0.le)).mpr (by nlinarith [lt_of_le_of_ne h1 hn1])
        have hval : ⌊(L : ℝ) * w⌋₊ = ℓ.val := by
          have h := congrArg Fin.val hlbl; rwa [simpleLabel_val, min_eq_left (by omega)] at h
        have := hval ▸ Nat.floor_le (by positivity : 0 ≤ (L : ℝ) * w)
        have := hval ▸ Nat.lt_floor_add_one ((L : ℝ) * w)
        exact hm ⟨lt_of_le_of_ne ((div_le_iff₀ hLpos).mpr (by linarith)) hna.symm,
          (le_div_iff₀ hLpos).mpr (by linarith)⟩
      · have hfl : ⌊(L : ℝ) * w⌋₊ = ℓ.val := (Nat.floor_eq_iff (mul_nonneg hLpos.le
          ((by positivity : 0 ≤ a).trans hgt.le))).mpr ⟨by
            have := (div_le_iff₀ hLpos).mp hgt.le; linarith,
          by have := (lt_div_iff₀ hLpos).mp (lt_of_le_of_ne hle hnb); linarith⟩
        exact hm ⟨by ext; rw [simpleLabel_val, hfl, min_eq_left (by omega)],
          bin_Ioc_subset hL ℓ ⟨hgt, hle⟩⟩ :
      symmDiff ({w | simpleLabel hL w = ℓ} ∩ Ioc 0 1) (Ioc a b) ⊆ {a, b, 1})
      ((Set.toFinite _).measure_zero volume)
  have hmeas_lbl : MeasurableSet {w : ℝ | simpleLabel hL w = ℓ} :=
    (show {w | simpleLabel hL w = ℓ} = (fun w : ℝ => min ⌊(L : ℝ) * w⌋₊ (L - 1)) ⁻¹' {ℓ.val} by
      ext w; simp [Fin.ext_iff, simpleLabel_val]) ▸ (Monotone.measurable fun _ _ h =>
        min_le_min_right (L - 1) (Nat.floor_mono (mul_le_mul_of_nonneg_left h hLpos.le)))
      (measurableSet_singleton ℓ.val)
  rw [Measure.real, graspCondLaw_eq_withDensity_uniform η hHat0 hHat1,
    withDensity_apply _ hmeas_lbl, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul, Measure.restrict_restrict hmeas_lbl,
    Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null
      Set.subset_union_left hsdiff, measure_mono_null Set.subset_union_right hsdiff⟩),
    intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hLpos.le),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      (graspCondDensity_nonneg hη0 hη1 hHat0 hHat1))
      (measurable_graspCondDensity η ηHat).aestronglyMeasurable]

/-- **Theorem 1 (`thm: discretize-distance`)** for Algorithm 2 (simple score `T(x, w) = w`). -/
theorem simpleScore_discrete_fDiv_le_expectedBernFDiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {L : ℕ} (hL : 0 < L)
    {η ηHat : 𝒳 → ℝ} (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    (hint_g : Integrable (fun z : 𝒳 × ℝ => graspCondDensity (η z.1) (ηHat z.1) z.2)
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hint_fg : Integrable (fun z : 𝒳 × ℝ => f (graspCondDensity (η z.1) (ηHat z.1) z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * simpleScoreBinProb P_X η ηHat L ℓ) ≤
      expectedBernFDiv f P_X η ηHat := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hba (ℓ : Fin L) : ((ℓ.val : ℝ) + 1) / (L : ℝ) - (ℓ.val : ℝ) / (L : ℝ) = (L : ℝ)⁻¹ := by
    field_simp [hLpos.ne']; ring
  have hlt (ℓ : Fin L) : (ℓ.val : ℝ) / (L : ℝ) < ((ℓ.val : ℝ) + 1) / (L : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hLpos
  let μ_ℓ : Fin L → Measure ℝ := fun ℓ =>
    TauCeti.Probability.uniformMeasure ((ℓ.val : ℝ) / (L : ℝ)) (((ℓ.val : ℝ) + 1) / (L : ℝ))
  have hμ_le (ℓ : Fin L) : P_X.prod (μ_ℓ ℓ) ≤
      ENNReal.ofReal (L : ℝ) • P_X.prod (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← Measure.prod_smul_right]; refine Measure.prod_mono le_rfl fun s => ?_
    dsimp only [μ_ℓ]; rw [TauCeti.Probability.uniformMeasure_eq_smul, hba ℓ,
      ENNReal.ofReal_inv_of_pos hLpos, inv_inv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_mono (bin_Ioc_subset hL ℓ) le_rfl s) bot_le
  have hμ_eq (ℓ : Fin L) {h : 𝒳 × ℝ → ℝ}
      (hh : Integrable h (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1)))) :
      ∫ z, h z ∂(P_X.prod (μ_ℓ ℓ)) = (L : ℝ) * ∫ x,
        (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), h (x, u)) ∂P_X := by
    have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hlt ℓ)
    rw [MeasureTheory.integral_prod _
      ((hh.smul_measure ENNReal.ofReal_ne_top).mono_measure (hμ_le ℓ))]
    simp_rw [show ∀ x, ∫ u, h (x, u) ∂(μ_ℓ ℓ) = (L : ℝ) *
        ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), h (x, u) from fun x => by
      dsimp only [μ_ℓ]
      rw [TauCeti.Probability.integral_uniformMeasure (hlt ℓ).le, hba ℓ, inv_inv, smul_eq_mul]]
    exact integral_const_mul _ _
  have hbin_int (ℓ : Fin L) : Integrable (fun x =>
      ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
        f (graspCondDensity (η x) (ηHat x) u)) P_X := by
    have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hlt ℓ)
    refine (((((hint_fg.smul_measure ENNReal.ofReal_ne_top).mono_measure
      (hμ_le ℓ)).integral_prod_left).const_mul (L : ℝ)⁻¹).congr (Filter.Eventually.of_forall
      fun x => by dsimp only [μ_ℓ]; rw [TauCeti.Probability.integral_uniformMeasure (hlt ℓ).le,
        hba ℓ, inv_inv, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]))
  have hℓ_le (ℓ : Fin L) : f ((L : ℝ) * simpleScoreBinProb P_X η ηHat L ℓ) ≤
      (L : ℝ) * ∫ x, (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)),
        f (graspCondDensity (η x) (ηHat x) u)) ∂P_X := by
    have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (hlt ℓ)
    have hjen := hf_cvx.map_integral_le hf_cont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      ((hint_g.smul_measure ENNReal.ofReal_ne_top).mono_measure (hμ_le ℓ))
      ((hint_fg.smul_measure ENNReal.ofReal_ne_top).mono_measure (hμ_le ℓ))
    rwa [hμ_eq ℓ hint_g, ← simpleScoreBinProb_def, hμ_eq ℓ hint_fg] at hjen
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hℓ_le ℓ)
    (inv_nonneg.mpr hLpos.le)).trans_eq ?_
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul,
    ← integral_finset_sum_real Finset.univ fun ℓ _ => hbin_int ℓ, expectedBernFDiv_def]
  refine integral_congr_ae ((((MeasureTheory.integrable_prod_iff
    hint_fg.aestronglyMeasurable).mp hint_fg).1).mono fun x hx => ?_)
  dsimp only at hx ⊢; rw [← intervalIntegral_bin_partition
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx) hL,
    intervalIntegral_f_graspCondDensity f (η x) ⟨hHat0 x, hHat1 x⟩]

private lemma distFree_sigmaExt_exists {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {C B : ℝ} (hB : 0 < B)
    (hpsi_bdd : ∀ᵐ x ∂P_X, ∀ u ∈ Icc (0 : ℝ) 1, A.psi x u ≤ C)
    (hpsi_diff : ∀ᵐ x ∂P_X, DifferentiableOn ℝ (A.psi x) (Ioo (0 : ℝ) 1))
    (hpsi_deriv : ∀ᵐ x ∂P_X, ∀ u ∈ Ioo (0 : ℝ) 1, |deriv (A.psi x) u| ≤ B) :
    ∃ σExt : ℝ → ℝ, ContinuousOn σExt (Icc (0 : ℝ) 1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, σExt u = ∫ x, A.psi x u ∂P_X := by
  have hord (u : ℝ) (hu : u ∈ Ioo 0 1) (v : ℝ) (hv : v ∈ Ioo 0 1) (huv : u ≤ v) :
      |(∫ x, A.psi x u ∂P_X) - (∫ x, A.psi x v ∂P_X)| ≤ B * |u - v| := by
    have hint_w (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : Integrable (fun x => A.psi x w) P_X :=
      Integrable.of_bound
        (A.measurable_psi.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
        (hpsi_bdd.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (A.psi_nonneg x w)]; exact hx w hw)
    rw [← integral_sub (hint_w u ⟨hu.1.le, hu.2.le⟩) (hint_w v ⟨hv.1.le, hv.2.le⟩)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae ((hint_w u ⟨hu.1.le, hu.2.le⟩).sub
      (hint_w v ⟨hv.1.le, hv.2.le⟩)).abs (integrable_const (B * |u - v|)) ?_).trans (by simp))
    filter_upwards [hpsi_diff, hpsi_deriv] with x hdx hbx
    rcases eq_or_lt_of_le huv with rfl | hlt; · simp
    have hsub : Icc u v ⊆ Ioo 0 1 := fun _ hs => ⟨hu.1.trans_le hs.1, hs.2.trans_lt hv.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (A.psi x) (deriv (A.psi x)) hlt
      (hdx.continuousOn.mono hsub) (fun s hs => (hdx.differentiableAt (Ioo_mem_nhds
        (hsub ⟨hs.1.le, hs.2.le⟩).1 (hsub ⟨hs.1.le, hs.2.le⟩).2)).hasDerivAt)
    change |A.psi x u - A.psi x v| ≤ B * |u - v|
    rw [abs_sub_comm, show A.psi x v - A.psi x u = deriv (A.psi x) c * (v - u) by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')], abs_mul, abs_sub_comm v u]
    exact mul_le_mul_of_nonneg_right (hbx c (hsub ⟨hc.1.le, hc.2.le⟩)) (abs_nonneg _)
  exact exists_continuousOn_ext_of_lipschitz_Ioo hB.le fun u hu v hv => (le_total u v).elim
    (hord u hu v hv) fun h => by rw [abs_sub_comm, abs_sub_comm u v]; exact hord v hv u hu h

private lemma integrable_comp_psi_prod {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {g : ℝ → ℝ}
    (hg_meas : Measurable g) {C M : ℝ}
    (hpsi_bdd : ∀ᵐ x ∂P_X, ∀ u ∈ Icc (0 : ℝ) 1, A.psi x u ≤ C)
    (hg_bdd : ∀ y ∈ Icc (0 : ℝ) C, ‖g y‖ ≤ M) :
    Integrable (fun z : 𝒳 × ℝ => g (A.psi z.1 z.2))
      (P_X.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  refine Integrable.of_bound (hg_meas.comp A.measurable_psi).aestronglyMeasurable M ?_
  have hae : ∀ᵐ z ∂(P_X.prod (volume.restrict (Ioc 0 1))), Function.uncurry A.psi z ∈ Iic C := by
    rw [Measure.ae_prod_iff_ae_ae (A.measurable_psi (measurableSet_Iic (a := C)))]
    exact hpsi_bdd.mono fun x hx =>
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hx u ⟨hu.1.le, hu.2⟩
  exact hae.mono fun z hz => hg_bdd _ ⟨A.psi_nonneg z.1 z.2, hz⟩

private lemma distFree_swap_bin {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {C : ℝ} {σExt : ℝ → ℝ}
    (hpsi_bdd : ∀ᵐ x ∂P_X, ∀ u ∈ Icc (0 : ℝ) 1, A.psi x u ≤ C)
    (hσExt_eq : ∀ u ∈ Ioo (0 : ℝ) 1, σExt u = ∫ x, A.psi x u ∂P_X) {L : ℕ} (hL : 0 < L)
    (ℓ : Fin L) :
    ∫ x, (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), A.psi x u) ∂P_X =
      ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), σExt u := by
  simp_rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
    (by linarith : (ℓ.val : ℝ) ≤ (ℓ.val : ℝ) + 1) (Nat.cast_pos.mpr hL).le)]
  rw [MeasureTheory.integral_integral_swap ((integrable_comp_psi_prod A measurable_id hpsi_bdd
    fun y hy => by change ‖y‖ ≤ C; rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)
    |>.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (bin_Ioc_subset hL ℓ) le_rfl)))]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [show ∀ᵐ u ∂volume, u ≠ (1 : ℝ) by rw [ae_iff]; simp] with u hu hm
  have hmem01 := bin_Ioc_subset hL ℓ hm
  exact (hσExt_eq u ⟨hmem01.1, lt_of_le_of_ne hmem01.2 hu⟩).symm

/-- **Proposition 4 (`propo: K_L grows-df`), Part 1** (`K → ∞` limit for fixed `L ≥ 1`). -/
theorem distFree_discrete_fDiv_tendsto_K {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {C B : ℝ} (hB : 0 < B)
    (hpsi_bdd : ∀ᵐ x ∂P_X, ∀ u ∈ Icc (0 : ℝ) 1, A.psi x u ≤ C)
    (hpsi_diff : ∀ᵐ x ∂P_X, DifferentiableOn ℝ (A.psi x) (Ioo (0 : ℝ) 1))
    (hpsi_deriv : ∀ᵐ x ∂P_X, ∀ u ∈ Ioo (0 : ℝ) 1, |deriv (A.psi x) u| ≤ B)
    {L : ℕ} (hL : 0 < L) :
    Tendsto (fun K : ℕ => (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * distFreeBinProb A K L ℓ))
      atTop (𝓝 ((L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * ∫ x,
        (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), A.psi x u) ∂P_X))) := by
  obtain ⟨σExt, hσExt_cont, hσExt_eq⟩ := distFree_sigmaExt_exists A hB hpsi_bdd hpsi_diff hpsi_deriv
  have hswap (K : ℕ) (ℓ : Fin L) : distFreeBinProb A (K + 1) L ℓ =
      ∫ u in (0 : ℝ)..1, bernsteinBlock (K + 1) L ℓ u * σExt u := by
    rw [distFreeBinProb_def]; simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hprod_int : Integrable (fun z : 𝒳 × ℝ => bernsteinBlock (K + 1) L ℓ z.2 * A.psi z.1 z.2)
        (P_X.prod (volume.restrict (Ioc 0 1))) := by
      refine (integrable_comp_psi_prod A measurable_id hpsi_bdd fun y hy => by
        change ‖y‖ ≤ C; rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2).norm.mono'
        (((continuous_bernsteinBlock (K + 1) L ℓ).measurable.comp measurable_snd).mul
          A.measurable_psi).aestronglyMeasurable ?_
      filter_upwards [(Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
        (Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bernsteinBlock_nonneg (K + 1) L ℓ
        ⟨hz.1.le, hz.2⟩)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (bernsteinBlock_le_one (Nat.succ_pos K) hL ℓ ⟨hz.1.le, hz.2⟩)
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [show ∀ᵐ u ∂volume, u ≠ (1 : ℝ) by rw [ae_iff]; simp] with u hu hm
    rw [integral_const_mul, hσExt_eq u ⟨hm.1, lt_of_le_of_ne hm.2 hu⟩]
  rw [← tendsto_add_atTop_iff_nat 1]; simp_rw [hswap, distFree_swap_bin A hpsi_bdd hσExt_eq hL]
  exact (tendsto_bernsteinBlock_fDiv_K hf_cont hσExt_cont hL).comp (tendsto_add_atTop_nat 1)

/-- **Proposition 4 (`propo: K_L grows-df`), Part 2** (`L → ∞` iterated limit). -/
theorem distFree_discrete_fDiv_tendsto_L {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {C B : ℝ} (hB : 0 < B)
    (hpsi_bdd : ∀ᵐ x ∂P_X, ∀ u ∈ Icc (0 : ℝ) 1, A.psi x u ≤ C)
    (hpsi_diff : ∀ᵐ x ∂P_X, DifferentiableOn ℝ (A.psi x) (Ioo (0 : ℝ) 1))
    (hpsi_deriv : ∀ᵐ x ∂P_X, ∀ u ∈ Ioo (0 : ℝ) 1, |deriv (A.psi x) u| ≤ B) :
    Tendsto (fun L : ℕ => (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) *
      ∫ x, (∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), A.psi x u) ∂P_X))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, f (∫ x, A.psi x u ∂P_X))) := by
  obtain ⟨σExt, hσExt_cont, hσExt_eq⟩ := distFree_sigmaExt_exists A hB hpsi_bdd hpsi_diff hpsi_deriv
  rw [show ∫ u in (0 : ℝ)..1, f (∫ x, A.psi x u ∂P_X) = ∫ u in (0 : ℝ)..1, f (σExt u) from
    (intervalIntegral.integral_congr_ae (by
      filter_upwards [show ∀ᵐ u ∂volume, u ≠ (1 : ℝ) by rw [ae_iff]; simp] with u hu hm
      rw [Set.uIoc_of_le zero_le_one] at hm
      exact congrArg f (hσExt_eq u ⟨hm.1, lt_of_le_of_ne hm.2 hu⟩))).symm]
  refine (tendsto_riemannAvg_f_comp hf_cont hσExt_cont).congr' (Filter.eventually_atTop.mpr
    ⟨1, fun L hL => by simp_rw [distFree_swap_bin A hpsi_bdd hσExt_eq hL]⟩)

/-- **Proposition 4 (`propo: K_L grows-df`), Part 3** (Jensen gap inequality). -/
theorem distFree_limit_le_score_fDiv {𝒳 : Type*} [MeasurableSpace 𝒳] {P_X : Measure 𝒳}
    [IsProbabilityMeasure P_X] (A : DistFreeCdfAssumption 𝒳 P_X) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {C : ℝ}
    (hpsi_bdd : ∀ᵐ x ∂P_X, ∀ u ∈ Icc (0 : ℝ) 1, A.psi x u ≤ C) :
    ∫ u in (0 : ℝ)..1, f (∫ x, A.psi x u ∂P_X) ≤
        ∫ x, (∫ u in (0 : ℝ)..1, f (A.psi x u)) ∂P_X ∧
      ∫ x, (∫ u in (0 : ℝ)..1, f (A.psi x u)) ∂P_X =
        ∫ x, fDivDensity f volume (A.fO x) (A.fC x) ∂P_X := by
  refine ⟨?_, integral_congr_ae (Filter.Eventually.of_forall fun x => have := A.isProb_lawC x;
    integral_f_psi_eq_fDivDensity hf_cont (A.lawC_eq_withDensity x) (A.fC_nonneg x)
      (A.measurable_fC x) (A.measurable_psi.comp (measurable_const.prodMk measurable_id))
      (A.psi_comp_cdf_ae x))⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) C) hf_cont.continuousOn
  have hf_prod_int := integrable_comp_psi_prod A hf_cont.measurable hpsi_bdd hM
  have hint_u (u : ℝ) (hu : u ∈ Ioc 0 1) : Integrable (fun x => A.psi x u) P_X :=
    Integrable.of_bound
      (A.measurable_psi.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (hpsi_bdd.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (A.psi_nonneg x u)]; exact hx u ⟨hu.1.le, hu.2⟩)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]; rw [integral_integral_swap hf_prod_int]
  refine setIntegral_mono_on (Integrable.of_bound (hf_cont.comp_stronglyMeasurable
    A.measurable_psi.stronglyMeasurable.integral_prod_left).aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hM _ ⟨integral_nonneg fun x =>
      A.psi_nonneg x u, (integral_mono_ae (hint_u u hu) (integrable_const C) (hpsi_bdd.mono
        fun x hx => hx u ⟨hu.1.le, hu.2⟩)).trans (by simp)⟩))
    hf_prod_int.integral_prod_right measurableSet_Ioc fun u hu => hf_cvx.map_integral_le
      hf_cont.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hint_u u hu) (Integrable.of_bound (hf_cont.measurable.comp (A.measurable_psi.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable M
        (hpsi_bdd.mono fun x hx => hM _ ⟨A.psi_nonneg x u, hx u ⟨hu.1.le, hu.2⟩⟩))

/-! ### Part 3: Model-X Discretization (Proposition 7, Theorem 3) -/

/-- **Proposition 7 (`propo: model-x`), Part 1**: discrete $f$-divergence of Model-X bin
probabilities is bounded above by `fDivDensity f volume A.fO A.fC`. -/
theorem modelX_discrete_fDiv_le (A : ModelXCdfAssumption) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f) {K L : ℕ}
    (hK : 0 < K) (hL : 0 < L)
    (hint : IntegrableOn (fun u => f (A.psi u)) (Ioc (0 : ℝ) 1) volume) :
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * modelXBinProb A K L ℓ) ≤
        ∫ u in (0 : ℝ)..1, f (A.psi u) ∧
      ∫ u in (0 : ℝ)..1, f (A.psi u) = fDivDensity f volume A.fO A.fC := by
  have := A.isProb_lawO; have := A.isProb_lawC
  refine ⟨?_, integral_f_psi_eq_fDivDensity hf_cont A.lawC_eq_withDensity A.fC_nonneg
    A.measurable_fC A.measurable_psi A.psi_comp_cdf_ae⟩
  let A' : DistFreeCdfAssumption Unit (Measure.dirac ()) :=
    { lawO := fun _ => A.lawO, lawC := fun _ => A.lawC, fO := fun _ => A.fO,
      fC := fun _ => A.fC, psi := fun _ => A.psi, isProb_lawO := fun _ => A.isProb_lawO,
      isProb_lawC := fun _ => A.isProb_lawC,
      lawO_eq_withDensity := fun _ => A.lawO_eq_withDensity,
      lawC_eq_withDensity := fun _ => A.lawC_eq_withDensity, fO_nonneg := fun _ => A.fO_nonneg,
      fC_nonneg := fun _ => A.fC_nonneg, measurable_fO := fun _ => A.measurable_fO,
      measurable_fC := fun _ => A.measurable_fC, psi_nonneg := fun _ => A.psi_nonneg,
      measurable_psi := A.measurable_psi.comp measurable_snd,
      map_cdf_lawO := fun _ => A.map_cdf_lawO, ac_lawO_lawC := fun _ => A.ac_lawO_lawC,
      psi_comp_cdf_ae := fun _ => A.psi_comp_cdf_ae }
  have hint_prod : Integrable (fun z : Unit × ℝ => f (A'.psi z.1 z.2))
      ((Measure.dirac ()).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    ⟨(hf_cont.measurable.comp A'.measurable_psi).aestronglyMeasurable, by
      change HasFiniteIntegral (fun z : Unit × ℝ => f (A.psi z.2)) _
      have hm : Measurable (fun z : Unit × ℝ => ENNReal.ofReal ‖f (A.psi z.2)‖) :=
        ENNReal.measurable_ofReal.comp
          ((hf_cont.measurable.comp (A.measurable_psi.comp measurable_snd)).norm)
      rw [hasFiniteIntegral_iff_norm, MeasureTheory.lintegral_prod _ hm.aemeasurable]
      simpa [hasFiniteIntegral_iff_norm] using hint.hasFiniteIntegral⟩
  simpa [distFreeBinProb_def, modelXBinProb_def, A'] using
    (distFree_discrete_fDiv_le_score_fDiv A' hf_cvx hf_cont hK hL hint_prod).1

/-- **Proposition 7 (`propo: model-x`), Part 2** (`K → ∞` limit). -/
theorem modelX_discrete_fDiv_tendsto_K (A : ModelXCdfAssumption) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hpsi_cont : ContinuousOn A.psi (Icc (0 : ℝ) 1))
    {L : ℕ} (hL : 0 < L) :
    Tendsto (fun K : ℕ => (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * modelXBinProb A K L ℓ))
      atTop (𝓝 ((L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), A.psi u))) := by
  simp_rw [modelXBinProb_def]; exact tendsto_bernsteinBlock_fDiv_K hf_cont hpsi_cont hL

/-- **Proposition 7 (`propo: model-x`), Part 2** (`L → ∞` limit). -/
theorem modelX_discrete_fDiv_tendsto_L (A : ModelXCdfAssumption) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hpsi_cont : ContinuousOn A.psi (Icc (0 : ℝ) 1)) :
    Tendsto (fun L : ℕ => (L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), A.psi u))
      atTop (𝓝 (fDivDensity f volume A.fO A.fC)) := by
  have := A.isProb_lawC; rw [← integral_f_psi_eq_fDivDensity hf_cont A.lawC_eq_withDensity
    A.fC_nonneg A.measurable_fC A.measurable_psi A.psi_comp_cdf_ae]
  exact tendsto_riemannAvg_f_comp hf_cont hpsi_cont

/-- **Theorem 3 (`thm: discretize-distance:model-x`)**:
Model-X discrete $f$-divergence is bounded above by `expectedBernFDiv f P_X η ηHat`. -/
theorem modelX_discrete_fDiv_le_expectedBernFDiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P_X : Measure 𝒳} [IsProbabilityMeasure P_X] (A : ModelXCdfAssumption)
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    {η ηHat : 𝒳 → ℝ} (hη_meas : Measurable η) (hHat_meas : Measurable ηHat)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hHat0 : ∀ x, 0 < ηHat x) (hHat1 : ∀ x, ηHat x < 1)
    {T : 𝒳 × ℝ → ℝ} (hT : Measurable T)
    (hO : A.lawO = (P_X ⊗ₘ graspKernel η ηHat hη_meas hHat_meas).map T)
    (hC : A.lawC = (P_X.prod (TauCeti.Probability.uniformMeasure 0 1)).map T)
    (hint_psi : IntegrableOn (fun u => f (A.psi u)) (Ioc (0 : ℝ) 1) volume)
    (hint_f : Integrable (fun t => f (A.fO t / A.fC t)) A.lawC)
    (hint_bern : Integrable (fun x => bernFDiv f (η x) (ηHat x)) P_X) :
    (L : ℝ)⁻¹ * ∑ ℓ : Fin L, f ((L : ℝ) * modelXBinProb A K L ℓ) ≤
      expectedBernFDiv f P_X η ηHat := by
  have := A.isProb_lawO; have := A.isProb_lawC
  set κ := graspKernel η ηHat hη_meas hHat_meas
  have : IsMarkovKernel κ := isMarkovKernel_graspKernel η ηHat hη_meas hHat_meas
    (fun x => ⟨hη0 x, hη1 x⟩) (fun x => ⟨hHat0 x, hHat1 x⟩)
  have : IsProbabilityMeasure (P_X ⊗ₘ κ) := ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) (fun t => f t - f 1) :=
    (hf_cvx.sub (concaveOn_const (f 1) convex_univ)).subset (Set.subset_univ _) (convex_Ioi 0)
  have hdpi := InformationTheory.fDiv_map_le hg_cvx (sub_self (f 1))
    (P_X ⊗ₘ κ) (P_X.prod (TauCeti.Probability.uniformMeasure 0 1)) hT
  rw [← hO, ← hC,
    InformationTheory.fDiv_compProd_prod hg_cvx P_X κ (TauCeti.Probability.uniformMeasure 0 1)]
    at hdpi
  have h1 := fDiv_shift_eq_ofReal_fDivDensity hf_cvx hf_cont A.lawO_eq_withDensity
    A.lawC_eq_withDensity A.fO_nonneg A.fC_nonneg A.measurable_fO A.measurable_fC
    A.ac_lawO_lawC hint_f
  have h2 (x : 𝒳) := fDiv_shift_graspCondLaw_uniformMeasure hf_cvx hf_cont
    (hη0 x) (hη1 x) (hHat0 x) (hHat1 x)
  have hsub_eq : ∫ x, (bernFDiv f (η x) (ηHat x) - f 1) ∂P_X =
      expectedBernFDiv f P_X η ηHat - f 1 := by
    rw [integral_sub hint_bern (integrable_const (f 1)), integral_const, smul_eq_mul,
      expectedBernFDiv_def]; simp
  have hpt (x : 𝒳) : InformationTheory.fDiv (fun t => f t - f 1) (κ x)
      (TauCeti.Probability.uniformMeasure 0 1) =
      ENNReal.ofReal (bernFDiv f (η x) (ηHat x) - f 1) := by
    dsimp only [κ]
    rw [graspKernel_apply]
    exact (h2 x).1
  have hint_sub : Integrable (fun x => bernFDiv f (η x) (ηHat x) - f 1) P_X :=
    hint_bern.sub (integrable_const (f 1))
  rw [h1.1, lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hint_sub
    (Filter.Eventually.of_forall fun x => (h2 x).2), hsub_eq, ENNReal.ofReal_le_ofReal_iff
    (by rw [← hsub_eq]; exact integral_nonneg fun x => (h2 x).2)] at hdpi
  have hm := modelX_discrete_fDiv_le A hf_cvx hf_cont hK hL hint_psi; linarith [hm.1, hm.2]

end

end Papers.arxiv_2209_02064
