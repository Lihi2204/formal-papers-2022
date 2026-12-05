module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v1),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10946.ChannelModel
public import Mathlib.Probability.CDF

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Cooperative HARQ-IR CDF Reformulations and Rate Continuity

Establishes level-set nullity, cumulative distribution function (CDF) and shifted-SNR product
threshold reformulations, continuity with respect to the transmission rate `R`, and high-rate
limits for conditional and total cooperative HARQ-IR outage probabilities (`arXiv:2209.10946v1`).

## Main declarations

* `Papers.«arxiv-2209.10946».measure_shiftedSNRProd_eq_zero`,
  `Papers.«arxiv-2209.10946».continuous_cdf_shiftedSNRProd`,
  `Papers.«arxiv-2209.10946».continuous_cdf_coopShiftedSNRProd`: continuity of shifted-SNR product
  CDFs.
* `Papers.«arxiv-2209.10946».condOutageProb_eq_coopShiftedSNRProd_lt`,
  `Papers.«arxiv-2209.10946».condOutageProb_eq_cdf_coopShiftedSNRProd`,
  `Papers.«arxiv-2209.10946».broadcastProb_eq_sub`,
  `Papers.«arxiv-2209.10946».broadcastProb_eq_last`: product-threshold and difference-of-CDF
  identities.
* `Papers.«arxiv-2209.10946».condOutageProb_continuous`,
  `Papers.«arxiv-2209.10946».outageProb_continuous`,
  `Papers.«arxiv-2209.10946».tendsto_outageProb_atTop`: rate continuity and asymptotic outage.

## Source correspondence

* `TVT_round2.tex` (`arXiv:2209.10946v1`):
  - Section III (`\label{sec_out}`), `\label{eqn_out_def_re}`–`\label{eqn:out_rel_def_1}`:
    `condOutageProb_eq_lt`, `condOutageProb_eq_coopShiftedSNRProd_lt`,
    `condOutageProb_eq_cdf_coopShiftedSNRProd`, `condOutageProb_self_eq_shiftedSNRProd_lt`,
    `broadcastProb_eq_sub`, `broadcastProb_eq_last`, `condOutageProb_continuous`,
    `outageProb_continuous`.

## Formalization notes

* In Section III (`\label{eqn:out_rel_def_1}`, line 234 of `TVT_round2.tex`, `arXiv:2209.10946v1`),
  expressing $\Pr(BC = r)$ via $Y_0^R \triangleq 0$ requires $\mathcal{R} > 0$ (`hR : 0 < R` in
  `broadcastProb_eq_sub` and `broadcastProb_eq_last`) so that $\Pr(0 < 2^{\mathcal{R}}) = 1$
  matches $\Pr(0 < \mathcal{R})$.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators Topology

private def finFilterLt (M K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K
private def finFilterIco (M r K : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun l : Fin M ↦ r ≤ (l : ℕ) ∧ (l : ℕ) < K

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by simpa using Finset.prod_le_prod₀ (s := s) (fun _ _ ↦ zero_le_one) hf
private lemma prod_le_prod_of_subset_real {ι : Type*} {s₁ s₂ : Finset ι}
    (hsub : s₁ ⊆ s₂) {f : ι → ℝ} (hf : ∀ i ∈ s₂, 1 ≤ f i) :
    ∏ i ∈ s₁, f i ≤ ∏ i ∈ s₂, f i :=
  Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun i hi ↦ zero_le_one.trans (hf i (hsub hi)))
    fun i hi _ ↦ hf i hi
private lemma measure_union_eq_left_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : Set α) {B : Set α} (hB : μ B = 0) : μ (A ∪ B) = μ A :=
  le_antisymm ((measure_union_le A B).trans_eq (by rw [hB, add_zero]))
    (measure_mono Set.subset_union_left)
private lemma relayMutualInfo_eq_logb_shiftedSNRProd {M : ℕ} (r : ℕ) {γ : Fin M → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) : relayMutualInfo r γ = Real.logb 2 (shiftedSNRProd r γ) := by
  rw [relayMutualInfo_def, shiftedSNRProd_def]; simp only [Real.logb, ← Finset.sum_div]
  rw [Real.log_prod fun l _ ↦ by linarith [hγ l]]
private lemma coopShiftedSNRProd_pos {M : ℕ} (K r : ℕ) {γ₁ γ₂ : Fin M → ℝ}
    (h₁ : ∀ l, 0 < γ₁ l) (h₂ : ∀ l, 0 < γ₂ l) : 0 < coopShiftedSNRProd K r γ₁ γ₂ :=
  mul_pos (Finset.prod_pos fun l _ ↦ by linarith [h₁ l])
    (Finset.prod_pos fun l _ ↦ by linarith [h₂ l])
private lemma accMutualInfo_eq_logb_coopShiftedSNRProd {M : ℕ} (K r : ℕ) {γ_SD γ_RD : Fin M → ℝ}
    (hSD : ∀ l, 0 ≤ γ_SD l) (hRD : ∀ l, 0 ≤ γ_RD l) :
    accMutualInfo K r γ_SD γ_RD = Real.logb 2 (coopShiftedSNRProd K r γ_SD γ_RD) := by
  rw [accMutualInfo_def, coopShiftedSNRProd_def, Real.logb_mul
    (Finset.prod_pos fun l _ ↦ by linarith [hSD l]).ne'
    (Finset.prod_pos fun l _ ↦ by linarith [hRD l]).ne']
  congr 1 <;> simp only [Real.logb, ← Finset.sum_div] <;>
    [rw [Real.log_prod fun l _ ↦ by linarith [hSD l]];
     rw [Real.log_prod fun l _ ↦ by linarith [hRD l]]]
private lemma ae_pos_prod_bealieuGamma {M : ℕ} (m : ℝ) (Ω₁ lam₁ Ω₂ lam₂ : Fin M → ℝ) :
    ∀ᵐ p ∂((bealieuGammaMeasure m Ω₁ lam₁).prod (bealieuGammaMeasure m Ω₂ lam₂)),
      (∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l) := by
  rw [ae_iff]; refine measure_mono_null (t := ({γ | ¬ ∀ l, 0 < γ l} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {γ | ¬ ∀ l, 0 < γ l})) (fun p hp ↦ (not_and_or.mp hp).imp (⟨·, trivial⟩)
        (⟨trivial, ·⟩)) (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₁ lam₁), zero_mul]
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₂ lam₂), mul_zero]
/-- Every level set `{γ | shiftedSNRProd r γ = y}` has `bealieuGammaMeasure` zero (`1 ≤ r ≤ M`). -/
theorem measure_shiftedSNRProd_eq_zero {M : ℕ} (m : ℝ) (Ω lam : Fin M → ℝ)
    {r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (y : ℝ) :
    bealieuGammaMeasure m Ω lam {γ | shiftedSNRProd r γ = y} = 0 := by
  refine measure_mono_null (t := {γ | (∀ l, 0 < γ l) ∧ shiftedSNRProd r γ = y} ∪
      {γ | ¬ ∀ l, 0 < γ l}) (fun γ hγ ↦ if hp : ∀ l, 0 < γ l then Or.inl ⟨hp, hγ⟩ else Or.inr hp)
    (measure_union_null ?_ (ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω lam)))
  rw [bealieuGammaMeasure_eq_withDensity m Ω lam]; refine withDensity_absolutelyContinuous _ _ ?_
  let i₀ : Fin M := ⟨0, by omega⟩
  let rest : ({i : Fin M // i ≠ i₀} → ℝ) → ℝ := fun w ↦
    ∏ j ∈ Finset.univ.filter (fun j : {i : Fin M // i ≠ i₀} ↦ (j.1 : ℕ) < r), (1 + w j)
  let T : Set (ℝ × ({i : Fin M // i ≠ i₀} → ℝ)) := {q | q.1 = y / rest q.2 - 1}
  have hT : MeasurableSet T := measurableSet_eq_fun measurable_fst ((measurable_const.div
    ((Finset.measurable_prod _ fun j _ ↦ measurable_const.add (measurable_pi_apply j)).comp
      measurable_snd)).sub measurable_const)
  refine measure_mono_null (t := Equiv.piSplitAt i₀ (fun _ : Fin M ↦ ℝ) ⁻¹' T) (fun γ ⟨hp, hy⟩ ↦ ?_)
    (by rw [MeasureTheory.volume_pi, (TauCeti.measurePreserving_piSplitAt (fun _ : Fin M ↦
          (volume : Measure ℝ)) i₀).measure_preimage hT.nullMeasurableSet,
        ← Measure.measurePreserving_swap.measure_preimage hT.nullMeasurableSet,
        Measure.prod_apply (hT.preimage measurable_swap)]
        exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left
          (hT.preimage measurable_swap))).mpr (.of_forall fun w ↦ by
            dsimp only; rw [show (Prod.mk w ⁻¹' (Prod.swap ⁻¹' T)) = {y / rest w - 1} by
              ext x; simp [T], measure_singleton]; rfl))
  have hsplit : shiftedSNRProd r γ = (1 + γ i₀) * rest (fun j ↦ γ j.1) := by
    rw [shiftedSNRProd_def, ← Finset.mul_prod_erase _ _ (a := i₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i₀]⟩)]; congr 1
    exact (Finset.prod_bij (fun (j : {i : Fin M // i ≠ i₀}) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2⟩⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun l hl ↦ let ⟨hne, hlf⟩ := Finset.mem_erase.mp hl; ⟨⟨l, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hlf).2⟩, rfl⟩)
      fun _ _ ↦ rfl).symm
  change γ i₀ = y / rest (fun j ↦ γ j.1) - 1
  rw [← hy, hsplit, mul_div_cancel_right₀ _
    (Finset.prod_pos fun j _ ↦ by linarith [hp j.1]).ne']; ring
/-- Every level set `{γ | relayShiftedSNRProd r γ = y}` has `bealieuGammaMeasure` zero. -/
theorem measure_relayShiftedSNRProd_eq_zero {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ)
    {r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (y : ℝ) :
    bealieuGammaMeasure m Ω_SR lam_SR {γ | relayShiftedSNRProd r γ = y} = 0 := by
  rw [show {γ : Fin M → ℝ | relayShiftedSNRProd r γ = y} = {γ | shiftedSNRProd r γ = y} by
    ext γ; simp [relayShiftedSNRProd_of_pos (by omega : 0 < r)]]
  exact measure_shiftedSNRProd_eq_zero m Ω_SR lam_SR hr hrM y
/-- Every level set `{p | coopShiftedSNRProd K r p.1 p.2 = y}` has product measure zero. -/
theorem measure_coopShiftedSNRProd_eq_zero {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) {K r : ℕ}
    (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M) (y : ℝ) :
    ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD))
      {p | coopShiftedSNRProd K r p.1 p.2 = y} = 0 := by
  let S : Set ((Fin M → ℝ) × (Fin M → ℝ)) := {p | coopShiftedSNRProd K r p.1 p.2 = y}
  have hSm : MeasurableSet S := measurableSet_eq_fun (measurable_coopShiftedSNRProd K r)
    measurable_const
  rw [← Measure.measurePreserving_swap.measure_preimage hSm.nullMeasurableSet,
    Measure.prod_apply (hSm.preimage measurable_swap), lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hSm.preimage measurable_swap))]
  filter_upwards [bealieuGammaMeasure_ae_pos m Ω_RD lam_RD] with γ_RD hpos
  let c₂ : ℝ := ∏ l ∈ finFilterIco M r K, (1 + γ_RD l)
  have hc₂ : 0 < c₂ := Finset.prod_pos fun l _ ↦ by linarith [hpos l]
  rw [show Prod.mk γ_RD ⁻¹' (Prod.swap ⁻¹' S) = {γ_SD | shiftedSNRProd r γ_SD = y / c₂} by
    ext γ_SD; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change shiftedSNRProd r γ_SD * c₂ = y ↔ shiftedSNRProd r γ_SD = y / c₂
    exact ⟨fun h ↦ eq_div_of_mul_eq hc₂.ne' h, fun h ↦ by rw [h, div_mul_cancel₀ _ hc₂.ne']⟩]
  exact measure_shiftedSNRProd_eq_zero m Ω_SD lam_SD hr (hrK.trans hKM) (y / c₂)
/-- Every level set `{p | accMutualInfo K r p.1 p.2 = R}` has product measure zero. -/
theorem measure_accMutualInfo_eq_zero {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) {K r : ℕ}
    (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M) (R : ℝ) :
    ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD))
      {p | accMutualInfo K r p.1 p.2 = R} = 0 := by
  refine measure_mono_null (t := {p | coopShiftedSNRProd K r p.1 p.2 = (2 : ℝ) ^ R} ∪
      {p | ¬ ((∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l))}) (fun p hp ↦ ?_)
    (measure_union_null (measure_coopShiftedSNRProd_eq_zero m Ω_SD lam_SD Ω_RD lam_RD hr hrK hKM _)
      (ae_iff.mp (ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD)))
  by_cases h12 : (∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l)
  · exact Or.inl (((Real.logb_eq_iff_rpow_eq two_pos (by norm_num)
      (coopShiftedSNRProd_pos K r h12.1 h12.2)).mp ((accMutualInfo_eq_logb_coopShiftedSNRProd K r
      (fun l ↦ (h12.1 l).le) (fun l ↦ (h12.2 l).le)).symm.trans hp)).symm)
  · exact Or.inr h12
private lemma continuous_cdf_map_of_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hnull : ∀ y : ℝ, μ {a | f a = y} = 0) : Continuous (ProbabilityTheory.cdf (μ.map f)) := by
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have _ : NullSingletonClass (μ.map f) :=
    ⟨fun y ↦ by rw [Measure.map_apply hf (measurableSet_singleton y)]; exact hnull y⟩
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms _
/-- Continuity of the CDF of `shiftedSNRProd K` when `1 ≤ K ≤ M` and parameters are valid. -/
theorem continuous_cdf_shiftedSNRProd {M : ℕ} {m : ℝ} {Ω lam : Fin M → ℝ}
    {K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l)
    (hlam : ∀ l, |lam l| < 1) :
    Continuous (ProbabilityTheory.cdf ((bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K))) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  exact continuous_cdf_map_of_null _ (measurable_shiftedSNRProd K)
    (measure_shiftedSNRProd_eq_zero m Ω lam hK hKM)
/-- Continuity of the CDF of `relayShiftedSNRProd r` when `1 ≤ r ≤ M` and parameters are valid. -/
theorem continuous_cdf_relayShiftedSNRProd {M : ℕ} {m : ℝ} {Ω_SR lam_SR : Fin M → ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (hm : 0 < m) (hΩ : ∀ l, 0 < Ω_SR l)
    (hlam : ∀ l, |lam_SR l| < 1) : Continuous (ProbabilityTheory.cdf
    ((bealieuGammaMeasure m Ω_SR lam_SR).map (relayShiftedSNRProd r))) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
  exact continuous_cdf_map_of_null _ (measurable_relayShiftedSNRProd r)
    (measure_relayShiftedSNRProd_eq_zero m Ω_SR lam_SR hr hrM)
/-- Continuity of the CDF of `coopShiftedSNRProd K r` when `1 ≤ r ≤ K ≤ M`. -/
theorem continuous_cdf_coopShiftedSNRProd {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    Continuous (ProbabilityTheory.cdf (((bealieuGammaMeasure m Ω_SD lam_SD).prod
      (bealieuGammaMeasure m Ω_RD lam_RD)).map (fun p ↦ coopShiftedSNRProd K r p.1 p.2))) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SD hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  exact continuous_cdf_map_of_null _ (measurable_coopShiftedSNRProd K r)
    (measure_coopShiftedSNRProd_eq_zero m Ω_SD lam_SD Ω_RD lam_RD hr hrK hKM)
/-- Strict-inequality representation of `condOutageProb` for `1 ≤ r ≤ K ≤ M`. -/
theorem condOutageProb_eq_lt {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M) (R : ℝ) :
    condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R =
      ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).real
        {p | accMutualInfo K r p.1 p.2 < R} := by
  rw [condOutageProb_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    show {p : (Fin M → ℝ) × (Fin M → ℝ) | accMutualInfo K r p.1 p.2 ≤ R} =
      {p | accMutualInfo K r p.1 p.2 < R} ∪ {p | accMutualInfo K r p.1 p.2 = R} by
      ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq,
    measure_union_eq_left_of_null _ (measure_accMutualInfo_eq_zero m Ω_SD lam_SD Ω_RD lam_RD
      hr hrK hKM R)]
/-- Product-threshold reformulation of `condOutageProb` (`coopShiftedSNRProd K r < 2 ^ R`). -/
theorem condOutageProb_eq_coopShiftedSNRProd_lt {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M)
    (R : ℝ) : condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R =
    ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).real
      {p | coopShiftedSNRProd K r p.1 p.2 < (2 : ℝ) ^ R} := by
  rw [condOutageProb_eq_lt m Ω_SD lam_SD Ω_RD lam_RD hr hrK hKM R,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]; congr 1; refine measure_congr ?_
  filter_upwards [ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD] with p ⟨h1, h2⟩
  exact (congrArg (· < R) (accMutualInfo_eq_logb_coopShiftedSNRProd K r
    (fun l ↦ (h1 l).le) (fun l ↦ (h2 l).le))).to_iff.trans
    (Real.logb_lt_iff_lt_rpow one_lt_two (coopShiftedSNRProd_pos K r h1 h2))
/-- Non-strict product-threshold reformulation of `condOutageProb` (`≤ 2 ^ R`). -/
theorem condOutageProb_eq_coopShiftedSNRProd_le {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (K r : ℕ) (R : ℝ) :
    condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R =
      ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).real
        {p | coopShiftedSNRProd K r p.1 p.2 ≤ (2 : ℝ) ^ R} := by
  rw [condOutageProb_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  congr 1; refine measure_congr ?_
  filter_upwards [ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD] with p ⟨h1, h2⟩
  exact (congrArg (· ≤ R) (accMutualInfo_eq_logb_coopShiftedSNRProd K r
    (fun l ↦ (h1 l).le) (fun l ↦ (h2 l).le))).to_iff.trans
    (Real.logb_le_iff_le_rpow one_lt_two (coopShiftedSNRProd_pos K r h1 h2))
/-- Identification of `condOutageProb` with the CDF of `coopShiftedSNRProd K r` at `2 ^ R`. -/
theorem condOutageProb_eq_cdf_coopShiftedSNRProd {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (K r : ℕ) (R : ℝ) :
    condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R = ProbabilityTheory.cdf
      (((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD)).map
        (fun p ↦ coopShiftedSNRProd K r p.1 p.2)) ((2 : ℝ) ^ R) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SD hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  rw [MeasureTheory.Measure.cdf_map _ _ (measurable_coopShiftedSNRProd K r).aemeasurable,
    condOutageProb_eq_coopShiftedSNRProd_le]; rfl
private lemma measureReal_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (s : Set α) :
    (μ.prod ν).real (s ×ˢ Set.univ) = μ.real s := by
  rw [MeasureTheory.measureReal_def, Measure.prod_prod, measure_univ, mul_one]; rfl
/-- At `r = K`, `condOutageProb` equals the direct-link probability `relayMutualInfo K γ < R`. -/
theorem condOutageProb_self_eq_lt {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    {K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) (hm : 0 < m) (hΩ_RD : ∀ l, 0 < Ω_RD l)
    (hlam_RD : ∀ l, |lam_RD l| < 1) (R : ℝ) : condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K K R =
    (bealieuGammaMeasure m Ω_SD lam_SD).real {γ | relayMutualInfo K γ < R} := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  rw [condOutageProb_eq_lt m Ω_SD lam_SD Ω_RD lam_RD hK le_rfl hKM R,
    show {p : (Fin M → ℝ) × (Fin M → ℝ) | accMutualInfo K K p.1 p.2 < R} =
      {γ | relayMutualInfo K γ < R} ×ˢ Set.univ by ext p; simp, measureReal_prod_fst]
/-- At `r = K`, `condOutageProb` equals the direct-link probability `shiftedSNRProd K γ < 2 ^ R`. -/
theorem condOutageProb_self_eq_shiftedSNRProd_lt {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) (hm : 0 < m)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (R : ℝ) :
    condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K K R =
      (bealieuGammaMeasure m Ω_SD lam_SD).real {γ | shiftedSNRProd K γ < (2 : ℝ) ^ R} := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  rw [condOutageProb_eq_coopShiftedSNRProd_lt m Ω_SD lam_SD Ω_RD lam_RD hK le_rfl hKM R,
    show {p : (Fin M → ℝ) × (Fin M → ℝ) | coopShiftedSNRProd K K p.1 p.2 < (2 : ℝ) ^ R} =
      {γ | shiftedSNRProd K γ < (2 : ℝ) ^ R} ×ˢ Set.univ by ext p; simp, measureReal_prod_fst]
/-- At `r = K`, `condOutageProb` equals the CDF of `shiftedSNRProd K` at `2 ^ R`. -/
theorem condOutageProb_self_eq_cdf_shiftedSNRProd {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (K : ℕ)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (R : ℝ) :
    condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K K R = ProbabilityTheory.cdf
      ((bealieuGammaMeasure m Ω_SD lam_SD).map (shiftedSNRProd K)) ((2 : ℝ) ^ R) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_SD hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ_RD hlam_RD
  rw [condOutageProb_eq_coopShiftedSNRProd_le, show {p : (Fin M → ℝ) × (Fin M → ℝ) |
      coopShiftedSNRProd K K p.1 p.2 ≤ (2 : ℝ) ^ R} =
      {γ | shiftedSNRProd K γ ≤ (2 : ℝ) ^ R} ×ˢ Set.univ by ext p; simp, measureReal_prod_fst,
    MeasureTheory.Measure.cdf_map _ _ (measurable_shiftedSNRProd K).aemeasurable]; rfl
private lemma relayMutualInfo_lt_iff_relayShiftedSNRProd_lt {M : ℕ} {R : ℝ} (hR : 0 < R)
    {γ : Fin M → ℝ} (hγ : ∀ l, 0 < γ l) :
    ∀ j : ℕ, relayMutualInfo j γ < R ↔ relayShiftedSNRProd j γ < (2 : ℝ) ^ R
  | 0 => by simp only [relayMutualInfo_zero, relayShiftedSNRProd_zero]
            exact ⟨fun _ ↦ by positivity, fun _ ↦ hR⟩
  | k + 1 => by
      rw [relayMutualInfo_eq_logb_shiftedSNRProd (k + 1) (fun l ↦ (hγ l).le),
        relayShiftedSNRProd_succ, Real.logb_lt_iff_lt_rpow one_lt_two
          (by rw [shiftedSNRProd_def]; exact Finset.prod_pos fun l _ ↦ by linarith [hγ l])]
/-- Difference-of-CDFs formula for `broadcastProb` when `1 ≤ r < K` and `0 < R`. -/
theorem broadcastProb_eq_sub {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ)
    {K r : ℕ} {R : ℝ} (hR : 0 < R) (hr : 1 ≤ r) (hrK : r < K) :
    broadcastProb m Ω_SR lam_SR K r R =
      (bealieuGammaMeasure m Ω_SR lam_SR).real {γ | relayShiftedSNRProd (r - 1) γ < (2 : ℝ) ^ R} -
        (bealieuGammaMeasure m Ω_SR lam_SR).real {γ | relayShiftedSNRProd r γ < (2 : ℝ) ^ R} := by
  let μ := bealieuGammaMeasure m Ω_SR lam_SR
  let A₁ : Set (Fin M → ℝ) := {γ | relayShiftedSNRProd (r - 1) γ < (2 : ℝ) ^ R}
  let A₂ : Set (Fin M → ℝ) := {γ | relayShiftedSNRProd r γ < (2 : ℝ) ^ R}
  have hae_sub : A₂ ≤ᵐ[μ] A₁ := (bealieuGammaMeasure_ae_pos m Ω_SR lam_SR).mono fun γ hpos h2 ↦ by
    change relayShiftedSNRProd (r - 1) γ < (2 : ℝ) ^ R; rcases eq_or_lt_of_le hr with rfl | hr2
    · simp only [tsub_self, relayShiftedSNRProd_zero]; positivity
    · have h2' : relayShiftedSNRProd r γ < (2 : ℝ) ^ R := h2
      rw [relayShiftedSNRProd_of_pos (by omega : 0 < r - 1), shiftedSNRProd_def]
      rw [relayShiftedSNRProd_of_pos (by omega : 0 < r), shiftedSNRProd_def] at h2'
      exact (prod_le_prod_of_subset_real (fun l hl ↦ by
        simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, by omega⟩)
        fun l _ ↦ by linarith [hpos l]).trans_lt h2'
  have hae_eq : broadcastEvent K r R =ᵐ[μ] A₁ \ A₂ :=
    (bealieuGammaMeasure_ae_pos m Ω_SR lam_SR).mono fun γ hpos ↦ by
      rw [mem_broadcastEvent_iff, ite_eq_left_iff.mpr fun h ↦ absurd hrK h]
      exact and_congr (relayMutualInfo_lt_iff_relayShiftedSNRProd_lt hR hpos (r - 1))
        (not_lt.symm.trans (not_congr (relayMutualInfo_lt_iff_relayShiftedSNRProd_lt hR hpos r)))
  have hadd : μ A₁ = μ (A₁ \ A₂) + μ A₂ := (measure_congr (hae_sub.mono fun γ h21 ↦
    ⟨fun h1 ↦ if h2 : γ ∈ A₂ then Or.inr h2 else Or.inl ⟨h1, h2⟩,
      fun h ↦ Or.elim h And.left fun h2 ↦ h21 h2⟩)).trans
    (measure_union disjoint_sdiff_self_left (measurableSet_lt (measurable_relayShiftedSNRProd r)
      measurable_const))
  rw [broadcastProb_def, MeasureTheory.measureReal_def, measure_congr hae_eq,
    ENNReal.eq_sub_of_add_eq (measure_ne_top μ A₂) hadd.symm,
    ENNReal.toReal_sub_of_le (measure_mono_ae hae_sub) (measure_ne_top μ A₁)]; rfl
/-- Terminal-round formula for `broadcastProb` at `r = K` when `1 ≤ K` and `0 < R`. -/
theorem broadcastProb_eq_last {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ)
    {K : ℕ} {R : ℝ} (hR : 0 < R) (hK : 1 ≤ K) : broadcastProb m Ω_SR lam_SR K K R =
    (bealieuGammaMeasure m Ω_SR lam_SR).real {γ | relayShiftedSNRProd (K - 1) γ < (2 : ℝ) ^ R} := by
  rw [broadcastProb_def, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]; congr 1
  refine measure_congr ((bealieuGammaMeasure_ae_pos m Ω_SR lam_SR).mono fun γ hpos ↦ ?_)
  change γ ∈ broadcastEvent K K R ↔ relayShiftedSNRProd (K - 1) γ < (2 : ℝ) ^ R
  rw [mem_broadcastEvent_iff, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl K)]
  rcases eq_or_lt_of_le hK with hK1 | _
  · rw [← hK1]; exact relayMutualInfo_lt_iff_relayShiftedSNRProd_lt hR hpos 0
  · exact relayMutualInfo_lt_iff_relayShiftedSNRProd_lt hR hpos (K - 1)
/-- For `R ≤ 0` and `1 ≤ r ≤ K ≤ M`, `condOutageProb` vanishes identically. -/
theorem condOutageProb_of_nonpos {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M) {R : ℝ} (hR : R ≤ 0) :
    condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R = 0 := by
  rw [condOutageProb_eq_coopShiftedSNRProd_le, MeasureTheory.measureReal_def, show
    ((bealieuGammaMeasure m Ω_SD lam_SD).prod (bealieuGammaMeasure m Ω_RD lam_RD))
      {p | coopShiftedSNRProd K r p.1 p.2 ≤ (2 : ℝ) ^ R} = 0 by
    rw [← nonpos_iff_eq_zero]; refine (measure_mono ?_).trans_eq
      (ae_iff.mp (ae_pos_prod_bealieuGamma m Ω_SD lam_SD Ω_RD lam_RD))
    rintro p (hp : coopShiftedSNRProd K r p.1 p.2 ≤ (2 : ℝ) ^ R) ⟨h1, h2⟩
    have hrpow : (2 : ℝ) ^ R ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le one_lt_two.le hR
    have hfac1 : 1 < ∏ l ∈ finFilterLt M r, (1 + p.1 l) := by
      rw [← Finset.mul_prod_erase _ _ (by simp [finFilterLt]; omega : (⟨0, by omega⟩ : Fin M) ∈ _)]
      nlinarith [h1 ⟨0, by omega⟩, one_le_prod_real ((finFilterLt M r).erase ⟨0, by omega⟩)
        (f := fun l ↦ 1 + p.1 l) fun l _ ↦ by linarith [h1 l]]
    have hfac2 := one_le_prod_real (f := fun l ↦ 1 + p.2 l) (finFilterIco M r K)
      fun l _ ↦ by linarith [h2 l]
    change (∏ l ∈ finFilterLt M r, (1 + p.1 l)) * (∏ l ∈ finFilterIco M r K, (1 + p.2 l)) ≤ _
      at hp; nlinarith, ENNReal.toReal_zero]
/-- For `1 ≤ r ≤ K ≤ M`, `condOutageProb` is continuous in the rate threshold `R` on all of `ℝ`. -/
theorem condOutageProb_continuous {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M) :
    Continuous (condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r) := by
  by_cases hv : (0 < m ∧ (∀ l, 0 < Ω_SD l) ∧ (∀ l, |lam_SD l| < 1)) ∧
      (0 < m ∧ (∀ l, 0 < Ω_RD l) ∧ (∀ l, |lam_RD l| < 1))
  · rw [funext (condOutageProb_eq_cdf_coopShiftedSNRProd hv.1.1 hv.1.2.1 hv.1.2.2
      hv.2.2.1 hv.2.2.2 K r)]
    exact (continuous_cdf_coopShiftedSNRProd hr hrK hKM hv.1.1 hv.1.2.1 hv.1.2.2
      hv.2.2.1 hv.2.2.2).comp (Real.continuous_const_rpow two_pos.ne')
  · rw [show condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r = fun _ ↦ 0 by
      ext R; rw [condOutageProb_def]; rcases not_and_or.mp hv with h1 | h2
      · rw [bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          Measure.zero_prod]; simp
      · rw [bealieuGammaMeasure_def (Ω := Ω_RD), ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          Measure.prod_zero]; simp]; exact continuous_const
/-- For `R ≤ 0` and `K ≤ M`, `outageProb` vanishes identically. -/
theorem outageProb_of_nonpos {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) {K : ℕ} (hKM : K ≤ M) {R : ℝ} (hR : R ≤ 0) :
    outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K R = 0 := by
  rw [outageProb_eq_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_; rw [Finset.mem_Icc] at hr
  rw [condOutageProb_of_nonpos m Ω_SD lam_SD Ω_RD lam_RD hr.1 hr.2 hKM hR, zero_mul]
private lemma broadcastProb_continuousOn_Ioi {M : ℕ} (m : ℝ) (Ω_SR lam_SR : Fin M → ℝ)
    {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K) (hKM : K ≤ M) :
    ContinuousOn (broadcastProb m Ω_SR lam_SR K r) (Set.Ioi 0) := by
  by_cases hv : 0 < m ∧ (∀ l, 0 < Ω_SR l) ∧ (∀ l, |lam_SR l| < 1)
  · obtain ⟨hm, hΩ, hlam⟩ := hv; have _ := isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
    have hterm : ∀ j ≤ M, ContinuousOn (fun R : ℝ ↦ (bealieuGammaMeasure m Ω_SR lam_SR).real
        {γ | relayShiftedSNRProd j γ < (2 : ℝ) ^ R}) (Set.Ioi 0) := fun j hjM ↦ by
      cases j with
      | zero => refine (continuousOn_const (c := (1 : ℝ))).congr fun R _ ↦ ?_
                rw [show {γ : Fin M → ℝ | relayShiftedSNRProd 0 γ < (2 : ℝ) ^ R} = Set.univ by
                  ext γ; simp [Real.rpow_pos_of_pos two_pos R], MeasureTheory.measureReal_def,
                  measure_univ, ENNReal.toReal_one]
      | succ k =>
          refine ((continuous_cdf_relayShiftedSNRProd (Nat.succ_le_succ (Nat.zero_le k)) hjM hm hΩ
            hlam).comp (Real.continuous_const_rpow two_pos.ne')).continuousOn.congr fun R _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [MeasureTheory.Measure.cdf_map _ _
            (measurable_relayShiftedSNRProd (k + 1)).aemeasurable]
          change (bealieuGammaMeasure m Ω_SR lam_SR).real {γ | relayShiftedSNRProd (k + 1) γ < _} =
            (bealieuGammaMeasure m Ω_SR lam_SR).real {γ | relayShiftedSNRProd (k + 1) γ ≤ _}
          rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
            show {γ : Fin M → ℝ | relayShiftedSNRProd (k + 1) γ ≤ (2 : ℝ) ^ R} =
              {γ | relayShiftedSNRProd (k + 1) γ < (2 : ℝ) ^ R} ∪
                {γ | relayShiftedSNRProd (k + 1) γ = (2 : ℝ) ^ R} by
              ext γ; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact le_iff_lt_or_eq,
            measure_union_eq_left_of_null _ (measure_relayShiftedSNRProd_eq_zero m Ω_SR lam_SR
              (Nat.succ_le_succ (Nat.zero_le k)) hjM _)]
    rcases eq_or_lt_of_le hrK with rfl | hrK_lt
    · exact (hterm (r - 1) (by omega)).congr fun R hR ↦ broadcastProb_eq_last m Ω_SR lam_SR hR hr
    · exact ((hterm (r - 1) (by omega)).sub (hterm r (by omega))).congr fun R hR ↦
        broadcastProb_eq_sub m Ω_SR lam_SR hR hr hrK_lt
  · rw [show broadcastProb m Ω_SR lam_SR K r = fun _ ↦ 0 by ext R; rw [broadcastProb_def,
      bealieuGammaMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hv]; simp]
    exact continuousOn_const
private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {t : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  induction s using Finset.cons_induction with
  | empty => simp [continuousOn_const]
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦
        hf i (Finset.mem_cons.mpr (.inr hi)))
/-- For `K ≤ M`, `outageProb` is continuous in the initial transmission rate `R` on all of `ℝ`. -/
theorem outageProb_continuous {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) {K : ℕ} (hKM : K ≤ M) :
    Continuous (outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K) := by
  rw [continuous_iff_continuousAt]; intro R₀; rcases lt_trichotomy R₀ 0 with hneg | rfl | hpos
  · exact ((continuousOn_const (s := Set.Iio (0 : ℝ)) (c := (0 : ℝ))).congr fun R
      (hR : R ∈ Set.Iio (0 : ℝ)) ↦ outageProb_of_nonpos m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD
        hKM hR.out.le).continuousAt (isOpen_Iio.mem_nhds hneg)
  · rw [ContinuousAt, outageProb_of_nonpos m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD hKM le_rfl]
    have hsc := continuousOn_univ.mp (continuousOn_finset_sum_real (Finset.Icc 1 K) fun r hr ↦
      (condOutageProb_continuous m Ω_SD lam_SD Ω_RD lam_RD (Finset.mem_Icc.mp hr).1
        (Finset.mem_Icc.mp hr).2 hKM).continuousOn)
    have hsz : (∑ r ∈ Finset.Icc 1 K, condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ condOutageProb_of_nonpos m Ω_SD lam_SD Ω_RD lam_RD
        (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 hKM le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa [hsz] using
      (hsc.continuousAt (x := 0)).tendsto) (fun _ ↦ outageProb_nonneg _ _ _ _ _ _ _ _ _) fun R ↦ ?_
    rw [outageProb_eq_sum]; exact Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right
      (condOutageProb_nonneg _ _ _ _ _ _ _ _) (broadcastProb_le_one _ _ _ _ _ _)
  · refine (?_ : ContinuousOn (outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K)
        (Set.Ioi 0)).continuousAt (isOpen_Ioi.mem_nhds hpos)
    rw [funext (outageProb_eq_sum m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K)]
    exact continuousOn_finset_sum_real _ fun r hr ↦
      (condOutageProb_continuous m Ω_SD lam_SD Ω_RD lam_RD (Finset.mem_Icc.mp hr).1
        (Finset.mem_Icc.mp hr).2 hKM).continuousOn.mul
      (broadcastProb_continuousOn_Ioi m Ω_SR lam_SR (Finset.mem_Icc.mp hr).1
        (Finset.mem_Icc.mp hr).2 hKM)
/-- Under valid channel parameters, `condOutageProb` tends to `1` as `R → ∞`. -/
theorem tendsto_condOutageProb_atTop {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (K r : ℕ) :
    Tendsto (condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r) atTop (𝓝 1) := by
  rw [funext (condOutageProb_eq_cdf_coopShiftedSNRProd hm hΩ_SD hlam_SD hΩ_RD hlam_RD K r)]
  exact (ProbabilityTheory.tendsto_cdf_atTop _).comp
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two)
/-- Under valid channel parameters and `1 ≤ K`, `outageProb` tends to `1` as `R → ∞`. -/
theorem tendsto_outageProb_atTop {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    Tendsto (outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD K) atTop (𝓝 1) := by
  have hcons : ∀ s : Finset ℕ, Tendsto (fun R : ℝ ↦ ∑ r ∈ s,
      (1 - condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R)) atTop (𝓝 0) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
        have ha := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_condOutageProb_atTop hm hΩ_SD hlam_SD hΩ_RD hlam_RD K a)
        rw [sub_self] at ha; simp_rw [Finset.sum_cons]; simpa only [add_zero] using ha.add ih
  have hlo : Tendsto (fun R : ℝ ↦ 1 - ∑ r ∈ Finset.Icc 1 K,
      (1 - condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcons (Finset.Icc 1 K))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (.of_forall fun R ↦ outageProb_le_one _ _ _ _ _ _ _ _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hle : ∑ r ∈ Finset.Icc 1 K, (1 - condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R) *
      broadcastProb m Ω_SR lam_SR K r R ≤
      ∑ r ∈ Finset.Icc 1 K, (1 - condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R) :=
    Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right
      (sub_nonneg.mpr (condOutageProb_le_one _ _ _ _ _ _ _ _)) (broadcastProb_le_one _ _ _ _ _ _)
  have hs := sum_broadcastProb_eq_one hK hR hm hΩ_SR hlam_SR
  rw [outageProb_eq_sum]; linarith [show ∑ r ∈ Finset.Icc 1 K, (1 -
      condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R) * broadcastProb m Ω_SR lam_SR K r R =
    1 - ∑ r ∈ Finset.Icc 1 K, condOutageProb m Ω_SD lam_SD Ω_RD lam_RD K r R *
      broadcastProb m Ω_SR lam_SR K r R by
    simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul, hs]]

end Papers.arxiv_2209_10946
end
