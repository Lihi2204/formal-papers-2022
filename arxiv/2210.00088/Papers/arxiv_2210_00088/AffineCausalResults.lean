module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.LearningRiskBounds

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Section 4 Affine Causal Models and Decay Rates

Formalizes the positive Section 4.1--4.2 weak-dependence and decay-rate results of Diop and Kengne,
"Statistical learning for $\psi$-weakly dependent processes" (`arXiv:2210.00088`, CC BY 4.0):

- Finiteness of the $\tau$-dependence coefficients (`tauPairCoeff_le_two_integral`,
  `tauCoeff_le_of_uniform_L1`, `tauCoeff_ne_top_of_uniform_L1`, `tauCoeff_ne_top_of_stationary`)
  and covariance inequality $\theta(r) \le \tau(r)$ (`L713`, `L719`, `L731`) via
  `tau_ge_theta_of_bdd_one_of_uniform_L1`, `tau_ge_theta_of_bdd_one`, and
  `tau_ge_theta_of_monotone_sq`.
- Bounded causal expansion from bounded innovations (`L821--828`) and resulting satisfaction of
  `(A1)` and `(A2)` (`L828--830`).
- Geometric decay $\mathcal{O}(\exp(-\kappa \sqrt{j}))$ (`L842`) implying the `(A3)` moment-sum
  condition `\label{cond_under_WD}` with $\mu = 2$ and $\mathcal{O}(j^{-2})$ tail (`L844`).
- Riemannian decay $\mathcal{O}((\log j / j)^{\gamma - 1})$ (`L850`) implying
  $\mathcal{O}(j^{-2})$ for $\gamma > 3$.

The necessity counterexamples `tau_ge_theta_without_bdd_one_false` and
`tau_ge_theta_monotone_false` for `‖g₁‖_∞ ≤ 1` and `StrictMono t` live in
`TauThetaCounterexamples`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tauPairCoeff_le_two_integral`, `tauCoeff_le_of_uniform_L1`, `tauCoeff_ne_top_of_uniform_L1`,
  `tauCoeff_ne_top_of_stationary`: $L^1$ finiteness bounds for `tauPairCoeff` and `tauCoeff`.
- `tau_ge_theta_of_bdd_one_of_uniform_L1`, `tau_ge_theta_of_bdd_one`,
  `tau_ge_theta_of_monotone_sq`: $\theta$-weak dependence bounds via `tauCoeff`.
- `bounded_causal_expansion_of_bounded_innovations`, `bounded_causal_expansion_sat_A1_A2`:
  boundedness of causal representations and `(A1)`--`(A2)` on bounded innovation domains.
- `acx_geometric_rate_bound`, `cond_under_WD_mu_two_of_exp_sqrt`: geometric decay and `(A3)`
  verification with $\mu = 2$.
- `acx_riemannian_rate_bound`, `riemannian_o_j_neg_two`: Riemannian decay rates for $\gamma > 3$.

## Source correspondence

Corresponds to `Stat_learn_weak_dep_v28_bis.tex`:
- Section 4.1 (`L713--731`): $\tau$-coefficients and comparison $\eta(j) \le \theta(j) \le \tau(j)$.
- Section 4.2 (`L821--850`): items (i)--(iii).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2210_00088

section Section4Results

private lemma continuous_of_inLambdaOne {E : Type*} [NormedAddCommGroup E] {w : ℕ}
    {g : (Fin w → E) → ℝ} (hg : InLambdaOne E g) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hw : w = 0
  · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ Fin.elim0 (hw ▸ i)
    subst hxy; simpa using hε
  · refine ⟨ε / w, div_pos hε (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (inLambdaOne_iff.mp hg).2 y x
    rw [l1TupleDist_def] at h1
    have hne : (Finset.univ : Finset (Fin w)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
    calc |g y - g x| ≤ ∑ i : Fin w, ‖y i - x i‖ := h1
      _ < ∑ _i : Fin w, (ε / w) := Finset.sum_lt_sum_of_nonempty hne
          fun i _ ↦ by simpa [dist_eq_norm] using (dist_le_pi_dist y x i).trans_lt hy
      _ = ε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr hw]

private lemma l1TupleLip_pos_le {E : Type*} [NormedAddCommGroup E] {w : ℕ}
    {g : (Fin w → E) → ℝ} (hg : InLambdaOne E g) {x y : Fin w → E} :
    |g x - g y| ≤ l1TupleLip g * l1TupleDist x y :=
  abs_sub_le_l1TupleLip_mul_l1TupleDist hg x y

private lemma integrable_map_snd {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} {f : γ → ℝ} (hf : Measurable f)
    {g₁ : Ω → β} (hg₁ : Measurable g₁) {g₂ : Ω → γ} (hg₂ : Measurable g₂)
    (hInt : Integrable (fun ω ↦ f (g₂ ω)) P) :
    Integrable (fun p : β × γ ↦ f p.2) (P.map (fun ω ↦ (g₁ ω, g₂ ω))) :=
  (integrable_map_measure (hf.comp measurable_snd).aestronglyMeasurable
    (hg₁.prodMk hg₂).aemeasurable).mpr hInt

/-- Upper bound $\tau(\mathcal{V}, U) \le 2 \mathbb{E}[\|U\|_{\ell^1}]$ (`L713--717`). -/
theorem tauPairCoeff_le_two_integral {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E] [StandardBorelSpace E]
    (mV : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {l : ℕ} {U : Ω → Fin l → E}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hU_meas : @Measurable Ω (Fin l → E) mΩ _ U)
    (hU_int : Integrable (fun ω ↦ l1TupleNorm (U ω)) P) :
    tauPairCoeff mV U P ≤ ENNReal.ofReal (2 * ∫ ω, l1TupleNorm (U ω) ∂P) := by
  let κ := @ProbabilityTheory.condDistrib Ω Ω (Fin l → E) inferInstance inferInstance
    inferInstance mΩ (mV ⊓ mΩ) U id P inferInstance
  have hid_meas : @Measurable Ω Ω mΩ (mV ⊓ mΩ) id :=
    (@measurable_id Ω (mV ⊓ mΩ)).mono inf_le_right le_rfl
  have hl1_cont : Continuous (fun x : Fin l → E ↦ l1TupleNorm x) := by
    simp_rw [l1TupleNorm_def]
    exact continuous_finsetSum _ fun i _ ↦ continuous_norm.comp (continuous_apply i)
  have hl1_meas : Measurable (fun x : Fin l → E ↦ l1TupleNorm x) := hl1_cont.measurable
  have hprod_int : Integrable (fun p : Ω × (Fin l → E) ↦ l1TupleNorm p.2)
      (@Measure.map Ω (Ω × (Fin l → E)) mΩ ((mV ⊓ mΩ).prod inferInstance)
        (fun ω ↦ (id ω, U ω)) P) :=
    @integrable_map_snd Ω Ω (Fin l → E) mΩ (mV ⊓ mΩ) _ P (fun x ↦ l1TupleNorm x)
      hl1_meas id hid_meas U hU_meas hU_int
  have hid_aem := aemeasurable_id'' P (inf_le_right : mV ⊓ mΩ ≤ mΩ)
  have hκ_int_ae : ∀ᵐ ω ∂P, Integrable (fun x ↦ l1TupleNorm x) (κ ω) :=
    MeasureTheory.Integrable.condDistrib_ae (μ := P) (mβ := mV ⊓ mΩ)
      (X := id) (Y := U) hid_aem hU_meas.aemeasurable hprod_int
  have hmap_int : Integrable (fun x ↦ l1TupleNorm x)
      (@Measure.map Ω (Fin l → E) mΩ inferInstance U P) :=
    (integrable_map_measure hl1_meas.aestronglyMeasurable hU_meas.aemeasurable).mpr hU_int
  have hPmap_prob : IsProbabilityMeasure (@Measure.map Ω (Fin l → E) mΩ inferInstance U P) :=
    inferInstance
  have hκ_int_P : Integrable (fun ω ↦ ∫ x, l1TupleNorm x ∂(κ ω)) P :=
    MeasureTheory.Integrable.integral_condDistrib (μ := P) (mβ := mV ⊓ mΩ)
      (X := id) (Y := U) hid_aem hU_meas.aemeasurable hprod_int
  have hsum_int : Integrable (fun ω ↦
      (∫ x, l1TupleNorm x ∂(κ ω)) + ∫ x, l1TupleNorm x ∂(P.map U)) P :=
    hκ_int_P.add (integrable_const _)
  have hsum_nn : 0 ≤ᵐ[P] fun ω ↦
      (∫ x, l1TupleNorm x ∂(κ ω)) + ∫ x, l1TupleNorm x ∂(P.map U) :=
    ae_of_all _ fun ω ↦ add_nonneg (integral_nonneg fun x ↦ l1TupleNorm_nonneg x)
      (integral_nonneg fun x ↦ l1TupleNorm_nonneg x)
  have hce_eq : P[fun ω ↦ l1TupleNorm (U ω) | (mV ⊓ mΩ).comap id] =ᵐ[P]
      fun ω ↦ ∫ x, l1TupleNorm x ∂(κ ω) :=
    ProbabilityTheory.condExp_ae_eq_integral_condDistrib hid_meas hU_meas.aemeasurable
      hl1_cont.stronglyMeasurable hU_int
  have h1 : ∫ ω, (∫ x, l1TupleNorm x ∂(κ ω)) ∂P = ∫ ω, l1TupleNorm (U ω) ∂P := by
    rw [← integral_congr_ae hce_eq, MeasurableSpace.comap_id, integral_condExp inf_le_right]
  have h2 : ∫ x, l1TupleNorm x ∂(P.map U) = ∫ ω, l1TupleNorm (U ω) ∂P :=
    integral_map hU_meas.aemeasurable hl1_meas.aestronglyMeasurable
  rw [tauPairCoeff_def]
  have hle_ae : (fun ω ↦ ⨆ (h : {h : (Fin l → E) → ℝ // InLambdaOne E h}),
      ENNReal.ofReal |(∫ x, h.1 x ∂(κ ω)) - ∫ x, h.1 x ∂(P.map U)|) ≤ᵐ[P]
      fun ω ↦ ENNReal.ofReal
        ((∫ x, l1TupleNorm x ∂(κ ω)) + ∫ x, l1TupleNorm x ∂(P.map U)) := by
    filter_upwards [hκ_int_ae] with ω hω_int
    refine iSup_le fun h ↦ ?_
    obtain ⟨B, hB⟩ := (inLambdaOne_iff.mp h.2).1
    have hh_cont : Continuous h.1 := continuous_of_inLambdaOne h.2
    have hh_κ : Integrable h.1 (κ ω) :=
      Integrable.of_bound hh_cont.measurable.aestronglyMeasurable B
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
    have hh_map : Integrable h.1 (P.map U) :=
      Integrable.of_bound hh_cont.measurable.aestronglyMeasurable B
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
    have h0_κ : ∫ _x, h.1 0 ∂(κ ω) = h.1 0 := by simp
    have h0_map : ∫ _x, h.1 0 ∂(P.map U) = h.1 0 := by simp
    have hsub_eq : (∫ x, h.1 x ∂(κ ω)) - ∫ x, h.1 x ∂(P.map U) =
        (∫ x, (h.1 x - h.1 0) ∂(κ ω)) - ∫ x, (h.1 x - h.1 0) ∂(P.map U) := by
      rw [integral_sub hh_κ (integrable_const _), integral_sub hh_map (integrable_const _),
        h0_κ, h0_map]
      ring
    have hbound_x : ∀ x : Fin l → E, |h.1 x - h.1 0| ≤ l1TupleNorm x := fun x ↦ by
      simpa [l1TupleDist_zero_right] using (inLambdaOne_iff.mp h.2).2 x 0
    have hI1 : |∫ x, (h.1 x - h.1 0) ∂(κ ω)| ≤ ∫ x, l1TupleNorm x ∂(κ ω) :=
      abs_integral_le_integral_abs.trans
        (integral_mono (hh_κ.sub (integrable_const _)).abs hω_int hbound_x)
    have hI2 : |∫ x, (h.1 x - h.1 0) ∂(P.map U)| ≤ ∫ x, l1TupleNorm x ∂(P.map U) :=
      abs_integral_le_integral_abs.trans
        (integral_mono (hh_map.sub (integrable_const _)).abs hmap_int hbound_x)
    rw [hsub_eq]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add hI1 hI2))
  calc ∫⁻ ω, ⨆ (h : {h : (Fin l → E) → ℝ // InLambdaOne E h}),
          ENNReal.ofReal |(∫ x, h.1 x ∂(κ ω)) - ∫ x, h.1 x ∂(P.map U)| ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal
          ((∫ x, l1TupleNorm x ∂(κ ω)) + ∫ x, l1TupleNorm x ∂(P.map U)) ∂P :=
        lintegral_mono_ae hle_ae
    _ = ENNReal.ofReal (2 * ∫ ω, l1TupleNorm (U ω) ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hsum_int hsum_nn,
          integral_add hκ_int_P (integrable_const _), h1, integral_const, probReal_univ, one_smul,
          h2, two_mul]

/-- Uniform $L^1$ bound on `Z` implies $\tau(r) \le 2 C$. -/
theorem tauCoeff_le_of_uniform_L1 {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℤ → Ω → E} (hZ : ∀ t, Measurable (Z t))
    (hZ_int : ∀ t, Integrable (fun ω ↦ ‖Z t ω‖) P) {C : ℝ}
    (hZ_bdd : ∀ t, ∫ ω, ‖Z t ω‖ ∂P ≤ C) (r : ℕ) :
    tauCoeff Z P r ≤ ENNReal.ofReal (2 * C) := by
  have hC : 0 ≤ C := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hZ_bdd 0)
  rw [tauCoeff_def]
  refine iSup₂_le fun l hl ↦ iSup₂_le fun i t ↦ iSup₂_le fun _ _ ↦ ?_
  have hU_meas : @Measurable Ω (Fin l → E) mΩ _ (fun ω (a : Fin l) ↦ Z (t a) ω) :=
    Measurable.of_eval fun a ↦ hZ (t a)
  have hU_int : Integrable (fun ω ↦ l1TupleNorm (fun a : Fin l ↦ Z (t a) ω)) P := by
    simp_rw [l1TupleNorm_def]
    exact integrable_finsetSum _ fun a _ ↦ hZ_int (t a)
  have hint_le : ∫ ω, l1TupleNorm (fun a : Fin l ↦ Z (t a) ω) ∂P ≤ (l : ℝ) * C := by
    simp_rw [l1TupleNorm_def]
    rw [integral_finsetSum _ fun a _ ↦ hZ_int (t a)]
    calc ∑ a : Fin l, ∫ ω, ‖Z (t a) ω‖ ∂P
        ≤ ∑ _a : Fin l, C := Finset.sum_le_sum fun a _ ↦ hZ_bdd (t a)
      _ = (l : ℝ) * C := by simp [nsmul_eq_mul]
  have hpair := tauPairCoeff_le_two_integral (twoSidedPastSigma Z i) hU_meas hU_int
  have hpair_le : tauPairCoeff (twoSidedPastSigma Z i) (fun ω a ↦ Z (t a) ω) P ≤
      (l : ℝ≥0∞) * ENNReal.ofReal (2 * C) := by
    calc tauPairCoeff (twoSidedPastSigma Z i) (fun ω a ↦ Z (t a) ω) P
        ≤ ENNReal.ofReal (2 * ∫ ω, l1TupleNorm (fun a : Fin l ↦ Z (t a) ω) ∂P) := hpair
      _ ≤ ENNReal.ofReal (2 * ((l : ℝ) * C)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = (l : ℝ≥0∞) * ENNReal.ofReal (2 * C) := by
          rw [show 2 * ((l : ℝ) * C) = (l : ℝ) * (2 * C) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
  calc (l : ℝ≥0∞)⁻¹ * tauPairCoeff (twoSidedPastSigma Z i) (fun ω a ↦ Z (t a) ω) P
      ≤ (l : ℝ≥0∞)⁻¹ * ((l : ℝ≥0∞) * ENNReal.ofReal (2 * C)) :=
        mul_le_mul_of_nonneg_left hpair_le (by simp)
    _ = ENNReal.ofReal (2 * C) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hl.ne')
          (ENNReal.natCast_ne_top l), one_mul]

/-- Uniform $L^1$ bound on `Z` guarantees `tauCoeff Z P r ≠ ⊤`. -/
theorem tauCoeff_ne_top_of_uniform_L1 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℤ → Ω → E} (hZ : ∀ t, Measurable (Z t))
    (hZ_int : ∀ t, Integrable (fun ω ↦ ‖Z t ω‖) P)
    (hZ_bdd : ∃ C, ∀ t, ∫ ω, ‖Z t ω‖ ∂P ≤ C) (r : ℕ) :
    tauCoeff Z P r ≠ ⊤ := by
  obtain ⟨C, hC⟩ := hZ_bdd
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tauCoeff_le_of_uniform_L1 hZ hZ_int hC r)

private lemma uniform_L1_of_stationary {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    {Z : ℤ → Ω → E} (hZ_stat : IsTwoSidedStationary Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z 0 ω‖) P) :
    (∀ t, Measurable (Z t)) ∧ (∀ t, Integrable (fun ω ↦ ‖Z t ω‖) P) ∧
      ∃ C, ∀ t, ∫ ω, ‖Z t ω‖ ∂P ≤ C := by
  refine ⟨(isTwoSidedStationary_iff.mp hZ_stat).1, fun t ↦ ?_,
    ⟨∫ ω, ‖Z 0 ω‖ ∂P, fun t ↦ ?_⟩⟩
  · have hid := (hZ_stat.identDistrib_coord t).comp continuous_norm.measurable
    exact hid.integrable_iff.mpr hZ_int
  · have hid := (hZ_stat.identDistrib_coord t).comp continuous_norm.measurable
    exact hid.integral_eq.le

/-- Strict stationarity plus `L^1` at time `0` guarantees finiteness of `tauCoeff Z P r`. -/
theorem tauCoeff_ne_top_of_stationary {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [StandardBorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℤ → Ω → E}
    (hZ_stat : IsTwoSidedStationary Z P) (hZ_int : Integrable (fun ω ↦ ‖Z 0 ω‖) P) (r : ℕ) :
    tauCoeff Z P r ≠ ⊤ := by
  rcases uniform_L1_of_stationary hZ_stat hZ_int with ⟨hZ, hZ_int_all, hZ_bdd⟩
  exact tauCoeff_ne_top_of_uniform_L1 hZ hZ_int_all hZ_bdd r

/-- Comparison $\theta(r) \le \tau(r)$ under uniform $L^1$ bounds (`L713`, `L731`): for
`u, v ≥ 1` and `g₁, g₂ ∈ Λ₁(E)` with `‖g₁‖_∞ ≤ 1`,
`|cov[g₁ ∘ Z_s, g₂ ∘ Z_t; P]| ≤ v * l1TupleLip g₂ * (tauCoeff Z P r).toReal`. -/
theorem tau_ge_theta_of_bdd_one_of_uniform_L1 {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [StandardBorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℤ → Ω → E} (hZ : ∀ t, Measurable (Z t))
    (hZ_int : ∀ t, Integrable (fun ω ↦ ‖Z t ω‖) P)
    (hZ_bdd : ∃ C, ∀ t, ∫ ω, ‖Z t ω‖ ∂P ≤ C)
    {u v r : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {g₁ : (Fin u → E) → ℝ} {g₂ : (Fin v → E) → ℝ}
    (hg₁ : InLambdaOne E g₁) (hg₁_bdd : ∀ x, |g₁ x| ≤ 1) (hg₂ : InLambdaOne E g₂)
    {s : Fin u → ℤ} {t : Fin v → ℤ} (hs : Monotone s) (ht : StrictMono t)
    (hst : ∀ i j, s i + (r : ℤ) ≤ t j) :
    |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| ≤
      (v : ℝ) * l1TupleLip g₂ * (tauCoeff Z P r).toReal := by
  have htau : tauCoeff Z P r ≠ ⊤ := tauCoeff_ne_top_of_uniform_L1 hZ hZ_int hZ_bdd r
  let X : Ω → ℝ := fun ω ↦ g₁ (fun i ↦ Z (s i) ω)
  let Y : Ω → ℝ := fun ω ↦ g₂ (fun j ↦ Z (t j) ω)
  have hL₂_nn : 0 ≤ l1TupleLip g₂ := l1TupleLip_nonneg g₂
  rcases eq_or_lt_of_le hL₂_nn with hL₂_zero | hL₂_pos
  · have hconst : ∀ x y, g₂ x = g₂ y := by
      intro x y
      have h0 : |g₂ x - g₂ y| ≤ 0 := by
        simpa [← hL₂_zero] using l1TupleLip_pos_le hg₂ (x := x) (y := y)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have hΩ : Nonempty Ω := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
      exact one_ne_zero h1.symm
    obtain ⟨ω₀⟩ := hΩ
    have hY_const : Y = fun _ ↦ Y ω₀ := funext fun ω ↦ hconst _ _
    rw [show cov[X, Y; P] = cov[X, fun _ ↦ Y ω₀; P] from congrArg (cov[X, ·; P]) hY_const,
      ProbabilityTheory.covariance_const_right, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL₂_nn) ENNReal.toReal_nonneg
  · let L₂ := l1TupleLip g₂
    let h₂ : (Fin v → E) → ℝ := fun x ↦ L₂⁻¹ * g₂ x
    have hh₂ : InLambdaOne E h₂ := by
      rw [inLambdaOne_iff]
      obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
      refine ⟨⟨L₂⁻¹ * B₂, fun x ↦ ?_⟩, fun x y ↦ ?_⟩
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL₂_pos.le)]
        exact mul_le_mul_of_nonneg_left (hB₂ x) (inv_nonneg.mpr hL₂_pos.le)
      · rw [show h₂ x - h₂ y = L₂⁻¹ * (g₂ x - g₂ y) by ring, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hL₂_pos.le), inv_mul_le_iff₀ hL₂_pos]
        exact l1TupleLip_pos_le hg₂
    let i₀ : ℤ := s ⟨u - 1, Nat.sub_lt hu zero_lt_one⟩
    let mVFn : ℤ → MeasurableSpace Ω := twoSidedPastSigma Z
    have hmV_le : mVFn i₀ ≤ mΩ := by
      dsimp only [mVFn]
      rw [twoSidedPastSigma_def]
      exact iSup₂_le fun k _ ↦ (hZ k).comap_le
    have hX_meas_mV : Measurable[mVFn i₀] X := by
      have hg₁_meas : Measurable g₁ := (continuous_of_inLambdaOne hg₁).measurable
      refine hg₁_meas.comp (@Measurable.of_eval _ _ _ (mVFn i₀) _ _ fun a ↦ ?_)
      have hle : MeasurableSpace.comap (Z (s a)) inferInstance ≤ mVFn i₀ := by
        dsimp only [mVFn]
        rw [twoSidedPastSigma_def]
        exact le_iSup₂_of_le (s a) (hs (Nat.le_sub_one_of_lt a.2)) le_rfl
      exact (comap_measurable (Z (s a))).mono hle le_rfl
    have hX_sm : StronglyMeasurable[mVFn i₀] X := hX_meas_mV.stronglyMeasurable
    have hX_meas : @Measurable Ω ℝ mΩ _ X :=
      @Measurable.mono Ω ℝ (mVFn i₀) mΩ _ _ X hX_meas_mV hmV_le le_rfl
    have hX_mem : MemLp X 2 P := MemLp.of_bound hX_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg₁_bdd _)
    obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
    have hY_meas : @Measurable Ω ℝ mΩ _ Y :=
      (continuous_of_inLambdaOne hg₂).measurable.comp
        (@Measurable.of_eval _ _ _ mΩ _ _ fun j ↦ hZ (t j))
    have hY_mem : MemLp Y 2 P := MemLp.of_bound hY_meas.aestronglyMeasurable B₂
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB₂ _)
    have hY_int : Integrable Y P := hY_mem.integrable one_le_two
    let U : Ω → Fin v → E := fun ω a ↦ Z (t a) ω
    have hU_meas : Measurable U := Measurable.of_eval fun a ↦ hZ (t a)
    let Y₂ : Ω → ℝ := fun ω ↦ h₂ (U ω)
    have hh₂_cont : Continuous h₂ := continuous_of_inLambdaOne hh₂
    have hY₂_int : Integrable Y₂ P := by
      have hm : @Measurable Ω ℝ mΩ _ Y₂ := hh₂_cont.measurable.comp hU_meas
      exact Integrable.of_bound hm.aestronglyMeasurable (L₂⁻¹ * B₂)
        (Eventually.of_forall fun ω ↦ by
          simp only [Y₂, h₂, L₂, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hL₂_pos]
          exact mul_le_mul_of_nonneg_left (hB₂ _) (inv_nonneg.mpr hL₂_pos.le))
    have hXY_int : Integrable (X * Y) P := hX_mem.integrable_mul hY_mem
    have hcov_eq : cov[X, Y; P] = ∫ ω, X ω * (P[Y | mVFn i₀] ω - ∫ ω', Y ω' ∂P) ∂P := by
      rw [ProbabilityTheory.covariance_eq_sub hX_mem hY_mem]
      have hce : ∫ ω, (X * Y) ω ∂P = ∫ ω, X ω * P[Y | mVFn i₀] ω ∂P := by
        rw [← integral_condExp hmV_le]
        simpa [Pi.mul_apply] using integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left hX_sm hXY_int hY_int)
      have hX_int : Integrable X P := hX_mem.integrable one_le_two
      have hX_ce_int : Integrable (fun ω ↦ X ω * P[Y | mVFn i₀] ω) P :=
        (integrable_congr (condExp_mul_of_stronglyMeasurable_left
          hX_sm hXY_int hY_int)).mp integrable_condExp
      rw [hce, show (∫ ω, X ω ∂P) * (∫ ω', Y ω' ∂P) =
          ∫ ω, X ω * (∫ ω', Y ω' ∂P) ∂P from (integral_mul_const _ _).symm,
        ← integral_sub hX_ce_int (hX_int.mul_const _)]
      congr 1; ext ω; ring
    have hY_scale : Y = L₂ • Y₂ := by
      ext ω; dsimp only [Y, Y₂, U, h₂, smul_eq_mul]
      exact (mul_inv_cancel_left₀ hL₂_pos.ne' _).symm
    have hce_scale : P[Y | mVFn i₀] =ᵐ[P] fun ω ↦ L₂ * P[Y₂ | mVFn i₀] ω := by
      rw [hY_scale]; exact condExp_smul L₂ Y₂ (mVFn i₀)
    have hint_scale : ∫ ω', Y ω' ∂P = L₂ * ∫ ω', Y₂ ω' ∂P := by
      rw [hY_scale]
      simpa [Pi.smul_apply, smul_eq_mul] using integral_smul L₂ Y₂ (μ := P)
    have hcov_le : |cov[X, Y; P]| ≤ L₂ * ∫ ω, |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| ∂P := by
      rw [hcov_eq]
      have hsub_int : Integrable (fun ω ↦ X ω * (P[Y | mVFn i₀] ω - ∫ ω', Y ω' ∂P)) P := by
        have h1 : Integrable (fun ω ↦ X ω * P[Y | mVFn i₀] ω) P :=
          (integrable_congr (condExp_mul_of_stronglyMeasurable_left
            hX_sm hXY_int hY_int)).mp integrable_condExp
        have h2 : Integrable (fun ω ↦ X ω * ∫ ω', Y ω' ∂P) P :=
          (hX_mem.integrable one_le_two).mul_const _
        exact (h1.sub h2).congr (ae_of_all _ fun ω ↦ by simp [mul_sub])
      have habs_le : |∫ ω, X ω * (P[Y | mVFn i₀] ω - ∫ ω', Y ω' ∂P) ∂P| ≤
          ∫ ω, |X ω * (P[Y | mVFn i₀] ω - ∫ ω', Y ω' ∂P)| ∂P :=
        abs_integral_le_integral_abs
      refine habs_le.trans ?_
      have h_ae : (fun ω ↦ |X ω * (P[Y | mVFn i₀] ω - ∫ ω', Y ω' ∂P)|) ≤ᵐ[P]
          fun ω ↦ L₂ * |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| := by
        filter_upwards [hce_scale] with ω hω
        rw [abs_mul, hω, hint_scale, ← mul_sub, abs_mul, abs_of_nonneg hL₂_pos.le]
        calc |X ω| * (L₂ * |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P|)
            ≤ 1 * (L₂ * |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P|) :=
              mul_le_mul_of_nonneg_right (hg₁_bdd _) (mul_nonneg hL₂_pos.le (abs_nonneg _))
          _ = L₂ * |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| := one_mul _
      have hint2 : Integrable (fun ω ↦ L₂ * |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P|) P :=
        ((integrable_condExp.sub (integrable_const _)).abs).const_mul L₂
      refine (integral_mono_ae hsub_int.abs hint2 h_ae).trans_eq ?_
      exact integral_const_mul L₂ _
    have htau_bound : (∫⁻ ω, ENNReal.ofReal |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| ∂P) ≤
        (v : ℝ≥0∞) * tauCoeff Z P r := by
      have hid_meas : @Measurable Ω Ω mΩ (mVFn i₀ ⊓ mΩ) id :=
        (@measurable_id Ω (mVFn i₀ ⊓ mΩ)).mono inf_le_right le_rfl
      have hce_cond : P[Y₂ | mVFn i₀] =ᵐ[P] fun ω ↦
          ∫ x, h₂ x ∂(@ProbabilityTheory.condDistrib Ω Ω (Fin v → E) inferInstance inferInstance
            inferInstance mΩ (mVFn i₀ ⊓ mΩ) U id P inferInstance ω) := by
        have h := ProbabilityTheory.condExp_ae_eq_integral_condDistrib hid_meas
          hU_meas.aemeasurable hh₂_cont.stronglyMeasurable hY₂_int
        have hce_id : (mVFn i₀ ⊓ mΩ).comap id = mVFn i₀ := by
          rw [MeasurableSpace.comap_id, inf_of_le_left hmV_le]
        rw [hce_id] at h
        exact h
      have hint_map : ∫ ω', Y₂ ω' ∂P =
          ∫ x, h₂ x ∂(@Measure.map Ω (Fin v → E) mΩ inferInstance U P) :=
        (integral_map hU_meas.aemeasurable hh₂_cont.measurable.aestronglyMeasurable).symm
      have hpair : (∫⁻ ω, ENNReal.ofReal |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| ∂P) ≤
          tauPairCoeff (mVFn i₀) U P := by
        rw [tauPairCoeff_def]
        refine lintegral_mono_ae ?_
        filter_upwards [hce_cond] with ω hω
        rw [hω, hint_map]
        exact le_iSup (fun (h : {h : (Fin v → E) → ℝ // InLambdaOne E h}) ↦
          ENNReal.ofReal |(∫ x, h.1 x ∂(@ProbabilityTheory.condDistrib Ω Ω (Fin v → E)
            inferInstance inferInstance inferInstance mΩ (mVFn i₀ ⊓ mΩ) U id P inferInstance ω)) -
            ∫ x, h.1 x ∂(@Measure.map Ω (Fin v → E) mΩ inferInstance U P)|) ⟨h₂, hh₂⟩
      have htau_ge : (v : ℝ≥0∞)⁻¹ * tauPairCoeff (mVFn i₀) U P ≤ tauCoeff Z P r := by
        rw [tauCoeff_def]
        exact le_iSup₂_of_le v hv (le_iSup₂_of_le i₀ t
          (le_iSup₂_of_le ht (hst ⟨u - 1, Nat.sub_lt hu zero_lt_one⟩ ⟨0, hv⟩) le_rfl))
      have hv_pos : (v : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv_top : (v : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top v
      calc ∫⁻ ω, ENNReal.ofReal |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| ∂P
          ≤ tauPairCoeff (mVFn i₀) U P := hpair
        _ = (v : ℝ≥0∞) * ((v : ℝ≥0∞)⁻¹ * tauPairCoeff (mVFn i₀) U P) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hv_pos hv_top, one_mul]
        _ ≤ (v : ℝ≥0∞) * tauCoeff Z P r := mul_le_mul_of_nonneg_left htau_ge (by simp)
    have hint_toReal : ∫ ω, |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| ∂P ≤
        (v : ℝ) * (tauCoeff Z P r).toReal := by
      have hint_abs : Integrable (fun ω ↦ |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P|) P :=
        (integrable_condExp.sub (integrable_const _)).abs
      have heq := ofReal_integral_eq_lintegral_ofReal hint_abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
      have hmono := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top v) htau) (heq ▸ htau_bound)
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
        ENNReal.toReal_mul, show ((v : ℝ≥0∞).toReal) = (v : ℝ) by simp] at hmono
    calc |cov[X, Y; P]|
        ≤ L₂ * ∫ ω, |P[Y₂ | mVFn i₀] ω - ∫ ω', Y₂ ω' ∂P| ∂P := hcov_le
      _ ≤ L₂ * ((v : ℝ) * (tauCoeff Z P r).toReal) :=
          mul_le_mul_of_nonneg_left hint_toReal hL₂_pos.le
      _ = (v : ℝ) * L₂ * (tauCoeff Z P r).toReal := by ring

/-- Comparison $\theta(r) \le \tau(r)$ under stationarity and $L^1$ at time `0` (`L713`,
`L719`, `L731`): for `u, v ≥ 1` and `g₁, g₂ ∈ Λ₁(E)` with `‖g₁‖_∞ ≤ 1`,
`|cov[g₁ ∘ Z_s, g₂ ∘ Z_t; P]| ≤ v * l1TupleLip g₂ * (tauCoeff Z P r).toReal`. -/
theorem tau_ge_theta_of_bdd_one {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [StandardBorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℤ → Ω → E} (hZ_stat : IsTwoSidedStationary Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z 0 ω‖) P)
    {u v r : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {g₁ : (Fin u → E) → ℝ} {g₂ : (Fin v → E) → ℝ}
    (hg₁ : InLambdaOne E g₁) (hg₁_bdd : ∀ x, |g₁ x| ≤ 1) (hg₂ : InLambdaOne E g₂)
    {s : Fin u → ℤ} {t : Fin v → ℤ} (hs : Monotone s) (ht : StrictMono t)
    (hst : ∀ i j, s i + (r : ℤ) ≤ t j) :
    |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| ≤
      (v : ℝ) * l1TupleLip g₂ * (tauCoeff Z P r).toReal := by
  rcases uniform_L1_of_stationary hZ_stat hZ_int with ⟨hZ, hZ_int_all, hZ_bdd⟩
  exact tau_ge_theta_of_bdd_one_of_uniform_L1 hZ hZ_int_all hZ_bdd hu hv hg₁ hg₁_bdd hg₂ hs ht hst

/-- Weakened $\theta(r) \le v^2 \mathrm{Lip}(g_2) \tau(r)$ bound when `t` is merely `Monotone`
(by compressing `t` onto its distinct sorted image). -/
theorem tau_ge_theta_of_monotone_sq {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [StandardBorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℤ → Ω → E} (hZ_stat : IsTwoSidedStationary Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z 0 ω‖) P)
    {u v r : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {g₁ : (Fin u → E) → ℝ} {g₂ : (Fin v → E) → ℝ}
    (hg₁ : InLambdaOne E g₁) (hg₁_bdd : ∀ x, |g₁ x| ≤ 1) (hg₂ : InLambdaOne E g₂)
    {s : Fin u → ℤ} {t : Fin v → ℤ} (hs : Monotone s) (_ht : Monotone t)
    (hst : ∀ i j, s i + (r : ℤ) ≤ t j) :
    |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂ (fun j ↦ Z (t j) ω); P]| ≤
      (v : ℝ) ^ 2 * l1TupleLip g₂ * (tauCoeff Z P r).toReal := by
  classical
  let S : Finset ℤ := Finset.univ.image t
  let v' : ℕ := S.card
  have hv'_pos : 1 ≤ v' :=
    Finset.card_pos.mpr ⟨t ⟨0, hv⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hv'_le : v' ≤ v := (Finset.card_image_le).trans_eq (Finset.card_fin v)
  let emb : Fin v' ≃o S := S.orderIsoOfFin rfl
  let t' : Fin v' → ℤ := fun k ↦ (emb k).1
  have ht' : StrictMono t' := fun a b hab ↦ Subtype.coe_lt_coe.mpr (emb.strictMono hab)
  let φ : Fin v → Fin v' := fun j ↦
    emb.symm ⟨t j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hφ : ∀ j, t' (φ j) = t j := fun j ↦ by
    dsimp only [t', φ]
    exact congrArg Subtype.val (emb.apply_symm_apply _)
  have hst' : ∀ i k, s i + (r : ℤ) ≤ t' k := fun i k ↦ by
    have hk : t' k ∈ S := (emb k).2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
    rw [← hj]
    exact hst i j
  let g₂' : (Fin v' → E) → ℝ := fun y ↦ (v : ℝ)⁻¹ * g₂ (fun j ↦ y (φ j))
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hg₂'_Lip : ∀ y y' : Fin v' → E,
      |g₂' y - g₂' y'| ≤ l1TupleLip g₂ * l1TupleDist y y' := by
    intro y y'
    rw [show g₂' y - g₂' y' = (v : ℝ)⁻¹ * (g₂ (fun j ↦ y (φ j)) - g₂ (fun j ↦ y' (φ j))) by ring,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]
    have hcomp : |g₂ (fun j ↦ y (φ j)) - g₂ (fun j ↦ y' (φ j))| ≤
        l1TupleLip g₂ * ((v : ℝ) * l1TupleDist y y') := by
      refine (l1TupleLip_pos_le hg₂).trans (mul_le_mul_of_nonneg_left ?_ (l1TupleLip_nonneg g₂))
      rw [l1TupleDist_def]
      calc ∑ j : Fin v, ‖y (φ j) - y' (φ j)‖
          ≤ ∑ _j : Fin v, l1TupleDist y y' := Finset.sum_le_sum fun j _ ↦ by
            rw [l1TupleDist_def]
            exact Finset.single_le_sum (f := fun k ↦ ‖y k - y' k‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ (φ j))
        _ = (v : ℝ) * l1TupleDist y y' := by simp [nsmul_eq_mul]
    calc (v : ℝ)⁻¹ * |g₂ (fun j ↦ y (φ j)) - g₂ (fun j ↦ y' (φ j))|
        ≤ (v : ℝ)⁻¹ * (l1TupleLip g₂ * ((v : ℝ) * l1TupleDist y y')) :=
          mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hv_pos.le)
      _ = l1TupleLip g₂ * l1TupleDist y y' := by
          rw [mul_left_comm, ← mul_assoc (v : ℝ)⁻¹, inv_mul_cancel₀ hv_pos.ne', one_mul]
  have hg₂' : InLambdaOne E g₂' := by
    rw [inLambdaOne_iff]
    obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
    refine ⟨⟨(v : ℝ)⁻¹ * B₂, fun y ↦ ?_⟩, fun y y' ↦ ?_⟩
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      exact mul_le_mul_of_nonneg_left (hB₂ _) (inv_nonneg.mpr hv_pos.le)
    · exact (hg₂'_Lip y y').trans
        ((mul_le_mul_of_nonneg_right (l1TupleLip_le_one_of_inLambdaOne hg₂)
          (l1TupleDist_nonneg y y')).trans_eq (one_mul _))
  have hLip_le : l1TupleLip g₂' ≤ l1TupleLip g₂ := by
    rw [l1TupleLip_def, l1TupleLipAlpha_def]
    refine Real.sSup_le ?_ (l1TupleLip_nonneg g₂)
    rintro a ⟨y, y', hyy', rfl⟩
    rw [Real.norm_eq_abs, Real.rpow_one]
    exact (div_le_iff₀ (l1TupleDist_pos_iff.mpr hyy')).mpr (hg₂'_Lip y y')
  have hY_eq : (fun ω ↦ g₂ (fun j ↦ Z (t j) ω)) =
      fun ω ↦ (v : ℝ) * g₂' (fun k ↦ Z (t' k) ω) := by
    ext ω; dsimp only [g₂']; simp_rw [hφ]
    exact (mul_inv_cancel_left₀ hv_pos.ne' _).symm
  rw [hY_eq, ProbabilityTheory.covariance_const_mul_right, abs_mul, abs_of_nonneg hv_pos.le]
  have hcore := tau_ge_theta_of_bdd_one hZ_stat hZ_int hu hv'_pos hg₁ hg₁_bdd hg₂' hs ht' hst'
  calc (v : ℝ) * |cov[fun ω ↦ g₁ (fun i ↦ Z (s i) ω), fun ω ↦ g₂' (fun k ↦ Z (t' k) ω); P]|
      ≤ (v : ℝ) * ((v' : ℝ) * l1TupleLip g₂' * (tauCoeff Z P r).toReal) :=
        mul_le_mul_of_nonneg_left hcore hv_pos.le
    _ ≤ (v : ℝ) * ((v : ℝ) * l1TupleLip g₂ * (tauCoeff Z P r).toReal) := by
        gcongr
        exact l1TupleLip_nonneg _
    _ = (v : ℝ) ^ 2 * l1TupleLip g₂ * (tauCoeff Z P r).toReal := by ring

/-- Bounded causal expansion from bounded innovations (`L821--828`). -/
theorem bounded_causal_expansion_of_bounded_innovations {Ω EU EV : Type*}
    [NormedAddCommGroup EU] [NormedAddCommGroup EV]
    {V : ℤ → Ω → EV} {U : ℤ → Ω → EU} {Htilde : (ℕ → EU) → EV} {α : ℕ → ℝ} {b : ℝ}
    (hV : ∀ t ω, V t ω = Htilde (fun k ↦ U (t - (k : ℤ)) ω))
    (hα_nn : ∀ k, 0 ≤ α k) (hα_sum : Summable α)
    (hLip : ∀ u u' : ℕ → EU, ENNReal.ofReal ‖Htilde u - Htilde u'‖ ≤
      ∑' k : ℕ, ENNReal.ofReal (α k * ‖u k - u' k‖))
    (hb : ∀ t ω, ‖U t ω‖ ≤ b) (t : ℤ) (ω : Ω) :
    ‖V t ω‖ ≤ ‖Htilde 0‖ + b * ∑' k : ℕ, α k := by
  have hb_nn : 0 ≤ b := (norm_nonneg (U t ω)).trans (hb t ω)
  have hbound : ∑' k : ℕ, ENNReal.ofReal (α k * ‖U (t - (k : ℤ)) ω - 0‖) ≤
      ENNReal.ofReal (b * ∑' k : ℕ, α k) := by
    have h1 : ∀ k, ENNReal.ofReal (α k * ‖U (t - (k : ℤ)) ω - 0‖) ≤
        ENNReal.ofReal (α k * b) := fun k ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (by simpa using hb (t - (k : ℤ)) ω) (hα_nn k))
    refine (tsum_le_tsum h1).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hα_nn k) hb_nn)
      (hα_sum.mul_right b), tsum_mul_right, mul_comm]
  have hnorm : ‖Htilde (fun k ↦ U (t - (k : ℤ)) ω) - Htilde 0‖ ≤ b * ∑' k : ℕ, α k :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb_nn (tsum_nonneg hα_nn))).mp
      ((hLip _ 0).trans hbound)
  rw [hV t ω]
  exact (norm_le_norm_add_norm_sub' _ (Htilde 0)).trans (by linarith)

/-- `(A1)` and `(A2)` on the bounded range implied by
`bounded_causal_expansion_of_bounded_innovations` for Lipschitz predictors (`L828--830`). -/
theorem bounded_causal_expansion_sat_A1_A2 {EX EY : Type*} [PseudoMetricSpace EX]
    [NormedAddCommGroup EY] {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {KH B_Y : ℝ}
    (hKH : 0 < KH) (hB : 0 < B_Y) (h𝒴 : ∀ y ∈ 𝒴, ‖y‖ ≤ B_Y)
    (hHY : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴) (hLipH : ∀ h ∈ H, LipschitzWith KH.toNNReal h) :
    AssumptionA1 𝒳 𝒴 H KH ∧
      AssumptionA2 𝒳 𝒴 H (fun y₁ y₂ ↦ ‖y₁ - y₂‖) 1 (2 * B_Y) ∧
      AssumptionA2 𝒳 𝒴 H (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (4 * B_Y) (4 * B_Y ^ 2) := by
  refine ⟨assumptionA1_iff.mpr ⟨hKH, hHY, hLipH, ⟨B_Y, fun h hh ↦ ?_⟩⟩,
    exampl_loss_abs_satA2 h𝒴 hHY, exampl_loss_sq_satA2_repaired hB h𝒴 hHY⟩
  exact BoundedContinuousFunction.norm_le hB.le |>.mpr fun x ↦ h𝒴 (h x) (hHY h hh x)

/-- Geometric $\mathcal{AC}$-$X$ rate bound (`L842`): if `0 < α < 1`, `0 < a < 1`, and
`0 ≤ αk k ≤ c * a^k` for `k ≥ 1`, then the infimum over `ι ∈ [1, j]` decays like
`C * exp(-√(Real.log α * Real.log a) * √j)`. -/
theorem acx_geometric_rate_bound {α a c : ℝ} {αk : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 ≤ c)
    (hαk_nn : ∀ k, 0 ≤ αk k) (hαk_le : ∀ k ≥ 1, αk k ≤ c * a ^ k) :
    ∃ C > 0, ∀ j : ℕ, 1 ≤ j →
      (∃ ι ∈ Set.Icc 1 j, α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * Real.exp (-√(Real.log α * Real.log a) * √(j : ℝ))) ∧
      sInf ((fun ι : ℕ ↦ α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k)) '' Set.Icc 1 j) ≤
        C * Real.exp (-√(Real.log α * Real.log a) * √(j : ℝ)) := by
  let A := -Real.log α
  let B := -Real.log a
  have hA : 0 < A := neg_pos.mpr (Real.log_neg hα0 hα1)
  have hB : 0 < B := neg_pos.mpr (Real.log_neg ha0 ha1)
  let κ := √(Real.log α * Real.log a)
  have hκ_eq : κ = √(A * B) := by dsimp [κ, A, B]; ring_nf
  have hκ : 0 < κ := by rw [hκ_eq]; exact Real.sqrt_pos.mpr (mul_pos hA hB)
  let N : ℕ := Nat.ceil (max (B / A) (A / B)) + 1
  let C₀ : ℝ := 1 + c / (1 - a)
  have hC₀ : 0 < C₀ := by positivity
  let C : ℝ := C₀ * Real.exp (κ * √(N : ℝ))
  have hC : 0 < C := by positivity
  have hexpN : 1 ≤ Real.exp (κ * √(N : ℝ)) := Real.one_le_exp (by positivity)
  have htsum_bound : ∀ ι : ℕ,
      ∑' k : ℕ, αk (ι + 1 + k) ≤ (c / (1 - a)) * a ^ (ι + 1) := by
    intro ι
    have hsum_a : Summable (fun k : ℕ ↦ c * a ^ (ι + 1 + k)) := by
      simp_rw [pow_add]
      exact ((summable_geometric_of_lt_one ha0.le ha1).mul_left _).mul_left _
    have hsum_αk : Summable (fun k : ℕ ↦ αk (ι + 1 + k)) :=
      Summable.of_nonneg_of_le (fun k ↦ hαk_nn _)
        (fun k ↦ hαk_le (ι + 1 + k) (by omega)) hsum_a
    have htsum_le : ∑' k : ℕ, αk (ι + 1 + k) ≤ ∑' k : ℕ, c * a ^ (ι + 1 + k) :=
      hsum_αk.tsum_le_tsum (fun k ↦ hαk_le (ι + 1 + k) (by omega)) hsum_a
    have hgeom : ∑' k : ℕ, c * a ^ (ι + 1 + k) = (c / (1 - a)) * a ^ (ι + 1) := by
      have heq : (fun k : ℕ ↦ c * a ^ (ι + 1 + k)) = fun k ↦ (c * a ^ (ι + 1)) * a ^ k := by
        ext k; rw [pow_add, mul_assoc]
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one ha0.le ha1, div_eq_mul_inv]
      ring
    exact htsum_le.trans hgeom.le
  refine ⟨C, hC, fun j hj ↦ ?_⟩
  have hcsInf_le : ∀ ι ∈ Set.Icc 1 j,
      α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k) ≤ C * Real.exp (-κ * √(j : ℝ)) →
      (∃ ι ∈ Set.Icc 1 j, α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * Real.exp (-κ * √(j : ℝ))) ∧
      sInf ((fun ι : ℕ ↦ α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k)) '' Set.Icc 1 j) ≤
        C * Real.exp (-κ * √(j : ℝ)) := by
    intro ι hι hle_ι
    refine ⟨⟨ι, hι, hle_ι⟩, ?_⟩
    refine (csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hι)).trans hle_ι
    rintro _ ⟨ι', _, rfl⟩
    exact add_nonneg (Real.rpow_nonneg hα0.le _) (tsum_nonneg fun k ↦ hαk_nn _)
  by_cases hjN : j < N
  · have hι_mem : (1 : ℕ) ∈ Set.Icc 1 j := ⟨le_rfl, hj⟩
    have hterm1 : α ^ ((j : ℝ) / (1 : ℕ)) ≤ 1 := by
      rw [Nat.cast_one, div_one]
      exact Real.rpow_le_one hα0.le hα1.le (Nat.cast_nonneg _)
    have hterm2 : ∑' k : ℕ, αk (1 + 1 + k) ≤ c / (1 - a) := by
      have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0.le ha1.le
      calc ∑' k : ℕ, αk (1 + 1 + k)
          ≤ (c / (1 - a)) * a ^ (1 + 1) := htsum_bound 1
        _ ≤ (c / (1 - a)) * 1 := mul_le_mul_of_nonneg_left ha2 (by positivity)
        _ = c / (1 - a) := mul_one _
    have hsqrt_le : √(j : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hjN.le)
    have hC₀_le : C₀ ≤ C * Real.exp (-κ * √(j : ℝ)) := by
      have h1 : 1 ≤ Real.exp (κ * √(N : ℝ) - κ * √(j : ℝ)) :=
        Real.one_le_exp (by nlinarith [hκ])
      calc C₀ = C₀ * 1 := (mul_one _).symm
        _ ≤ C₀ * Real.exp (κ * √(N : ℝ) - κ * √(j : ℝ)) := mul_le_mul_of_nonneg_left h1 hC₀.le
        _ = C * Real.exp (-κ * √(j : ℝ)) := by
            dsimp [C]; rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    exact hcsInf_le 1 hι_mem ((add_le_add hterm1 hterm2).trans hC₀_le)
  · have hNj : N ≤ j := Nat.le_of_not_lt hjN
    have hceil_j : (Nat.ceil (max (B / A) (A / B)) : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (show Nat.ceil (max (B / A) (A / B)) ≤ j by omega)
    have hBA : B / A ≤ (j : ℝ) :=
      (le_max_left (B / A) (A / B)).trans ((Nat.le_ceil _).trans hceil_j)
    have hAB : A / B ≤ (j : ℝ) :=
      (le_max_right (B / A) (A / B)).trans ((Nat.le_ceil _).trans hceil_j)
    let ι : ℕ := Nat.floor √(A * (j : ℝ) / B)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have h_ge1 : 1 ≤ A * (j : ℝ) / B := by
      rw [one_le_div hB]; rw [div_le_iff₀ hA] at hBA; linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ √(A * (j : ℝ) / B) := by
      simpa using Real.sqrt_le_sqrt h_ge1
    have h_le_j2 : A * (j : ℝ) / B ≤ (j : ℝ) * (j : ℝ) := by
      rw [div_le_iff₀ hB] at hAB
      rw [div_le_iff₀ hB]
      nlinarith [hj_pos]
    have hsqrt_le_j : √(A * (j : ℝ) / B) ≤ (j : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨hj_pos.le, by simpa [sq] using h_le_j2⟩
    have hι1 : 1 ≤ ι := Nat.le_floor (by exact_mod_cast hsqrt_ge1)
    have hιj : ι ≤ j := by
      exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg _)).trans hsqrt_le_j
    have hι_mem : ι ∈ Set.Icc 1 j := ⟨hι1, hιj⟩
    have hι_pos : (0 : ℝ) < (ι : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hι1)
    have h_prod_id : κ * √(j : ℝ) * √(A * (j : ℝ) / B) = A * (j : ℝ) := by
      rw [hκ_eq, ← Real.sqrt_mul (mul_pos hA hB).le, ← Real.sqrt_mul (by positivity)]
      have hsq : A * B * (j : ℝ) * (A * (j : ℝ) / B) = (A * (j : ℝ)) ^ 2 := by
        field_simp [hB.ne']
      rw [hsq, Real.sqrt_sq (by positivity)]
    have h_prod_B : κ * √(j : ℝ) = B * √(A * (j : ℝ) / B) := by
      rw [hκ_eq, ← Real.sqrt_mul (mul_pos hA hB).le]
      have hB_sq : B * √(A * (j : ℝ) / B) = √(B ^ 2 * (A * (j : ℝ) / B)) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]
      rw [hB_sq]
      congr 1
      field_simp [hB.ne']
    have hterm1 : α ^ ((j : ℝ) / (ι : ℝ)) ≤ Real.exp (-κ * √(j : ℝ)) := by
      rw [Real.rpow_def_of_pos hα0]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : κ * √(j : ℝ) ≤ A * ((j : ℝ) / (ι : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hι_pos]
        calc κ * √(j : ℝ) * (ι : ℝ)
            ≤ κ * √(j : ℝ) * √(A * (j : ℝ) / B) :=
              mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by positivity)
          _ = A * (j : ℝ) := h_prod_id
      rw [show Real.log α = -A by dsimp [A]; ring]
      linarith
    have hterm2 : ∑' k : ℕ, αk (ι + 1 + k) ≤ (c / (1 - a)) * Real.exp (-κ * √(j : ℝ)) := by
      have hapow : a ^ (ι + 1) ≤ Real.exp (-κ * √(j : ℝ)) := by
        rw [← Real.rpow_natCast a (ι + 1), Real.rpow_def_of_pos ha0]
        refine Real.exp_le_exp.mpr ?_
        have hlt : √(A * (j : ℝ) / B) ≤ ((ι + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one _).le
        have hB_mul : κ * √(j : ℝ) ≤ B * ((ι + 1 : ℕ) : ℝ) := by
          rw [h_prod_B]
          exact mul_le_mul_of_nonneg_left hlt hB.le
        rw [show Real.log a = -B by dsimp [B]; ring]
        linarith
      exact (htsum_bound ι).trans (mul_le_mul_of_nonneg_left hapow (by positivity))
    have hle_ι : α ^ ((j : ℝ) / (ι : ℝ)) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * Real.exp (-κ * √(j : ℝ)) := by
      have h1 : α ^ ((j : ℝ) / (ι : ℝ)) + ∑' k : ℕ, αk (ι + 1 + k) ≤
          C₀ * Real.exp (-κ * √(j : ℝ)) := by
        dsimp [C₀]; linarith
      have h2 : C₀ ≤ C := by dsimp [C]; exact le_mul_of_one_le_right hC₀.le hexpN
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    exact hcsInf_le ι hι_mem hle_ι

/-- Moment-sum condition `\label{cond_under_WD}` with `μ = 2` and `O(j^{-2})` decay derived from
an `exp(-κ * √j)` tail (`L844`). -/
theorem cond_under_WD_mu_two_of_exp_sqrt {ε : ℕ → ℝ} {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hε_nn : ∀ j, 0 ≤ ε j)
    (hε_le : ∀ j, ε j ≤ C * Real.exp (-κ * √(j : ℝ))) :
    (∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      ∀ k : ℕ, Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k * ε j) ∧
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ k * ε j ≤ L₁ * L₂ ^ k * ((k.factorial : ℝ) ^ (2 : ℝ))) ∧
      ∃ C', ∀ j ≥ 1, ε j ≤ C' * (j : ℝ) ^ (-2 : ℝ) := by
  have hexp_inv : ∀ (m : ℕ) {x : ℝ}, 0 < x → Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
    intro m x hx
    have hpow := Real.pow_div_factorial_le_exp x hx.le m
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx m)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hpow
    simpa [one_mul, mul_comm] using hpow
  have hfact_2k : ∀ k : ℕ, ((2 * k).factorial : ℝ) ≤ 4 ^ k * (k.factorial : ℝ) ^ 2 := by
    intro k
    have hch : Nat.choose (2 * k) k ≤ 4 ^ k := by
      have h1 : Nat.choose (2 * k) k ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose, show 2 ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num] at h1
      exact h1
    have hmul := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at hmul
    have hreal : ((2 * k).factorial : ℝ) =
        (Nat.choose (2 * k) k : ℝ) * ((k.factorial : ℝ) ^ 2) := by
      exact_mod_cast hmul.symm.trans (by ring)
    rw [hreal]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (sq_nonneg _)
  have hfact_2k4 : ∀ k : ℕ, ((2 * k + 4).factorial : ℝ) ≤
      256 * 64 ^ k * (k.factorial : ℝ) ^ 2 := by
    intro k
    have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have hlin : (2 * k + 4 : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      have : (2 * k + 4 : ℕ) ≤ 4 * 2 ^ k := by omega
      exact_mod_cast this
    have hstep : ((2 * k + 4).factorial : ℝ) ≤
        ((2 * k + 4 : ℝ) ^ 4) * ((2 * k).factorial : ℝ) := by
      have hn : (2 * k + 4).factorial =
          (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        simp only [Nat.factorial_succ]; ring
      have hnat : (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) ≤ (2 * k + 4) ^ 4 := by
        calc (2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)
            ≤ (2 * k + 4) * (2 * k + 4) * (2 * k + 4) * (2 * k + 4) := by gcongr <;> omega
          _ = (2 * k + 4) ^ 4 := by ring
      rw [show ((2 * k + 4).factorial : ℝ) =
          ((2 * k + 4) * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) : ℕ) * ((2 * k).factorial : ℝ) by
        exact_mod_cast hn]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (Nat.cast_nonneg _)
    calc ((2 * k + 4).factorial : ℝ)
        ≤ ((2 * k + 4 : ℝ) ^ 4) * ((2 * k).factorial : ℝ) := hstep
      _ ≤ (4 * (2 : ℝ) ^ k) ^ 4 * (4 ^ k * (k.factorial : ℝ) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hlin 4) (hfact_2k k)
            (Nat.cast_nonneg _) (by positivity)
      _ = 256 * 64 ^ k * (k.factorial : ℝ) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul, show ((2 : ℝ) ^ 4) ^ k = (16 : ℝ) ^ k by
            norm_num]
          calc (4 : ℝ) ^ 4 * 16 ^ k * (4 ^ k * (k.factorial : ℝ) ^ 2)
              = (4 : ℝ) ^ 4 * (16 ^ k * 4 ^ k) * (k.factorial : ℝ) ^ 2 := by ring
            _ = 256 * 64 ^ k * (k.factorial : ℝ) ^ 2 := by
                rw [← mul_pow]; norm_num
  let S₂ : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hsum_inv2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr one_lt_two).comp_injective
      (fun a b (hab : a + 1 = b + 1) ↦ Nat.succ.inj hab)
    simpa only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two,
      inv_eq_one_div] using h
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let L₁ : ℝ := C * (1 + 256 * S₂ / κ ^ 4)
  let L₂ : ℝ := max 1 (128 / κ ^ 2)
  have hL₁_nn : 0 ≤ L₁ := by positivity
  have hL₂_nn : 0 ≤ L₂ := by positivity
  refine ⟨⟨L₁, L₂, hL₁_nn, hL₂_nn, fun k ↦ ?_⟩, C * 24 / κ ^ 4, fun j hj ↦ ?_⟩
  · have hterm_j : ∀ j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) ^ k * ε (j + 1) ≤
        C * (256 / κ ^ 4) * (128 / κ ^ 2) ^ k * (k.factorial : ℝ) ^ 2 *
          ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      intro j
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
      have hsqrt_pos : 0 < κ * √((j + 1 : ℕ) : ℝ) := mul_pos hκ (Real.sqrt_pos.mpr hj1_pos)
      have hj2_le : ((j + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hexp := hexp_inv (2 * k + 4) hsqrt_pos
      have hpow_sqrt : (κ * √((j + 1 : ℕ) : ℝ)) ^ (2 * k + 4) =
          κ ^ (2 * k + 4) * ((j + 1 : ℕ) : ℝ) ^ (k + 2) := by
        rw [mul_pow, show 2 * k + 4 = 2 * (k + 2) by ring, pow_mul,
          pow_mul (√((j + 1 : ℕ) : ℝ)) 2, Real.sq_sqrt hj1_pos.le]
      rw [hpow_sqrt, ← neg_mul] at hexp
      have hj_pow : ((j + 1 : ℕ) : ℝ) ^ k / ((j + 1 : ℕ) : ℝ) ^ (k + 2) =
          ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hj1_pos.le, Real.rpow_two, pow_add, div_mul_cancel_left₀
          (pow_ne_zero k hj1_pos.ne')]
      calc ((j + 1 + 1 : ℕ) : ℝ) ^ k * ε (j + 1)
          ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ k * (C * Real.exp (-κ * √((j + 1 : ℕ) : ℝ))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hj2_le k) (hε_le (j + 1))
              (hε_nn _) (by positivity)
        _ ≤ (2 ^ k * ((j + 1 : ℕ) : ℝ) ^ k) *
              (C * (((2 * k + 4).factorial : ℝ) /
                (κ ^ (2 * k + 4) * ((j + 1 : ℕ) : ℝ) ^ (k + 2)))) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) (by positivity)
        _ = C * (((2 * k + 4).factorial : ℝ) * 2 ^ k / κ ^ (2 * k + 4)) *
              (((j + 1 : ℕ) : ℝ) ^ k / ((j + 1 : ℕ) : ℝ) ^ (k + 2)) := by ring
        _ = C * (((2 * k + 4).factorial : ℝ) * 2 ^ k / κ ^ (2 * k + 4)) *
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by rw [hj_pow]
        _ ≤ C * ((256 * 64 ^ k * (k.factorial : ℝ) ^ 2) * 2 ^ k / κ ^ (2 * k + 4)) *
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC)
              (Real.rpow_nonneg hj1_pos.le _)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hfact_2k4 k) (by positivity)) (by positivity)
        _ = C * (256 / κ ^ 4) * (128 / κ ^ 2) ^ k * (k.factorial : ℝ) ^ 2 *
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            rw [div_pow, pow_add, show κ ^ (2 * k) = (κ ^ 2) ^ k by rw [pow_mul],
              show (128 : ℝ) ^ k = (64 * 2) ^ k by norm_num, mul_pow]
            ring
    have hsum_shift : Summable (fun j : ℕ ↦ ((j + 1 + 1 : ℕ) : ℝ) ^ k * ε (j + 1)) :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (hε_nn _)) hterm_j
        (hsum_inv2.mul_left _)
    have hsum : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k * ε j) :=
      (summable_nat_add_iff 1).mp hsum_shift
    refine ⟨hsum, ?_⟩
    rw [hsum.tsum_eq_zero_add]
    have h0 : ((0 + 1 : ℕ) : ℝ) ^ k * ε 0 ≤ C * L₂ ^ k * (k.factorial : ℝ) ^ 2 := by
      have hL2_pow : 1 ≤ L₂ ^ k := one_le_pow₀ (le_max_left 1 _)
      have hk_fac : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
        exact_mod_cast one_le_pow₀ (Nat.factorial_pos k)
      calc ((0 + 1 : ℕ) : ℝ) ^ k * ε 0 = ε 0 := by simp
        _ ≤ C * Real.exp (-κ * √((0 : ℕ) : ℝ)) := hε_le 0
        _ = C := by simp
        _ ≤ C * (L₂ ^ k * (k.factorial : ℝ) ^ 2) :=
            le_mul_of_one_le_right hC (by nlinarith [hL2_pow, hk_fac])
        _ = C * L₂ ^ k * (k.factorial : ℝ) ^ 2 := by ring
    have htail : ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) ^ k * ε (j + 1) ≤
        C * (256 * S₂ / κ ^ 4) * L₂ ^ k * (k.factorial : ℝ) ^ 2 := by
      calc ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) ^ k * ε (j + 1)
          ≤ ∑' j : ℕ, (C * (256 / κ ^ 4) * (128 / κ ^ 2) ^ k * (k.factorial : ℝ) ^ 2 *
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
            hsum_shift.tsum_le_tsum hterm_j (hsum_inv2.mul_left _)
        _ = C * (256 * S₂ / κ ^ 4) * (128 / κ ^ 2) ^ k * (k.factorial : ℝ) ^ 2 := by
            rw [tsum_mul_left]; dsimp [S₂]; ring
        _ ≤ C * (256 * S₂ / κ ^ 4) * L₂ ^ k * (k.factorial : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k) (by positivity))
              (sq_nonneg _)
    calc ((0 + 1 : ℕ) : ℝ) ^ k * ε 0 + ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) ^ k * ε (j + 1)
        ≤ C * L₂ ^ k * (k.factorial : ℝ) ^ 2 +
            C * (256 * S₂ / κ ^ 4) * L₂ ^ k * (k.factorial : ℝ) ^ 2 := add_le_add h0 htail
      _ = L₁ * L₂ ^ k * ((k.factorial : ℝ) ^ (2 : ℝ)) := by
          rw [Real.rpow_two]; dsimp [L₁]; ring
  · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hexp := hexp_inv 4 (mul_pos hκ (Real.sqrt_pos.mpr hj_pos))
    have h4 : (κ * √(j : ℝ)) ^ 4 = κ ^ 4 * (j : ℝ) ^ 2 := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul (√(j : ℝ)) 2,
        Real.sq_sqrt hj_pos.le]
    rw [h4, show (Nat.factorial 4 : ℝ) = 24 by norm_num, ← neg_mul] at hexp
    calc ε j ≤ C * Real.exp (-κ * √(j : ℝ)) := hε_le j
      _ ≤ C * (24 / (κ ^ 4 * (j : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hexp hC
      _ = (C * 24 / κ ^ 4) * (j : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hj_pos.le, Real.rpow_two]; ring

private lemma tsum_rpow_neg_le_of_gt_one {γ : ℝ} (hγ : 1 < γ) (m : ℕ) (hm : 1 ≤ m) :
    ∑' k : ℕ, ((m + 1 + k : ℕ) : ℝ) ^ (-γ) ≤ (γ - 1)⁻¹ * (m : ℝ) ^ (-(γ - 1)) := by
  have hstep : ∀ x : ℝ, 0 < x →
      (x + 1) ^ (-γ) ≤ (γ - 1)⁻¹ * (x ^ (-(γ - 1)) - (x + 1) ^ (-(γ - 1))) := by
    intro x hx
    let f : ℝ → ℝ := fun t ↦ t ^ (-(γ - 1))
    have hcont : ContinuousOn f (Set.Icc x (x + 1)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_
      linarith [ht.1]
    have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt f (-(γ - 1) * t ^ (-γ)) t := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hx ht.1
      have hd := Real.hasDerivAt_rpow_const (p := -(γ - 1)) (Or.inl ht_pos.ne')
      rw [show -(γ - 1) - 1 = -γ by ring] at hd
      exact hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ (by linarith) hcont hderiv
    have hc_pos : 0 < c := lt_trans hx hc.1
    have hmono : (x + 1) ^ (-γ) ≤ c ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hsub : f x - f (x + 1) = (γ - 1) * c ^ (-γ) := by
      have : (f (x + 1) - f x) / (x + 1 - x) = -(γ - 1) * c ^ (-γ) := hslope.symm
      simp only [add_sub_cancel_left, div_one] at this
      linarith
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    calc (x + 1) ^ (-γ) ≤ c ^ (-γ) := hmono
      _ = (γ - 1)⁻¹ * (f x - f (x + 1)) := by
          rw [hsub]; field_simp [hγ1.ne']
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((m + 1 + k : ℕ) : ℝ) ^ (-γ) ≤
      (γ - 1)⁻¹ * (m : ℝ) ^ (-(γ - 1)) := by
    intro N
    have hle : ∑ k ∈ Finset.range N, ((m + 1 + k : ℕ) : ℝ) ^ (-γ) ≤
        ∑ k ∈ Finset.range N, (γ - 1)⁻¹ *
          ((((m + k : ℕ) : ℝ) ^ (-(γ - 1))) - (((m + (k + 1) : ℕ) : ℝ) ^ (-(γ - 1)))) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hx : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
      have heq1 : ((m + 1 + k : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      have heq2 : ((m + (k + 1) : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [heq1, heq2]
      exact hstep ((m + k : ℕ) : ℝ) hx
    refine hle.trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ((m + k : ℕ) : ℝ) ^ (-(γ - 1))) N]
    simp only [Nat.add_zero]
    have hnn : 0 ≤ ((m + N : ℕ) : ℝ) ^ (-(γ - 1)) := Real.rpow_nonneg (by positivity) _
    nlinarith [inv_nonneg.mpr (sub_pos.mpr hγ).le]
  have hsum : Summable (fun k : ℕ ↦ ((m + 1 + k : ℕ) : ℝ) ^ (-γ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr hγ).comp_injective
      (fun a b (hab : m + 1 + a = m + 1 + b) ↦ by omega)
    exact h.congr fun k ↦ by
      rw [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg _)]
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (hpart N)

/-- Riemannian $\mathcal{AC}$-$X$ rate bound (`L850`): if `1 < γ`, `0 < α < 1`, and
`0 ≤ αk k ≤ c * k^(-γ)` for `k ≥ 1`, then the infimum over `ι ∈ [1, j]` decays like
`C * (log j / j)^(γ - 1)` for `j ≥ 2`. -/
theorem acx_riemannian_rate_bound {α γ c : ℝ} {αk : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 1 < γ) (hc : 0 ≤ c)
    (hαk_nn : ∀ k, 0 ≤ αk k) (hαk_le : ∀ k ≥ 1, αk k ≤ c * (k : ℝ) ^ (-γ)) :
    ∃ C > 0, ∀ j : ℕ, 2 ≤ j →
      (∃ ι ∈ Set.Icc 1 j, α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1)) ∧
      sInf ((fun ι : ℕ ↦ α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k)) '' Set.Icc 1 j) ≤
        C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
  let A := -Real.log α
  have hA : 0 < A := neg_pos.mpr (Real.log_neg hα0 hα1)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  let δ₀ := min (A / (2 * γ)) (Real.log 2 / Real.exp (A / γ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (div_pos hlog2 (Real.exp_pos _))
  let Csmall := (1 + c * (γ - 1)⁻¹) / δ₀ ^ (γ - 1)
  let Cbig := (Real.log 2) ^ (-(γ - 1)) + c * (γ - 1)⁻¹ * (2 * γ / A) ^ (γ - 1)
  let C := max Csmall Cbig
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun j hj ↦ ?_⟩
  have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hlogj : Real.log 2 ≤ Real.log (j : ℝ) := Real.log_le_log (by norm_num) hj_ge2
  have hlogj_pos : 0 < Real.log (j : ℝ) := lt_of_lt_of_le hlog2 hlogj
  have htail_bound : ∀ ι, 1 ≤ ι →
      ∑' k : ℕ, αk (ι + 1 + k) ≤ c * (γ - 1)⁻¹ * (ι : ℝ) ^ (-(γ - 1)) := by
    intro ι hι
    have hsum_pow : Summable (fun k : ℕ ↦ c * ((ι + 1 + k : ℕ) : ℝ) ^ (-γ)) := by
      have h := (Real.summable_nat_rpow_inv.mpr hγ).comp_injective
        (fun a b (hab : ι + 1 + a = ι + 1 + b) ↦ by omega)
      exact (h.congr fun k ↦ by
        rw [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg _)]).mul_left c
    have hsum_αk : Summable (fun k : ℕ ↦ αk (ι + 1 + k)) :=
      Summable.of_nonneg_of_le (fun k ↦ hαk_nn _)
        (fun k ↦ hαk_le (ι + 1 + k) (by omega)) hsum_pow
    calc ∑' k : ℕ, αk (ι + 1 + k)
        ≤ ∑' k : ℕ, c * ((ι + 1 + k : ℕ) : ℝ) ^ (-γ) :=
          hsum_αk.tsum_le_tsum (fun k ↦ hαk_le (ι + 1 + k) (by omega)) hsum_pow
      _ = c * ∑' k : ℕ, ((ι + 1 + k : ℕ) : ℝ) ^ (-γ) := tsum_mul_left
      _ ≤ c * ((γ - 1)⁻¹ * (ι : ℝ) ^ (-(γ - 1))) :=
          mul_le_mul_of_nonneg_left (tsum_rpow_neg_le_of_gt_one hγ ι hι) hc
      _ = c * (γ - 1)⁻¹ * (ι : ℝ) ^ (-(γ - 1)) := by ring
  let xj : ℝ := (A / γ) * ((j : ℝ) / Real.log (j : ℝ))
  have hSinf_of : ∀ ι ∈ Set.Icc 1 j,
      α ^ ((j : ℝ) / (ι : ℝ)) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) →
      (∃ ι ∈ Set.Icc 1 j, α ^ ((j : ℝ) / (ι : ℝ)) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1)) ∧
      sInf ((fun ι : ℕ ↦ α ^ ((j : ℝ) / ι) + ∑' k : ℕ, αk (ι + 1 + k)) '' Set.Icc 1 j) ≤
        C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
    intro ι hι hle
    refine ⟨⟨ι, hι, hle⟩, ?_⟩
    refine (csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ hι)).trans hle
    rintro _ ⟨ι', _, rfl⟩
    exact add_nonneg (Real.rpow_nonneg hα0.le _) (tsum_nonneg fun k ↦ hαk_nn _)
  by_cases hcase : xj < 2 ∨ (j : ℝ) < xj
  · have hι1 : 1 ∈ Set.Icc 1 j := ⟨le_rfl, by omega⟩
    have hratio : δ₀ ≤ Real.log (j : ℝ) / (j : ℝ) := by
      rcases hcase with hlt | hgt
      · have h1 : (j : ℝ) / Real.log (j : ℝ) < 2 * γ / A := by
          dsimp [xj] at hlt
          rwa [← lt_div_iff₀' (by positivity), div_div_eq_mul_div, mul_comm 2 γ,
            mul_comm γ 2] at hlt
        have h2 : A / (2 * γ) < Real.log (j : ℝ) / (j : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hj_pos]
          rw [div_lt_div_iff₀ hlogj_pos (by positivity)] at h1
          nlinarith
        exact (min_le_left _ _).trans h2.le
      · have h1 : Real.log (j : ℝ) < A / γ := by
          dsimp [xj] at hgt
          rw [← mul_div_assoc, lt_div_iff₀ hlogj_pos] at hgt
          have hgt' : Real.log (j : ℝ) * (j : ℝ) < (A / γ) * (j : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right hgt' hj_pos.le
        have h2 : (j : ℝ) < Real.exp (A / γ) := (Real.log_lt_iff_lt_exp hj_pos).mp h1
        have h3 : Real.log 2 / Real.exp (A / γ) ≤ Real.log (j : ℝ) / (j : ℝ) :=
          div_le_div₀ hlogj_pos.le hlogj hj_pos h2.le
        exact (min_le_right _ _).trans h3
    have hpow_r : δ₀ ^ (γ - 1) ≤ (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) :=
      Real.rpow_le_rpow hδ₀.le hratio hγ1.le
    have h1 : α ^ ((j : ℝ) / ((1 : ℕ) : ℝ)) + ∑' k : ℕ, αk (1 + 1 + k) ≤ 1 + c * (γ - 1)⁻¹ := by
      have ha_le1 : α ^ ((j : ℝ) / ((1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one hα0.le hα1.le (by positivity)
      have ht := htail_bound 1 le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at ht
      linarith
    have h2 : 1 + c * (γ - 1)⁻¹ ≤ C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
      calc 1 + c * (γ - 1)⁻¹ = Csmall * δ₀ ^ (γ - 1) := by
            dsimp [Csmall]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ₀ _).ne']
        _ ≤ C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) :=
            mul_le_mul (le_max_left _ _) hpow_r (Real.rpow_nonneg hδ₀.le _) hC.le
    exact hSinf_of 1 hι1 (h1.trans h2)
  · push Not at hcase
    rcases hcase with ⟨hx2, hxj⟩
    let ι : ℕ := Nat.floor xj
    have hι_ge2 : 2 ≤ ι := Nat.le_floor (by exact_mod_cast hx2)
    have hι_ge1 : 1 ≤ ι := le_trans (by omega) hι_ge2
    have hι_le_j : ι ≤ j := by
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ xj)).trans hxj
    have hι_mem : ι ∈ Set.Icc 1 j := ⟨hι_ge1, hι_le_j⟩
    have hι_pos : (0 : ℝ) < (ι : ℝ) := Nat.cast_pos.mpr hι_ge1
    have hterm1 : α ^ ((j : ℝ) / (ι : ℝ)) ≤ (Real.log 2) ^ (-(γ - 1)) *
        (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
      have hι_le_xj : (ι : ℝ) ≤ xj := Nat.floor_le (by positivity)
      have hj_div : γ * Real.log (j : ℝ) / A ≤ (j : ℝ) / (ι : ℝ) := by
        rw [le_div_iff₀ hι_pos]
        calc (γ * Real.log (j : ℝ) / A) * (ι : ℝ) ≤ (γ * Real.log (j : ℝ) / A) * xj :=
              mul_le_mul_of_nonneg_left hι_le_xj (by positivity)
          _ = (j : ℝ) := by dsimp [xj]; field_simp [hA.ne', hlogj_pos.ne']
      have ha_pow : α ^ ((j : ℝ) / (ι : ℝ)) ≤ (j : ℝ) ^ (-γ) := by
        rw [Real.rpow_def_of_pos hα0, Real.rpow_def_of_pos hj_pos]
        refine Real.exp_le_exp.mpr ?_
        rw [show Real.log α = -A by dsimp [A]; ring]
        have h_prod : γ * Real.log (j : ℝ) ≤ A * ((j : ℝ) / (ι : ℝ)) :=
          (div_le_iff₀' hA).mp hj_div
        linarith
      have h_pow_split : (j : ℝ) ^ (-γ) = (j : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-(γ - 1)) := by
        rw [← Real.rpow_add hj_pos]; ring_nf
      have hj_inv1 : (j : ℝ) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (by linarith)
      have h_rpow : (j : ℝ) ^ (-(γ - 1)) ≤
          (Real.log 2) ^ (-(γ - 1)) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
        have hbase : (j : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * (Real.log (j : ℝ) / (j : ℝ)) := by
          rw [← mul_div_assoc, le_div_iff₀ hj_pos]
          calc (j : ℝ)⁻¹ * (j : ℝ) = 1 := inv_mul_cancel₀ hj_pos.ne'
            _ ≤ (Real.log 2)⁻¹ * Real.log (j : ℝ) := by
                rw [inv_mul_eq_div, one_le_div hlog2]; exact hlogj
        have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hj_pos.le) hbase hγ1.le
        rw [Real.mul_rpow (inv_nonneg.mpr hlog2.le) (div_nonneg hlogj_pos.le hj_pos.le),
          Real.inv_rpow hj_pos.le, ← Real.rpow_neg hj_pos.le,
          Real.inv_rpow hlog2.le, ← Real.rpow_neg hlog2.le] at hpow
        exact hpow
      calc α ^ ((j : ℝ) / (ι : ℝ)) ≤ (j : ℝ) ^ (-γ) := ha_pow
        _ = (j : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-(γ - 1)) := h_pow_split
        _ ≤ 1 * ((Real.log 2) ^ (-(γ - 1)) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1)) :=
            mul_le_mul hj_inv1 h_rpow (Real.rpow_nonneg hj_pos.le _) zero_le_one
        _ = (Real.log 2) ^ (-(γ - 1)) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := one_mul _
    have hterm2 : ∑' k : ℕ, αk (ι + 1 + k) ≤
        c * (γ - 1)⁻¹ * (2 * γ / A) ^ (γ - 1) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
      have hx_half : xj / 2 ≤ (ι : ℝ) := by
        have h1 : xj < (ι : ℝ) + 1 := Nat.lt_floor_add_one xj
        have h2 : (1 : ℝ) ≤ (ι : ℝ) := Nat.one_le_cast.mpr hι_ge1
        linarith
      have hι_neg : (ι : ℝ) ^ (-(γ - 1)) ≤
          (2 * γ / A) ^ (γ - 1) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
        have hinv : (ι : ℝ)⁻¹ ≤ (2 * γ / A) * (Real.log (j : ℝ) / (j : ℝ)) := by
          have hx_pos : 0 < xj := by positivity
          calc (ι : ℝ)⁻¹ ≤ (xj / 2)⁻¹ := inv_anti₀ (by positivity) hx_half
            _ = (2 * γ / A) * (Real.log (j : ℝ) / (j : ℝ)) := by
              dsimp [xj]; field_simp [hA.ne', hlogj_pos.ne']
        have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hι_pos.le) hinv hγ1.le
        rw [Real.mul_rpow (by positivity) (div_nonneg hlogj_pos.le hj_pos.le),
          Real.inv_rpow hι_pos.le, ← Real.rpow_neg hι_pos.le] at hpow
        exact hpow
      calc ∑' k : ℕ, αk (ι + 1 + k)
          ≤ c * (γ - 1)⁻¹ * (ι : ℝ) ^ (-(γ - 1)) := htail_bound ι hι_ge1
        _ ≤ c * (γ - 1)⁻¹ * ((2 * γ / A) ^ (γ - 1) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1)) :=
            mul_le_mul_of_nonneg_left hι_neg (by positivity)
        _ = c * (γ - 1)⁻¹ * (2 * γ / A) ^ (γ - 1) * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
            ring
    have hsum_le : α ^ ((j : ℝ) / (ι : ℝ)) + ∑' k : ℕ, αk (ι + 1 + k) ≤
        C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
      calc α ^ ((j : ℝ) / (ι : ℝ)) + ∑' k : ℕ, αk (ι + 1 + k)
          ≤ Cbig * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by dsimp [Cbig]; linarith
        _ ≤ C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (div_nonneg hlogj_pos.le hj_pos.le) _)
    exact hSinf_of ι hι_mem hsum_le

/-- For `γ > 3`, `O((log j / j)^(γ - 1))` implies `O(j^(-2))` (`L850`). -/
theorem riemannian_o_j_neg_two {ε : ℕ → ℝ} {γ C : ℝ}
    (hγ : 3 < γ) (hC : 0 ≤ C) (hε_le : ∀ j ≥ 2, ε j ≤ C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1)) :
    ∃ C' : ℝ, ∀ j ≥ 1, ε j ≤ C' * (j : ℝ) ^ (-2 : ℝ) := by
  let r : ℝ := (γ - 3) / (γ - 1)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hγ1 : 0 < γ - 1 := by linarith
  let C' := max (ε 1) (C * (r⁻¹) ^ (γ - 1))
  refine ⟨C', fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp only [Nat.cast_one, Real.one_rpow, mul_one]; exact le_max_left _ _
  · have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hlog_pos : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg (by linarith)
    have hlog_r : Real.log (j : ℝ) ≤ r⁻¹ * (j : ℝ) ^ r := by
      have h1 : Real.log ((j : ℝ) ^ r) ≤ (j : ℝ) ^ r :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hj_pos r)).trans (by linarith)
      rw [Real.log_rpow hj_pos] at h1
      exact (le_inv_mul_iff₀ hr).mpr h1
    have hdiv : Real.log (j : ℝ) / (j : ℝ) ≤ r⁻¹ * (j : ℝ) ^ (-(2 / (γ - 1))) := by
      calc Real.log (j : ℝ) / (j : ℝ) ≤ (r⁻¹ * (j : ℝ) ^ r) / (j : ℝ) :=
            div_le_div_of_nonneg_right hlog_r hj_pos.le
        _ = r⁻¹ * ((j : ℝ) ^ r * (j : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = r⁻¹ * (j : ℝ) ^ (-(2 / (γ - 1))) := by
            rw [← Real.rpow_add hj_pos]; congr 2; dsimp [r]; field_simp [hγ1.ne']; ring
    have hpow := Real.rpow_le_rpow (div_nonneg hlog_pos hj_pos.le) hdiv hγ1.le
    rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (Real.rpow_nonneg hj_pos.le _),
      ← Real.rpow_mul hj_pos.le,
      show -(2 / (γ - 1)) * (γ - 1) = (-2 : ℝ) by field_simp [hγ1.ne']] at hpow
    calc ε j ≤ C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := hε_le j hj2
      _ ≤ C * ((r⁻¹) ^ (γ - 1) * (j : ℝ) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hpow hC
      _ = (C * (r⁻¹) ^ (γ - 1)) * (j : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ C' * (j : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hj_pos.le _)

end Section4Results

end Papers.arxiv_2210_00088
