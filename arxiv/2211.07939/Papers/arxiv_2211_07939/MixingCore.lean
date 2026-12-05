module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07939.PeriodicAndNecessary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# Core Transitivity and Right-Inverse Engine

This module provides the shared analytic infrastructure for Theorem 2.5, Proposition 2.6, and
Corollary 2.7 of M. R. Azimi and Z. Naghdi, *Subspace-hypercyclic conditional type operators on
$L^p$-spaces* (`arXiv:2211.07939`, `main.tex:530-757`):

- Completeness, closedness, and Baire category properties of $L^p(\mathcal{A})$ and
  $L^p(\mathcal{A}) \oplus L^p(\mathcal{A})$.
- The core transitivity / right-inverse engine constructing sequences $(w_k)$ in
  $L^p(\mathcal{A})$ with $w_k \to f$ and $T_u^{n_k} w_k \to g$ from restricted $L^\infty$ bounds
  in $\mathbb{R}_{\ge 0}^\infty$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section MixingCore

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Completeness, Closedness, and Baire Category of $L^p(\mathcal{A})$ -/

/-- The closed subspace $L^p(\mathcal{A})$ is complete, as it is linearly isometric to
$L^p(X, \mathcal{A}, \mu|_{\mathcal{A}})$. -/
theorem completeSpace_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (lpMeas ℝ ℝ m p μ) :=
  (lpMeasToLpTrimLie ℝ ℝ p μ hm).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- The subspace $L^p(\mathcal{A})$ is closed in $L^p(\Sigma)$ for all $1 \le p \le \infty$. -/
theorem isClosed_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (lpMeas ℝ ℝ m p μ : Set (Lp ℝ p μ)) := by
  have : CompleteSpace (lpMeas ℝ ℝ m p μ) := completeSpace_lpMeas hm μ p
  exact (completeSpace_coe_iff_isComplete.mp this).isClosed

/-- The subspace $L^p(\mathcal{A})$ is a Baire space for all $1 \le p \le \infty$. -/
theorem baireSpace_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BaireSpace (lpMeas ℝ ℝ m p μ) := by
  have : CompleteSpace (lpMeas ℝ ℝ m p μ) := completeSpace_lpMeas hm μ p
  infer_instance

/-- The product subspace $L^p(\mathcal{A}) \oplus L^p(\mathcal{A})$ is closed in
$L^p(\Sigma) \oplus L^p(\Sigma)$. -/
theorem isClosed_lpMeas_prod (hm : m ≤ m₀) (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (((lpMeas ℝ ℝ m p μ).prod (lpMeas ℝ ℝ m p μ) :
      Submodule ℝ (Lp ℝ p μ × Lp ℝ p μ)) : Set (Lp ℝ p μ × Lp ℝ p μ)) := by
  have hset : (((lpMeas ℝ ℝ m p μ).prod (lpMeas ℝ ℝ m p μ) :
      Submodule ℝ (Lp ℝ p μ × Lp ℝ p μ)) : Set (Lp ℝ p μ × Lp ℝ p μ)) =
      (lpMeas ℝ ℝ m p μ : Set (Lp ℝ p μ)) ×ˢ (lpMeas ℝ ℝ m p μ : Set (Lp ℝ p μ)) := rfl
  rw [hset]
  exact (isClosed_lpMeas hm μ p).prod (isClosed_lpMeas hm μ p)

/-- The product subspace $L^p(\mathcal{A}) \oplus L^p(\mathcal{A})$ is complete. -/
theorem completeSpace_lpMeas_prod (hm : m ≤ m₀) (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace ((lpMeas ℝ ℝ m p μ).prod (lpMeas ℝ ℝ m p μ)) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_lpMeas_prod hm μ p).isComplete

/-- The product subspace $L^p(\mathcal{A}) \oplus L^p(\mathcal{A})$ is a Baire space. -/
theorem baireSpace_lpMeas_prod (hm : m ≤ m₀) (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BaireSpace ((lpMeas ℝ ℝ m p μ).prod (lpMeas ℝ ℝ m p μ)) := by
  have : CompleteSpace ((lpMeas ℝ ℝ m p μ).prod (lpMeas ℝ ℝ m p μ)) :=
    completeSpace_lpMeas_prod hm μ p
  infer_instance

/-! ## Basic Subalgebra and Iterate Helpers -/

/-- Every iterate $T_u^n$ maps $L^p(\mathcal{A})$ into itself. -/
theorem condWeightedCompCLM_pow_mem_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : X → X) (u : X → ℝ)
    (hu : IsBoundedWeightedComp μ p φ u) {f : Lp ℝ p μ} (hf : f ∈ lpMeas ℝ ℝ m p μ) (n : ℕ) :
    ((condWeightedCompCLM hm μ p φ u hu) ^ n) f ∈ lpMeas ℝ ℝ m p μ := by
  cases n with
  | zero => simpa using hf
  | succ k =>
    rw [pow_succ']
    exact condWeightedCompCLM_mem_lpMeas hm μ p φ u hu _

/-- A nontrivial subspace $L^p(\mathcal{A})$ ($1 \le p < \infty$) guarantees the existence of an
$\mathcal{A}$-measurable set of positive finite measure. -/
theorem exists_pos_measure_subalgebra_of_nontrivial (hm : m ≤ m₀) (μ : @Measure X m₀)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Nontrivial (lpMeas ℝ ℝ m p μ)] :
    ∃ F₀ : Set X, MeasurableSet[m] F₀ ∧ 0 < μ F₀ ∧ μ F₀ < ⊤ := by
  obtain ⟨f, hf_ne⟩ := exists_ne (0 : lpMeas ℝ ℝ m p μ)
  have hf_norm_pos : 0 < ‖(f : Lp ℝ p μ)‖ := norm_pos_iff.mpr (fun h ↦ hf_ne (Subtype.ext h))
  obtain ⟨g, F₀, hF₀_meas, hF₀_fin, _, _, hg_supp, hg_mem, hdist⟩ :=
    exists_bounded_memLp_subalgebra_dist_lt hm μ hp_top f (half_pos hf_norm_pos)
  refine ⟨F₀, hF₀_meas, ?_, hF₀_fin⟩
  by_contra hle
  have hF₀_zero : μ F₀ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hg_zero : g =ᵐ[μ] (0 : X → ℝ) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hF₀_zero
    by_contra hxF
    exact hx (hg_supp x hxF)
  have htoLp_zero : hg_mem.toLp g = 0 := by
    ext1
    exact hg_mem.coeFn_toLp.trans (hg_zero.trans (Lp.coeFn_zero ℝ p μ).symm)
  rw [htoLp_zero, dist_zero_left] at hdist
  linarith

/-- Under $\varphi^{-1}(\mathcal{A}) = \mathcal{A}$ a.e., local integrability on
$\varphi^{-n}(\mathcal{A})$ upgrades to local integrability on $\mathcal{A}$. -/
theorem isLocallyIntegrableOnSubalgebra_of_comap_iterate (hm : m ≤ m₀) {μ : @Measure X m₀}
    {φ : X → X} (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) (n : ℕ) {g : X → ℝ}
    (hg : IsLocallyIntegrableOnSubalgebra (comap_iterate_le hm hφ_meas n) μ g) :
    IsLocallyIntegrableOnSubalgebra hm μ g := by
  rw [isLocallyIntegrableOnSubalgebra_iff] at hg ⊢
  intro s hs hμs
  rcases hsub.iterate hφ_qmp n s hs with ⟨t, ht, hst⟩
  have hpre_meas : MeasurableSet[m.comap (φ^[n])] ((φ^[n]) ⁻¹' t) := ⟨t, ht, rfl⟩
  have hpre_fin : μ ((φ^[n]) ⁻¹' t) < ⊤ := by rwa [← measure_congr hst]
  exact (hg ((φ^[n]) ⁻¹' t) hpre_meas hpre_fin).congr_set_ae hst

/-- A uniform upper bound on pushforward measures restricts to the trimmed subalgebra measures. -/
theorem trim_le_smul_of_le_smul (hm : m ≤ m₀) {ν μ : @Measure X m₀} {M : ℝ≥0∞}
    (h : ν ≤ M • μ) :
    ν.trim hm ≤ M • (μ.trim hm) := by
  rw [Measure.le_iff]
  intro s hs
  rw [trim_measurableSet_eq hm hs, smul_apply, smul_eq_mul,
    trim_measurableSet_eq hm hs]
  simpa only [smul_apply, smul_eq_mul] using Measure.le_iff.mp h s (hm s hs)

/-! ## Core Transitivity / Right-Inverse Engine -/

private lemma eLpNorm_indicator_sub_le (hm : m ≤ m₀) {μ : @Measure X m₀} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {F V : Set X} {f : X → ℝ}
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) (hf_supp : ∀ x, x ∉ F → f x = 0)
    (hF_meas : MeasurableSet[m] F) (hV_meas : MeasurableSet[m] V)
    (hf_meas : StronglyMeasurable[m] f) :
    eLpNorm (fun x ↦ V.indicator f x - f x) p μ ≤
      ENNReal.ofReal C * μ (F \ V) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hdiff_aem : AEStronglyMeasurable (fun x ↦ V.indicator f x - f x) μ :=
    (((hf_meas.indicator hV_meas).sub hf_meas).mono hm).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hdiff_aem]
  have hpt : ∀ x, ‖V.indicator f x - f x‖ₑ ^ p.toReal ≤
      (F \ V).indicator (fun _ ↦ ENNReal.ofReal C ^ p.toReal) x := by
    intro x
    by_cases hxV : x ∈ V
    · simp [Set.indicator_of_mem hxV, hpr_pos]
    · by_cases hxF : x ∈ F
      · have hxFV : x ∈ F \ V := ⟨hxF, hxV⟩
        simp only [Set.indicator_of_notMem hxV, zero_sub, eNorm_neg, Set.indicator_of_mem hxFV]
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hf_bdd x)) hpr_pos.le
      · simp [Set.indicator_of_notMem hxV, hf_supp x hxF, hpr_pos]
  calc (∫⁻ x, ‖V.indicator f x - f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (F \ V).indicator (fun _ ↦ ENNReal.ofReal C ^ p.toReal) x ∂μ) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_nonneg.mpr hpr_pos.le)
    _ = (ENNReal.ofReal C ^ p.toReal * μ (F \ V)) ^ (1 / p.toReal) := by
        rw [lintegral_indicator (hm (F \ V) (hF_meas.diff hV_meas)), setLIntegral_const]
    _ = ENNReal.ofReal C * μ (F \ V) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]

private lemma memLp_of_bounded_support (hm : m ≤ m₀) {μ : @Measure X m₀} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {V : Set X} (hV_meas : MeasurableSet[m] V)
    (hV_fin : μ V < ⊤) {f : X → ℝ} (hf_meas : StronglyMeasurable[m] f)
    {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C) :
    MemLp (V.indicator f) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have haem : AEStronglyMeasurable (V.indicator f) μ :=
    ((hf_meas.indicator hV_meas).mono hm).aestronglyMeasurable
  change eLpNorm (V.indicator f) p μ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top haem]
  have hle : ∫⁻ x, ‖V.indicator f x‖ₑ ^ p.toReal ∂μ ≤
      ENNReal.ofReal C ^ p.toReal * μ V := by
    calc ∫⁻ x, ‖V.indicator f x‖ₑ ^ p.toReal ∂μ
        = ∫⁻ x in V, ‖f x‖ₑ ^ p.toReal ∂μ := by
            rw [← lintegral_indicator (hm V hV_meas)]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ V <;> simp [hx, hpr_pos]
      _ ≤ ∫⁻ _ in V, ENNReal.ofReal C ^ p.toReal ∂μ := lintegral_mono fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hf_bdd x)) hpr_pos.le
      _ = ENNReal.ofReal C ^ p.toReal * μ V := setLIntegral_const V _
  refine (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hpr_pos.le)).trans_lt ?_
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top) hV_fin.ne)

private lemma eLpNorm_pow_indicator_le (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    {F V : Set X} (hV_meas : MeasurableSet[m] V) (hV_sub : V ⊆ F)
    {f : X → ℝ} (hf_meas : StronglyMeasurable[m] f) {C : ℝ} (hC_nn : 0 ≤ C)
    (hf_bdd : ∀ x, |f x| ≤ C) (n : ℕ)
    (hfV_mem : MemLp (V.indicator f) p μ)
    (hR_lt : essSupRestrict μ V (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
      iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)) < ⊤) :
    eLpNorm ((((condWeightedCompCLM hm μ p φ u hu) ^ n) (hfV_mem.toLp (V.indicator f))) : X → ℝ)
      p μ ≤ ENNReal.ofReal C *
      essSupRestrict μ V (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u n ((normalInverse μ φ)^[n] x)) * (μ F) ^ (1 / p.toReal) := by
  let ψ := normalInverse μ φ
  let W := iterCondWeight hm μ φ u n
  let R := essSupRestrict μ V (fun x ↦ (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) * W (ψ^[n] x))
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isNormalTransformation_iff.mp hφ).1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hfV_lpMeas : hfV_mem.toLp (V.indicator f) ∈ lpMeas ℝ ℝ m p μ := by
    rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)]
    exact (hf_meas.indicator hV_meas).aestronglyMeasurable.congr hfV_mem.coeFn_toLp.symm
  have hW_meas : StronglyMeasurable[m] W := stronglyMeasurable_iterCondWeight hm μ hφ_meas u n
  have hw_aem : AEStronglyMeasurable[m] (W ∘ (ψ^[n])) μ :=
    hsub.aestronglyMeasurable_comp_normalInverse_iterate hφ hW_meas n
  let w : X → ℝ := hw_aem.mk (W ∘ (ψ^[n]))
  have hw_meas : StronglyMeasurable[m] w := hw_aem.stronglyMeasurable_mk
  have hw_ae : W ∘ (ψ^[n]) =ᵐ[μ] w := hw_aem.ae_eq_mk
  have hW_ae_wφ : W =ᵐ[μ] w ∘ (φ^[n]) := by
    filter_upwards [(hφ_qmp.iterate n).ae_eq_comp hw_ae] with x hx
    dsimp only [Function.comp_apply] at hx ⊢
    rwa [normalInverse_iterate_leftInverse hφ n x] at hx
  have hT_ae : ((((condWeightedCompCLM hm μ p φ u hu) ^ n)
      (hfV_mem.toLp (V.indicator f))) : X → ℝ) =ᵐ[μ]
      fun x ↦ w ((φ^[n]) x) * (V.indicator f) ((φ^[n]) x) := by
    filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc
        hfV_lpMeas n,
      (hφ_qmp.iterate n).ae_eq_comp hfV_mem.coeFn_toLp, hW_ae_wφ] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2 h3
    rw [h1, h2]
    exact congrArg (· * V.indicator f ((φ^[n]) x)) h3
  have : SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n)) :=
    hsub.sigmaFinite_trim_comap_iterate hm hφ_qmp hφ_meas n
  have : SigmaFinite ((Measure.map (φ^[n]) μ).trim hm) :=
    sigmaFinite_trim_map_iterate_of_comap hm hφ_meas n this
  have hprod_aem : AEStronglyMeasurable (fun x ↦ w ((φ^[n]) x) * V.indicator f ((φ^[n]) x)) μ :=
    (((hw_meas.comp_measurable (hφ_meas.iterate n)).mul
      ((hf_meas.indicator hV_meas).comp_measurable (hφ_meas.iterate n))).mono
      hm).aestronglyMeasurable
  rw [eLpNorm_congr_ae hT_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hprod_aem]
  have hlint_eq : ∫⁻ x, ‖w ((φ^[n]) x) * V.indicator f ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ =
      ∫⁻ x in V, ‖W (ψ^[n] x) * f x‖ₑ ^ p.toReal *
        ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ := by
    calc ∫⁻ x, ‖w ((φ^[n]) x) * V.indicator f ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ
        = ∫⁻ x in (φ^[n]) ⁻¹' V, ‖w ((φ^[n]) x) * f ((φ^[n]) x)‖ₑ ^ p.toReal ∂μ := by
            rw [← lintegral_indicator (hm _ ((hφ_meas.iterate n) hV_meas))]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : (φ^[n]) x ∈ V <;> simp [Set.mem_preimage, hx, hpr_pos]
      _ = ∫⁻ x in V, ‖w x * f x‖ₑ ^ p.toReal *
            ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ :=
            setLIntegral_comp_iterate_eq_ofReal_rnDerivIterSub hm hφ_qmp n
              ((hw_meas.mul hf_meas).eNorm.pow_const _) hV_meas
      _ = ∫⁻ x in V, ‖W (ψ^[n] x) * f x‖ₑ ^ p.toReal *
            ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae hw_ae] with x hx
            dsimp only [Function.comp_apply] at hx
            rw [hx]
  have hlint_le : ∫⁻ x in V, ‖W (ψ^[n] x) * f x‖ₑ ^ p.toReal *
      ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ ≤
      (ENNReal.ofReal C * R) ^ p.toReal * μ F := by
    calc ∫⁻ x in V, ‖W (ψ^[n] x) * f x‖ₑ ^ p.toReal *
          ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ
        ≤ ∫⁻ _ in V, (ENNReal.ofReal C * R) ^ p.toReal ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_abs_le_of_essSupRestrict_lt_top hR_lt] with x hx
            have hh_nn : 0 ≤ rnDerivIterSub hm μ φ n x := rnDerivIterSub_nonneg hm μ φ n x
            have hx' : (rnDerivIterSub hm μ φ n x) ^ (1 / p.toReal) * |W (ψ^[n] x)| ≤ R.toReal := by
              rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh_nn _)] at hx
            have hW_pow : |W (ψ^[n] x)| ^ p.toReal * rnDerivIterSub hm μ φ n x ≤
                R.toReal ^ p.toReal := by
              have h1 := Real.rpow_le_rpow
                (mul_nonneg (Real.rpow_nonneg hh_nn _) (abs_nonneg _)) hx' hpr_pos.le
              rwa [Real.mul_rpow (Real.rpow_nonneg hh_nn _) (abs_nonneg _), ← Real.rpow_mul hh_nn,
                one_div_mul_cancel hpr_pos.ne', Real.rpow_one, mul_comm] at h1
            have hprod : |W (ψ^[n] x) * f x| ^ p.toReal * rnDerivIterSub hm μ φ n x ≤
                (C * R.toReal) ^ p.toReal := by
              rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_right_comm,
                Real.mul_rpow hC_nn ENNReal.toReal_nonneg, mul_comm (C ^ p.toReal)]
              exact mul_le_mul hW_pow (Real.rpow_le_rpow (abs_nonneg _) (hf_bdd x) hpr_pos.le)
                (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            have hR_eq : ENNReal.ofReal R.toReal = R := ENNReal.ofReal_toReal hR_lt.ne
            rw [Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpr_pos.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
              ← hR_eq, ← ENNReal.ofReal_mul hC_nn,
              ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_nn ENNReal.toReal_nonneg) hpr_pos.le]
            exact ENNReal.ofReal_le_ofReal hprod
      _ = (ENNReal.ofReal C * R) ^ p.toReal * μ V := setLIntegral_const V _
      _ ≤ (ENNReal.ofReal C * R) ^ p.toReal * μ F :=
            mul_le_mul_right (measure_mono hV_sub) _
  rw [hlint_eq]
  calc (∫⁻ x in V, ‖W (ψ^[n] x) * f x‖ₑ ^ p.toReal *
        ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ) ^ (1 / p.toReal)
      ≤ ((ENNReal.ofReal C * R) ^ p.toReal * μ F) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hpr_pos.le)
    _ = ENNReal.ofReal C * R * (μ F) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]

private lemma right_inverse_memLp_and_bound (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    {M : ℝ≥0} {n : ℕ} (hsharp_n : (Measure.map ((normalInverse μ φ)^[n]) μ).trim hm ≤
      (M : ℝ≥0∞) • (μ.trim hm))
    {F V : Set X} (hV_meas : MeasurableSet[m] V) (hV_sub : V ⊆ F) (hF_fin : μ F < ⊤)
    {g : X → ℝ} (hg_meas : StronglyMeasurable[m] g) {C : ℝ} (hC_nn : 0 ≤ C)
    (hg_bdd : ∀ x, |g x| ≤ C)
    (hI_lt : essSupInvRestrict μ V (iterCondWeight hm μ φ u n) < ⊤) :
    ∃ hgk : lpMeas ℝ ℝ m p μ,
      eLpNorm (hgk : X → ℝ) p μ ≤
        ((M : ℝ≥0∞) * μ F) ^ (1 / p.toReal) * ENNReal.ofReal C *
          essSupInvRestrict μ V (iterCondWeight hm μ φ u n) ∧
      ((((condWeightedCompCLM hm μ p φ u hu) ^ n) (hgk : Lp ℝ p μ)) : X → ℝ) =ᵐ[μ]
        V.indicator g := by
  let ψ := normalInverse μ φ
  let W := iterCondWeight hm μ φ u n
  let I := essSupInvRestrict μ V W
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isNormalTransformation_iff.mp hφ).1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let q : X → ℝ := fun x ↦ V.indicator g x / W x
  have hq_meas : StronglyMeasurable[m] q :=
    (hg_meas.indicator hV_meas).div (stronglyMeasurable_iterCondWeight hm μ hφ_meas u n)
  let g_inv : X → ℝ := q ∘ (ψ^[n])
  have hg_inv_aem : AEStronglyMeasurable[m] g_inv μ :=
    hsub.aestronglyMeasurable_comp_normalInverse_iterate hφ hq_meas n
  have h_enorm_meas : Measurable[m] (fun x ↦ ‖q x‖ₑ ^ p.toReal) :=
    hq_meas.eNorm.pow_const p.toReal
  have hlint_le : ∫⁻ x, ‖g_inv x‖ₑ ^ p.toReal ∂μ ≤
      (M : ℝ≥0∞) * ((ENNReal.ofReal C * I) ^ p.toReal * μ F) := by
    have hmap : ∫⁻ x, ‖g_inv x‖ₑ ^ p.toReal ∂μ =
        ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂((Measure.map (ψ^[n]) μ).trim hm) := by
      rw [lintegral_trim hm h_enorm_meas,
        lintegral_map (h_enorm_meas.mono hm le_rfl) ((normalInverse_measurable hφ).iterate n)]
      rfl
    have hmono : ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂((Measure.map (ψ^[n]) μ).trim hm) ≤
        (M : ℝ≥0∞) * ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂μ := by
      calc ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂((Measure.map (ψ^[n]) μ).trim hm)
          ≤ ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂((M : ℝ≥0∞) • (μ.trim hm)) :=
            lintegral_mono' hsharp_n le_rfl
        _ = (M : ℝ≥0∞) * ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂(μ.trim hm) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ = (M : ℝ≥0∞) * ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂μ := by rw [lintegral_trim hm h_enorm_meas]
    have hq_int : ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂μ ≤ (ENNReal.ofReal C * I) ^ p.toReal * μ F := by
      calc ∫⁻ x, ‖q x‖ₑ ^ p.toReal ∂μ
          = ∫⁻ x in V, ‖g x / W x‖ₑ ^ p.toReal ∂μ := by
              rw [← lintegral_indicator (hm V hV_meas)]
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ V <;> simp [q, hx, hpr_pos]
        _ ≤ ∫⁻ _ in V, (ENNReal.ofReal C * I) ^ p.toReal ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_abs_inv_le_of_essSupInvRestrict_lt_top hI_lt] with x hx
              have hdiv : |g x / W x| ≤ C * I.toReal := by
                rw [div_eq_mul_inv, abs_mul, abs_inv]
                exact mul_le_mul (hg_bdd x) hx (inv_nonneg.mpr (abs_nonneg _)) hC_nn
              have hI_eq : ENNReal.ofReal I.toReal = I := ENNReal.ofReal_toReal hI_lt.ne
              rw [Real.eNorm_eq_ofReal_abs, ← hI_eq, ← ENNReal.ofReal_mul hC_nn]
              exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdiv) hpr_pos.le
        _ = (ENNReal.ofReal C * I) ^ p.toReal * μ V := setLIntegral_const V _
        _ ≤ (ENNReal.ofReal C * I) ^ p.toReal * μ F := mul_le_mul_right (measure_mono hV_sub) _
    rw [hmap]
    exact hmono.trans (mul_le_mul_right hq_int _)
  have heLp_le : eLpNorm g_inv p μ ≤
      ((M : ℝ≥0∞) * μ F) ^ (1 / p.toReal) * ENNReal.ofReal C * I := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hg_inv_aem.mono hm)]
    have hrhs : (M : ℝ≥0∞) * ((ENNReal.ofReal C * I) ^ p.toReal * μ F) =
        ((M : ℝ≥0∞) * μ F) * (ENNReal.ofReal C * I) ^ p.toReal := by ring
    calc (∫⁻ x, ‖g_inv x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
        ≤ (((M : ℝ≥0∞) * μ F) * (ENNReal.ofReal C * I) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (hrhs ▸ hlint_le) (one_div_nonneg.mpr hpr_pos.le)
      _ = ((M : ℝ≥0∞) * μ F) ^ (1 / p.toReal) * (ENNReal.ofReal C * I) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr_pos.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
      _ = ((M : ℝ≥0∞) * μ F) ^ (1 / p.toReal) * ENNReal.ofReal C * I := by ring
  have hg_inv_memLp : MemLp g_inv p μ := heLp_le.trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hF_fin.ne))
      ENNReal.ofReal_lt_top)
    hI_lt
  have hmem_lpMeas : hg_inv_memLp.toLp g_inv ∈ lpMeas ℝ ℝ m p μ := by
    rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)]
    exact hg_inv_aem.congr hg_inv_memLp.coeFn_toLp.symm
  refine ⟨⟨hg_inv_memLp.toLp g_inv, hmem_lpMeas⟩, ?_, ?_⟩
  · exact (eLpNorm_congr_ae hg_inv_memLp.coeFn_toLp).le.trans heLp_le
  · have hW_nz : ∀ᵐ x ∂μ, x ∈ V → W x ≠ 0 :=
      (ae_restrict_iff' (hm V hV_meas)).mp (ae_ne_zero_of_essSupInvRestrict_lt_top hI_lt)
    filter_upwards [coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ_meas hu hu_loc
        hmem_lpMeas n,
      (hφ_qmp.iterate n).ae_eq_comp hg_inv_memLp.coeFn_toLp, hW_nz] with x h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2]
    change W x * q ((ψ^[n]) ((φ^[n]) x)) = V.indicator g x
    rw [normalInverse_iterate_leftInverse hφ n x]
    dsimp only [q]
    by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV, mul_div_cancel₀ _ (h3 hxV)]
    · simp [Set.indicator_of_notMem hxV]

/-- **Core Transitivity / Right-Inverse Engine**: given bounded $\mathcal{A}$-measurable functions
$f, g$ supported on a finite-measure set $F \in \mathcal{A}$ and sequences $V_k \subseteq F$ and
$(n_k)$ satisfying the three $\mathbb{R}_{\ge 0}^\infty$ convergence conditions, there exists a
sequence $(w_k)$ in $L^p(\mathcal{A})$ such that $w_k \to f$ and $T_u^{n_k} w_k \to g$ in
$L^p(\Sigma)$. -/
theorem exists_seq_tendsto_and_pow_tendsto (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {u : X → ℝ}
    (hu : IsBoundedWeightedComp μ p φ u) (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hsharp : ∃ M : ℝ≥0, ∀ n : ℕ,
      (Measure.map ((normalInverse μ φ)^[n]) μ).trim hm ≤ (M : ℝ≥0∞) • (μ.trim hm))
    {F : Set X} (hF_meas : MeasurableSet[m] F) (hF_fin : μ F < ⊤)
    {f g : X → ℝ} (hf_meas : StronglyMeasurable[m] f) (hg_meas : StronglyMeasurable[m] g)
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hf_supp : ∀ x, x ∉ F → f x = 0) (hg_supp : ∀ x, x ∉ F → g x = 0)
    (hf_mem : MemLp f p μ) (hg_mem : MemLp g p μ)
    {V : ℕ → Set X} {n : ℕ → ℕ} (hV : ∀ k, MeasurableSet[m] (V k) ∧ V k ⊆ F)
    (hFV : Tendsto (fun k ↦ μ (F \ V k)) atTop (nhds 0))
    (hW_inv : Tendsto (fun k ↦ essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)))
      atTop (nhds 0))
    (hW_pull : Tendsto (fun k ↦ essSupRestrict μ (V k) (fun x ↦
      (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
        iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)))
      atTop (nhds 0)) :
    ∃ w : ℕ → lpMeas ℝ ℝ m p μ,
      Tendsto (fun k ↦ (w k : Lp ℝ p μ)) atTop (nhds (hf_mem.toLp f)) ∧
      Tendsto (fun k ↦ ((condWeightedCompCLM hm μ p φ u hu) ^ (n k)) (w k : Lp ℝ p μ))
        atTop (nhds (hg_mem.toLp g)) := by
  classical
  rcases hsharp with ⟨M, hM⟩
  rcases hf_bdd with ⟨Cf_raw, hCf_raw⟩
  rcases hg_bdd with ⟨Cg_raw, hCg_raw⟩
  let Cf : ℝ := max Cf_raw 0
  let Cg : ℝ := max Cg_raw 0
  have hCf_nn : 0 ≤ Cf := le_max_right _ _
  have hCg_nn : 0 ≤ Cg := le_max_right _ _
  have hCf : ∀ x, |f x| ≤ Cf := fun x ↦ (hCf_raw x).trans (le_max_left _ _)
  have hCg : ∀ x, |g x| ≤ Cg := fun x ↦ (hCg_raw x).trans (le_max_left _ _)
  let T := condWeightedCompCLM hm μ p φ u hu
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hV_fin : ∀ k, μ (V k) < ⊤ := fun k ↦ (measure_mono (hV k).2).trans_lt hF_fin
  have hfV_mem : ∀ k, MemLp ((V k).indicator f) p μ := fun k ↦
    memLp_of_bounded_support hm hp_top (hV k).1 (hV_fin k) hf_meas hCf
  let fk : ℕ → lpMeas ℝ ℝ m p μ := fun k ↦
    ⟨(hfV_mem k).toLp ((V k).indicator f), by
      rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)]
      exact (hf_meas.indicator (hV k).1).aestronglyMeasurable.congr (hfV_mem k).coeFn_toLp.symm⟩
  let gk : ℕ → lpMeas ℝ ℝ m p μ := fun k ↦
    if hI : essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)) < ⊤ then
      (right_inverse_memLp_and_bound hm μ hp_top hφ hφ_meas hsub hu hu_loc (hM (n k))
        (hV k).1 (hV k).2 hF_fin hg_meas hCg_nn hCg hI).choose
    else 0
  let w : ℕ → lpMeas ℝ ℝ m p μ := fun k ↦ fk k + gk k
  have h_rpow_zero : Tendsto (fun k ↦ (μ (F \ V k)) ^ (1 / p.toReal)) atTop (nhds 0) := by
    have hcont := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpr_pos)] using
      hcont.comp hFV
  have hfk_tend : Tendsto (fun k ↦ (fk k : Lp ℝ p μ)) atTop (nhds (hf_mem.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖(fk k : Lp ℝ p μ) - hf_mem.toLp f‖ ≤
        (ENNReal.ofReal Cf * μ (F \ V k) ^ (1 / p.toReal)).toReal := fun k ↦ by
      rw [Lp.norm_def]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le)
          ((measure_mono Set.sdiff_subset).trans_lt hF_fin).ne)) ?_
      have hae : ((((fk k : Lp ℝ p μ) - hf_mem.toLp f) : Lp ℝ p μ) : X → ℝ) =ᵐ[μ]
          fun x ↦ (V k).indicator f x - f x := by
        filter_upwards [Lp.coeFn_sub (fk k : Lp ℝ p μ) (hf_mem.toLp f),
          (hfV_mem k).coeFn_toLp, hf_mem.coeFn_toLp] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      exact (eLpNorm_congr_ae hae).le.trans
        (eLpNorm_indicator_sub_le hm hp_top hCf hf_supp hF_meas (hV k).1 hf_meas)
    have hlim : Tendsto (fun k ↦ (ENNReal.ofReal Cf * μ (F \ V k) ^ (1 / p.toReal)).toReal)
        atTop (nhds 0) := by
      have hm_lim : Tendsto (fun k ↦ ENNReal.ofReal Cf * μ (F \ V k) ^ (1 / p.toReal))
          atTop (nhds 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_rpow_zero
          (Or.inr ENNReal.ofReal_ne_top)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm_lim
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim
  have hgk_tend : Tendsto (fun k ↦ (gk k : Lp ℝ p μ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let K : ℝ≥0∞ := ((M : ℝ≥0∞) * μ F) ^ (1 / p.toReal) * ENNReal.ofReal Cg
    have hK_ne_top : K ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hF_fin.ne))
      ENNReal.ofReal_ne_top
    have hev_I : ∀ᶠ k in atTop,
        essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)) < ⊤ :=
      hW_inv.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    have hlim : Tendsto (fun k ↦
        (K * essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k))).toReal)
        atTop (nhds 0) := by
      have hm_lim : Tendsto (fun k ↦
          K * essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k))) atTop (nhds 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hW_inv (Or.inr hK_ne_top)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [hev_I] with k hI
    have hspec := (right_inverse_memLp_and_bound hm μ hp_top hφ hφ_meas hsub hu hu_loc (hM (n k))
      (hV k).1 (hV k).2 hF_fin hg_meas hCg_nn hCg hI).choose_spec
    have hgk_eq : gk k = (right_inverse_memLp_and_bound hm μ hp_top hφ hφ_meas hsub hu hu_loc
        (hM (n k)) (hV k).1 (hV k).2 hF_fin hg_meas hCg_nn hCg hI).choose := by
      simp only [gk, hI, ↓reduceDIte]
    rw [hgk_eq, Lp.norm_def]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK_ne_top hI.ne) hspec.1
  have hTfk_tend : Tendsto (fun k ↦ (T ^ (n k)) (fk k : Lp ℝ p μ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let L : ℝ≥0∞ := ENNReal.ofReal Cf * (μ F) ^ (1 / p.toReal)
    have hL_ne_top : L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le) hF_fin.ne)
    have hev_R : ∀ᶠ k in atTop,
        essSupRestrict μ (V k) (fun x ↦ (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)) < ⊤ :=
      hW_pull.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    have hlim : Tendsto (fun k ↦ (L * essSupRestrict μ (V k) (fun x ↦
        (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x))).toReal)
        atTop (nhds 0) := by
      have hm_lim : Tendsto (fun k ↦ L * essSupRestrict μ (V k) (fun x ↦
          (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
            iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hW_pull (Or.inr hL_ne_top)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [hev_R] with k hR
    rw [Lp.norm_def]
    have hle := eLpNorm_pow_indicator_le hm μ hp_top hφ hφ_meas hsub hu hu_loc
      (hV k).1 (hV k).2 hf_meas hCf_nn hCf (n k) (hfV_mem k) hR
    have hcomm : ENNReal.ofReal Cf *
        essSupRestrict μ (V k) (fun x ↦ (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)) * (μ F) ^ (1 / p.toReal) =
        L * essSupRestrict μ (V k) (fun x ↦ (rnDerivIterSub hm μ φ (n k) x) ^ (1 / p.toReal) *
          iterCondWeight hm μ φ u (n k) ((normalInverse μ φ)^[n k] x)) := by
      dsimp only [L]; ring
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hL_ne_top hR.ne) (hcomm ▸ hle)
  have hTgk_tend : Tendsto (fun k ↦ (T ^ (n k)) (gk k : Lp ℝ p μ))
      atTop (nhds (hg_mem.toLp g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hev_I : ∀ᶠ k in atTop,
        essSupInvRestrict μ (V k) (iterCondWeight hm μ φ u (n k)) < ⊤ :=
      hW_inv.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    have hlim : Tendsto (fun k ↦ (ENNReal.ofReal Cg * μ (F \ V k) ^ (1 / p.toReal)).toReal)
        atTop (nhds 0) := by
      have hm_lim : Tendsto (fun k ↦ ENNReal.ofReal Cg * μ (F \ V k) ^ (1 / p.toReal))
          atTop (nhds 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul h_rpow_zero
          (Or.inr ENNReal.ofReal_ne_top)
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm_lim
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [hev_I] with k hI
    have hspec := (right_inverse_memLp_and_bound hm μ hp_top hφ hφ_meas hsub hu hu_loc (hM (n k))
      (hV k).1 (hV k).2 hF_fin hg_meas hCg_nn hCg hI).choose_spec
    have hgk_eq : gk k = (right_inverse_memLp_and_bound hm μ hp_top hφ hφ_meas hsub hu hu_loc
        (hM (n k)) (hV k).1 (hV k).2 hF_fin hg_meas hCg_nn hCg hI).choose := by
      simp only [gk, hI, ↓reduceDIte]
    rw [hgk_eq, Lp.norm_def]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le)
        ((measure_mono Set.sdiff_subset).trans_lt hF_fin).ne)) ?_
    have hae : ((((T ^ (n k))
        ((right_inverse_memLp_and_bound hm μ hp_top hφ hφ_meas hsub hu hu_loc (hM (n k))
          (hV k).1 (hV k).2 hF_fin hg_meas hCg_nn hCg hI).choose : Lp ℝ p μ) -
        hg_mem.toLp g) : Lp ℝ p μ) : X → ℝ) =ᵐ[μ] fun x ↦ (V k).indicator g x - g x := by
      filter_upwards [Lp.coeFn_sub _ (hg_mem.toLp g), hspec.2, hg_mem.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    exact (eLpNorm_congr_ae hae).le.trans
      (eLpNorm_indicator_sub_le hm hp_top hCg hg_supp hF_meas (hV k).1 hg_meas)
  refine ⟨w, ?_, ?_⟩
  · have h1 : Tendsto (fun k ↦ (fk k : Lp ℝ p μ) + (gk k : Lp ℝ p μ))
        atTop (nhds (hf_mem.toLp f + 0)) := hfk_tend.add hgk_tend
    simpa only [add_zero, w, Submodule.coe_add] using h1
  · have h2 : Tendsto (fun k ↦ (T ^ (n k)) (fk k : Lp ℝ p μ) + (T ^ (n k)) (gk k : Lp ℝ p μ))
        atTop (nhds (0 + hg_mem.toLp g)) := hTfk_tend.add hTgk_tend
    simpa only [zero_add, w, Submodule.coe_add, map_add] using h2

end MixingCore

end Papers.arxiv_2211_07939
