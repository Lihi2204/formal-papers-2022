module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Lifting-based variational multiclass segmentation
   algorithm: design, convergence analysis, and implementation with applications in medical
   imaging", arXiv:2202.04680 (v1), https://arxiv.org/abs/2202.04680. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2202_04680.Defs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Topology.Instances.ENNReal

/-!
# Rellich-Type BV Compactness and Reduced Segmentation Formulation

Formalizes Section 2.1 (TV lower semicontinuity and Lemma 2.1 `\label{lem:rellich}`) and
Section 2.2 (explicit partial minimization `(2.2)`–`(2.3)`, Lemma 2.2 `\label{lem:partial}`, and
equivalence Lemma 2.3 `\label{lem:equiv}`) of Gruber et al. (`arXiv:2202.04680v1`).

## Main declarations

* `Papers.arxiv_2202_04680.exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm`,
  `Papers.arxiv_2202_04680.mem_admissibleSet_of_tendsto_L1`, and
  `Papers.arxiv_2202_04680.tvRegularizer_le_liminf_of_tendsto_L1`.
* `Papers.arxiv_2202_04680.rellich_compactness`: Lemma 2.1.
* `Papers.arxiv_2202_04680.channelMeanSet`, `Papers.arxiv_2202_04680.optimalConstantsSet`,
  `Papers.arxiv_2202_04680.canonicalChannelMean`, and
  `Papers.arxiv_2202_04680.boundedOptimalConstants`.
* `Papers.arxiv_2202_04680.argmin_segmentationEnergy_snd`: Lemma 2.2.
* `Papers.arxiv_2202_04680.mem_argmin_segmentationEnergy_iff`: Lemma 2.3.

## Source correspondence & errata

* `main.tex`, lines 300–372. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04680

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

/-! ### Almost-everywhere subsequences, `L¹`-closedness of `𝔸`, and TV lower semicontinuity -/

section GeneralMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

private theorem exists_subseq_ae_tendsto_aux :
    ∀ (K : ℕ) (u : ℕ → Fin K → BV μ Ω) (v : Fin K → BV μ Ω),
      (∀ k, Tendsto (fun n ↦ (u n k).toL1) atTop (𝓝 (v k).toL1)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ.restrict Ω, ∀ k,
        Tendsto (fun m ↦ (u (σ m) k : E → ℝ) x) atTop (𝓝 ((v k : E → ℝ) x))
  | 0, _, _, _ => ⟨id, strictMono_id, Eventually.of_forall fun _ k ↦ Fin.elim0 k⟩
  | K + 1, u, v, hch => by
    obtain ⟨σ₁, hσ₁, hae₁⟩ := exists_subseq_ae_tendsto_aux K
      (fun n k ↦ u n k.castSucc) (fun k ↦ v k.castSucc) (fun k ↦ hch k.castSucc)
    obtain ⟨σ₂, hσ₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((hch (Fin.last K)).comp hσ₁.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨σ₁ ∘ σ₂, hσ₁.comp hσ₂, ?_⟩
    filter_upwards [hae₁, hae₂] with x hx₁ hx₂ k
    exact Fin.lastCases hx₂ (fun j ↦ (hx₁ j).comp hσ₂.tendsto_atTop) k

/-- From `L¹(Ω)^K` convergence `u_n → v`, extract a common subsequence converging a.e. on `Ω`. -/
theorem exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm {K : ℕ}
    {u : ℕ → Fin K → BV μ Ω} {v : Fin K → BV μ Ω}
    (hlim : Tendsto (fun n ↦ bvTupleL1Norm (u n - v)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ.restrict Ω, ∀ k,
      Tendsto (fun m ↦ (u (σ m) k : E → ℝ) x) atTop (𝓝 ((v k : E → ℝ) x)) :=
  exists_subseq_ae_tendsto_aux K u v (tendsto_bvTupleL1Norm_sub_zero_iff.mp hlim)

private theorem tendsto_finset_sum_atTop {α : Type*} (s : Finset α) {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a ∈ s, f n a) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- The admissible set `𝔸 ⊆ BV(Ω)^K` is closed under componentwise `L¹(Ω)` convergence. -/
theorem mem_admissibleSet_of_tendsto_L1 {K : ℕ} {u : ℕ → Fin K → BV μ Ω} {v : Fin K → BV μ Ω}
    (hu : ∀ n, u n ∈ admissibleSet μ Ω K)
    (hlim : Tendsto (fun n ↦ bvTupleL1Norm (u n - v)) atTop (𝓝 0)) :
    v ∈ admissibleSet μ Ω K := by
  obtain ⟨σ, _, hae_lim⟩ := exists_subseq_ae_tendsto_of_tendsto_bvTupleL1Norm hlim
  have hae_nn : ∀ᵐ x ∂μ.restrict Ω, ∀ m k, 0 ≤ (u (σ m) k : E → ℝ) x := by
    rw [eventually_countable_forall]; intro m; rw [eventually_all]; intro k
    exact (ae_nonneg_and_le_one_of_mem_admissibleSet (hu (σ m)) k).mono fun _ hx ↦ hx.1
  have hae_sum := eventually_countable_forall.mpr fun m ↦ (mem_admissibleSet_iff.mp (hu (σ m))).2
  have hv_ae : ∀ᵐ x ∂μ.restrict Ω,
      (∀ k, 0 ≤ (v k : E → ℝ) x) ∧ ∑ k, (v k : E → ℝ) x ≤ 1 := by
    filter_upwards [hae_lim, hae_nn, hae_sum] with x hxlim hxnn hxsum
    exact ⟨fun k ↦ ge_of_tendsto' (hxlim k) (fun m ↦ hxnn m k),
      le_of_tendsto' (tendsto_finset_sum_atTop Finset.univ fun k _ ↦ hxlim k) hxsum⟩
  rw [mem_admissibleSet_iff]
  refine ⟨fun k ↦ (BV.coeFn_le (u := 0) (v := v k)).mp ?_, hv_ae.mono fun _ hx ↦ hx.2⟩
  filter_upwards [BV.coeFn_zero (μ := μ) (Ω := Ω), hv_ae] with x hx0 hx
  exact hx0.symm ▸ hx.1 k

private theorem totalVariationOn_le_liminf_of_tendsto_L1 {u : ℕ → BV μ Ω} {v : BV μ Ω}
    (hlim : Tendsto (fun n ↦ (u n).toL1) atTop (𝓝 v.toL1)) :
    totalVariationOn μ Ω v ≤ liminf (fun n ↦ totalVariationOn μ Ω (u n)) atTop := by
  refine totalVariationOn_le_liminf
    (Eventually.of_forall fun n ↦ (u n).integrableOn.locallyIntegrableOn)
    v.integrableOn.locallyIntegrableOn fun K_c _ hKΩ ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.mp hlim) (fun _ ↦ zero_le) fun n ↦ ?_
  rw [L1.edist_def]
  simpa only [eDist_eq_eNorm_sub] using (lintegral_mono_set hKΩ :
    (∫⁻ x in K_c, ‖(u n : E → ℝ) x - (v : E → ℝ) x‖ₑ ∂μ) ≤
      ∫⁻ x in Ω, ‖(u n : E → ℝ) x - (v : E → ℝ) x‖ₑ ∂μ)

private theorem sum_liminf_le_liminf_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℝ≥0∞) :
    ∑ a ∈ s, liminf (f a) atTop ≤ liminf (fun n ↦ ∑ a ∈ s, f a n) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (by gcongr : liminf (f a) atTop + ∑ b ∈ s, liminf (f b) atTop ≤
      liminf (f a) atTop + liminf (fun n ↦ ∑ b ∈ s, f b n) atTop).trans
      (ENNReal.le_liminf_add _ _)

/-- Unconditional `ℝ≥0∞`-valued lower semicontinuity of `𝒬` under `L¹(Ω)^K` convergence. -/
theorem ofReal_tvRegularizer_le_liminf_of_tendsto_L1 {K : ℕ}
    {u : ℕ → Fin K → BV μ Ω} {v : Fin K → BV μ Ω}
    (hlim : Tendsto (fun n ↦ bvTupleL1Norm (u n - v)) atTop (𝓝 0)) :
    ENNReal.ofReal (tvRegularizer v) ≤
      liminf (fun n ↦ ENNReal.ofReal (tvRegularizer (u n))) atTop := by
  have hch := tendsto_bvTupleL1Norm_sub_zero_iff.mp hlim
  rw [ofReal_tvRegularizer]; simp_rw [ofReal_tvRegularizer]
  exact (Finset.sum_le_sum fun k _ ↦ totalVariationOn_le_liminf_of_tendsto_L1 (hch k)).trans
    (sum_liminf_le_liminf_sum Finset.univ fun k n ↦ totalVariationOn μ Ω (u n k))

/-- Real-valued lower semicontinuity `𝒬(v) ≤ liminf_{n → ∞} 𝒬(u_n)` under `L¹(Ω)^K` convergence
when `(𝒬(u_n))_n` is uniformly bounded above. -/
theorem tvRegularizer_le_liminf_of_tendsto_L1 {K : ℕ} {u : ℕ → Fin K → BV μ Ω} {v : Fin K → BV μ Ω}
    (hlim : Tendsto (fun n ↦ bvTupleL1Norm (u n - v)) atTop (𝓝 0))
    (hbdd : ∃ B : ℝ, ∀ n, tvRegularizer (u n) ≤ B) :
    tvRegularizer v ≤ liminf (fun n ↦ tvRegularizer (u n)) atTop := by
  rcases hbdd with ⟨B, hB⟩
  set lR := liminf (fun n ↦ tvRegularizer (u n)) atTop
  have hbddAbove : BddAbove {x : ℝ | ∀ᶠ n in atTop, x ≤ tvRegularizer (u n)} :=
    ⟨B, fun x hx ↦ let ⟨n, hn⟩ := (hx.and (Eventually.of_forall hB)).exists; hn.1.trans hn.2⟩
  have hlR_nn : 0 ≤ lR :=
    le_csSup hbddAbove (Eventually.of_forall fun n ↦ tvRegularizer_nonneg (u n))
  have hliminf_le : liminf (fun n ↦ ENNReal.ofReal (tvRegularizer (u n))) atTop ≤
      ENNReal.ofReal lR := sSup_le fun a ha ↦ by
    obtain ⟨n, hn⟩ := (ha.and (Eventually.of_forall hB)).exists
    have ha_top : a ≠ ∞ := ((hn.1.trans (ENNReal.ofReal_le_ofReal hn.2)).trans_lt
      ENNReal.ofReal_lt_top).ne
    have ha_le : a.toReal ≤ lR := le_csSup hbddAbove (ha.mono fun m hm ↦ by
      have hle := (ENNReal.toReal_le_toReal ha_top ENNReal.ofReal_ne_top).mpr hm
      rwa [ENNReal.toReal_ofReal (tvRegularizer_nonneg (u m))] at hle)
    exact (ENNReal.ofReal_toReal ha_top).symm.trans_le (ENNReal.ofReal_le_ofReal ha_le)
  exact (ENNReal.ofReal_le_ofReal_iff hlR_nn).mp
    ((ofReal_tvRegularizer_le_liminf_of_tendsto_L1 hlim).trans hliminf_le)

/-- Uniform upper bounds on `𝒬(u_n)` pass to `L¹(Ω)^K` limits. -/
theorem tvRegularizer_le_of_tendsto_L1 {K : ℕ} {u : ℕ → Fin K → BV μ Ω} {v : Fin K → BV μ Ω}
    {B : ℝ} (hlim : Tendsto (fun n ↦ bvTupleL1Norm (u n - v)) atTop (𝓝 0))
    (hB : ∀ n, tvRegularizer (u n) ≤ B) : tvRegularizer v ≤ B :=
  (tvRegularizer_le_liminf_of_tendsto_L1 hlim ⟨B, hB⟩).trans
    (csSup_le ⟨0, Eventually.of_forall fun n ↦ tvRegularizer_nonneg (u n)⟩
      fun _ hx ↦ let ⟨n, hn⟩ := hx.exists; hn.trans (hB n))

end GeneralMeasure

/-! ### Lemma 2.1: Rellich-type compactness in `BV(Ω)^K` -/

private theorem setLIntegral_le_add_sdiff {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {s t : Set X} (hst : s ⊆ t) (g : X → ℝ≥0∞) :
    ∫⁻ x in t, g x ∂ν ≤ (∫⁻ x in s, g x ∂ν) + ∫⁻ x in t \ s, g x ∂ν :=
  (by rw [union_sdiff_cancel hst] : ∫⁻ x in t, g x ∂ν = ∫⁻ x in s ∪ (t \ s), g x ∂ν).trans_le
    (lintegral_union_le g s (t \ s))

section RellichCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem single_channel_bv_compactness (hΩ : Bornology.IsBounded (Ω : Set E))
    {w : ℕ → BV μ Ω} {B : ℝ≥0}
    (hw_bd : ∀ n, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (w n : E → ℝ) x ∧ (w n : E → ℝ) x ≤ 1)
    (hw_tv : ∀ n, totalVariationOn μ Ω (w n) ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : BV μ Ω),
      StrictMono φ ∧ Tendsto (fun j ↦ (w (φ j)).toL1) atTop (𝓝 v.toL1) := by
  have hμΩ : μ Ω < ∞ := hΩ.measure_lt_top
  let M : ℝ≥0 := (μ Ω).toNNReal + B
  have hL1_le : ∀ n, ∫⁻ x in Ω, ‖(w n : E → ℝ) x‖ₑ ∂μ ≤ M := fun n ↦ by
    have hae : ∀ᵐ x ∂μ.restrict Ω, ‖(w n : E → ℝ) x‖ₑ ≤ 1 := (hw_bd n).mono fun _ hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1]; exact ENNReal.ofReal_le_one.mpr hx.2
    exact (lintegral_mono_ae hae).trans ((setLIntegral_one _).trans_le
      ((ENNReal.coe_toNNReal hμΩ.ne).symm.trans_le (ENNReal.coe_le_coe.mpr le_self_add)))
  obtain ⟨v₀, hv₀_loc, φ, hφ, hK_lim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (u := fun n ↦ (w n : E → ℝ)) (fun n ↦ (w n).integrableOn.aestronglyMeasurable)
      (fun K_c _ hKΩ ↦ ⟨Ω, hKΩ, le_rfl, M, fun n ↦ ⟨hL1_le n,
        (hw_tv n).trans (ENNReal.coe_le_coe.mpr le_add_self)⟩⟩)
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨L, hLc, hLΩ, hLmono, hLsup⟩ :=
    Ω.isOpen.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  have hLiUnion : ⋃ m, L m = (Ω : Set E) := Subset.antisymm (iUnion_subset hLΩ) fun x hx ↦
    let ⟨m, hm⟩ := hLsup {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    mem_iUnion.mpr ⟨m, hm (mem_singleton x)⟩
  have hLm_meas : ∀ m, MeasurableSet (L m) := fun m ↦ (hLc m).isClosed.measurableSet
  have hv₀_m : ∀ m, IntegrableOn v₀ (L m) μ := fun m ↦
    (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mp hv₀_loc (L m) (hLΩ m) (hLc m)
  have hv₀_bd : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ v₀ x ∧ v₀ x ≤ 1 := by
    rw [← hLiUnion, ae_restrict_iUnion_iff]; intro m
    have heLp := (hK_lim (L m) (hLc m) (hLΩ m)).congr fun j ↦ (eLpNorm_one_eq_lintegral_eNorm
      (((w (φ j)).integrableOn.mono_set (hLΩ m)).aestronglyMeasurable.sub
        (hv₀_m m).aestronglyMeasurable)).symm
    obtain ⟨ψ, _, hae_ψ⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp).exists_seq_tendsto_ae
    have hw_m := eventually_countable_forall.mpr fun r ↦
      ae_mono (Measure.restrict_mono (hLΩ m) le_rfl) (hw_bd (φ (ψ r)))
    filter_upwards [hae_ψ, hw_m] with x hlim_x hbd_x
    exact ⟨ge_of_tendsto' hlim_x (fun r ↦ (hbd_x r).1),
      le_of_tendsto' hlim_x (fun r ↦ (hbd_x r).2)⟩
  have hv₀_int : IntegrableOn v₀ Ω μ := ⟨by
      rw [← hLiUnion]
      exact aestronglyMeasurable_iUnion_iff.mpr fun m ↦ (hv₀_m m).aestronglyMeasurable,
    (lintegral_mono_ae (hv₀_bd.mono fun _ hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1]
      exact ENNReal.ofReal_le_one.mpr hx.2)).trans_lt ((setLIntegral_one _).trans_lt hμΩ)⟩
  have hdiff_tendsto : Tendsto (fun m ↦ μ ((Ω : Set E) \ L m)) atTop (𝓝 0) := by
    have hμL : Tendsto (fun m ↦ μ (L m)) atTop (𝓝 (μ Ω)) :=
      hLiUnion ▸ tendsto_measure_iUnion_atTop hLmono
    simp_rw [fun m ↦ measure_sdiff (hLΩ m) (hLm_meas m).nullMeasurableSet
      ((measure_mono (hLΩ m)).trans_lt hμΩ).ne]
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hμL (Or.inl hμΩ.ne)
  have hglob_lim : Tendsto (fun j ↦ ∫⁻ x in Ω, ‖(w (φ j) : E → ℝ) x - v₀ x‖ₑ ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_le_liminf_of_limsup_le zero_le (ge_of_tendsto' hdiff_tendsto fun m ↦ ?_)
    have hpoint_le : ∀ j, ∫⁻ x in Ω, ‖(w (φ j) : E → ℝ) x - v₀ x‖ₑ ∂μ ≤
        (∫⁻ x in L m, ‖(w (φ j) : E → ℝ) x - v₀ x‖ₑ ∂μ) + μ ((Ω : Set E) \ L m) := fun j ↦ by
      refine (setLIntegral_le_add_sdiff (hLΩ m) _).trans ?_; gcongr
      have hsubΩ : (Ω : Set E) \ L m ⊆ (Ω : Set E) := sdiff_subset
      have hae_diff : ∀ᵐ x ∂μ.restrict ((Ω : Set E) \ L m), ‖(w (φ j) : E → ℝ) x - v₀ x‖ₑ ≤ 1 := by
        filter_upwards [ae_mono (Measure.restrict_mono hsubΩ le_rfl) (hw_bd (φ j)),
          ae_mono (Measure.restrict_mono hsubΩ le_rfl) hv₀_bd] with x hwx hvx
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact (lintegral_mono_ae hae_diff).trans_eq (setLIntegral_one _)
    have hrhs_lim : Tendsto
        (fun j ↦ (∫⁻ x in L m, ‖(w (φ j) : E → ℝ) x - v₀ x‖ₑ ∂μ) + μ ((Ω : Set E) \ L m))
        atTop (𝓝 (μ ((Ω : Set E) \ L m))) := by
      simpa using (hK_lim (L m) (hLc m) (hLΩ m)).add tendsto_const_nhds
    exact (limsup_le_limsup (Eventually.of_forall hpoint_le)).trans_eq hrhs_lim.limsup_eq
  let v₀_L1 : E →₁[μ.restrict Ω] ℝ := hv₀_int.integrable.toL1 v₀
  have htoL1_lim : Tendsto (fun j ↦ (w (φ j)).toL1) atTop (𝓝 v₀_L1) := by
    rw [tendsto_iff_edist_tendsto_0]; refine hglob_lim.congr fun j ↦ ?_
    symm; rw [L1.edist_def]; refine lintegral_congr_ae ?_
    filter_upwards [hv₀_int.integrable.coeFn_toL1] with x hx
    rw [eDist_eq_eNorm_sub]
    change ‖(w (φ j) : E → ℝ) x - (v₀_L1 : E → ℝ) x‖ₑ = ‖(w (φ j) : E → ℝ) x - v₀ x‖ₑ; rw [hx]
  have htv_v₀_L1 : totalVariationOn μ Ω v₀_L1 ≤ B := totalVariationOn_le_of_tendsto_L1 htoL1_lim
    (Eventually.of_forall fun j ↦ hw_tv (φ j)).frequently
  have hv₀_bv : MemBV μ Ω v₀ := memBV_iff.mpr ⟨hv₀_int, by
    rw [← totalVariationOn_congr_ae hv₀_int.integrable.coeFn_toL1]
    exact htv_v₀_L1.trans_lt ENNReal.coe_lt_top⟩
  exact ⟨φ, BV.ofFunction v₀ hv₀_bv, hφ, (BV.toL1_ofFunction v₀ hv₀_bv).symm ▸ htoL1_lim⟩

private theorem tuple_bv_compactness (hΩ : Bornology.IsBounded (Ω : Set E)) {B : ℝ≥0} :
    ∀ (K : ℕ) (u : ℕ → Fin K → BV μ Ω),
      (∀ n k, ∀ᵐ x ∂μ.restrict Ω, 0 ≤ (u n k : E → ℝ) x ∧ (u n k : E → ℝ) x ≤ 1) →
      (∀ n k, totalVariationOn μ Ω (u n k) ≤ B) →
      ∃ (τ : ℕ → ℕ) (v : Fin K → BV μ Ω),
        StrictMono τ ∧ Tendsto (fun j ↦ bvTupleL1Norm (u (τ j) - v)) atTop (𝓝 0)
  | 0, _, _, _ => ⟨id, Fin.elim0, strictMono_id, by simp [bvTupleL1Norm_def]⟩
  | K + 1, u, hu_bd, hu_tv => by
    obtain ⟨τ₁, v₁, hτ₁, hlim₁⟩ := tuple_bv_compactness hΩ K
      (fun n k ↦ u n k.castSucc) (fun n k ↦ hu_bd n k.castSucc) (fun n k ↦ hu_tv n k.castSucc)
    have hch₁ := tendsto_bvTupleL1Norm_sub_zero_iff.mp hlim₁
    obtain ⟨τ₂, v_last, hτ₂, hlim_last⟩ := single_channel_bv_compactness hΩ
      (w := fun j ↦ u (τ₁ j) (Fin.last K)) (B := B)
      (fun j ↦ hu_bd (τ₁ j) (Fin.last K)) (fun j ↦ hu_tv (τ₁ j) (Fin.last K))
    refine ⟨τ₁ ∘ τ₂, Fin.lastCases v_last v₁, hτ₁.comp hτ₂,
      tendsto_bvTupleL1Norm_sub_zero_iff.mpr fun k ↦ Fin.lastCases ?_ ?_ k⟩
    · simp only [Fin.lastCases_last]; exact hlim_last
    · intro j; simp only [Fin.lastCases_castSucc]; exact (hch₁ j).comp hτ₂.tendsto_atTop

/-- Rellich-type `BV(Ω)^K` compactness on a bounded open domain `Ω` with nonnegative bound `0 ≤ C`:
every sequence `(u_n)_n` satisfying `i_𝔸(u_n) + 𝒬(u_n) ≤ C` has an `L¹(Ω)^K`-convergent
subsequence. -/
theorem rellich_compactness_of_nonneg (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {u : ℕ → Fin K → BV μ Ω} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n, admissibleIndicator (u n) + ENNReal.ofReal (tvRegularizer (u n)) ≤
      ENNReal.ofReal C) :
    ∃ (τ : ℕ → ℕ) (v : Fin K → BV μ Ω),
      StrictMono τ ∧ Tendsto (fun k ↦ bvTupleL1Norm (u (τ k) - v)) atTop (𝓝 0) := by
  let B : ℝ≥0 := ⟨C, hC⟩
  have hBC : ENNReal.ofReal C = (B : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC
  have hu_mem : ∀ n, u n ∈ admissibleSet μ Ω K := fun n ↦
    admissibleIndicator_lt_top_iff.mp ((le_self_add.trans (hbdd n)).trans_lt ENNReal.ofReal_lt_top)
  have hu_tv : ∀ n k, totalVariationOn μ Ω (u n k) ≤ B := fun n k ↦ by
    have hsum : ENNReal.ofReal (tvRegularizer (u n)) ≤ B := hBC ▸ (le_add_self.trans (hbdd n))
    rw [ofReal_tvRegularizer] at hsum
    exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans hsum
  exact tuple_bv_compactness hΩ K u
    (fun n k ↦ ae_nonneg_and_le_one_of_mem_admissibleSet (hu_mem n) k) hu_tv

/-- Rellich-type `BV(Ω)^K` compactness on a bounded open domain `Ω`: if `(u_n)_n` in `BV(Ω)^K`
satisfies `i_𝔸(u_n) + 𝒬(u_n) ≤ C` for `0 < C`, then a subsequence converges in `L¹(Ω)^K`. -/
theorem rellich_compactness (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {u : ℕ → Fin K → BV μ Ω} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ n, admissibleIndicator (u n) + ENNReal.ofReal (tvRegularizer (u n)) ≤
      ENNReal.ofReal C) :
    ∃ (τ : ℕ → ℕ) (v : Fin K → BV μ Ω),
      StrictMono τ ∧ Tendsto (fun k ↦ bvTupleL1Norm (u (τ k) - v)) atTop (𝓝 0) :=
  rellich_compactness_of_nonneg hΩ hC.le hbdd

/-- Rellich-type `BV(Ω)^K` compactness on a bounded open domain `Ω` with `0 ≤ C`, additionally
recording admissibility `v ∈ 𝔸` of the limit. -/
theorem rellich_compactness_admissible (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    {u : ℕ → Fin K → BV μ Ω} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ n, admissibleIndicator (u n) + ENNReal.ofReal (tvRegularizer (u n)) ≤
      ENNReal.ofReal C) :
    ∃ (τ : ℕ → ℕ) (v : Fin K → BV μ Ω),
      StrictMono τ ∧ v ∈ admissibleSet μ Ω K ∧
        Tendsto (fun k ↦ bvTupleL1Norm (u (τ k) - v)) atTop (𝓝 0) := by
  obtain ⟨τ, v, hτ, hlim⟩ := rellich_compactness_of_nonneg hΩ hC hbdd
  have hu_mem : ∀ k, u (τ k) ∈ admissibleSet μ Ω K := fun k ↦ admissibleIndicator_lt_top_iff.mp
    ((le_self_add.trans (hbdd (τ k))).trans_lt ENNReal.ofReal_lt_top)
  exact ⟨τ, v, hτ, mem_admissibleSet_of_tendsto_L1 hu_mem hlim, hlim⟩

/-- Rellich-type `BV(Ω)^K` compactness specialized to a bounded planar Lipschitz domain `S ⊆ ℝ²`
with `0 < C`. -/
theorem rellich_compactness_planar {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hLip : S.IsLipschitzDomain ℝ) (hS : Bornology.IsBounded S)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure] {K : ℕ}
    {u : ℕ → Fin K → BV μ (planarLipschitzOpens S hLip)} {C : ℝ} (hC : 0 < C)
    (hbdd : ∀ n, admissibleIndicator (u n) + ENNReal.ofReal (tvRegularizer (u n)) ≤
      ENNReal.ofReal C) :
    ∃ (τ : ℕ → ℕ) (v : Fin K → BV μ (planarLipschitzOpens S hLip)),
      StrictMono τ ∧ Tendsto (fun k ↦ bvTupleL1Norm (u (τ k) - v)) atTop (𝓝 0) :=
  rellich_compactness (by simpa only [coe_planarLipschitzOpens] using hS) hC hbdd

end RellichCompactness

/-! ### Reduced formulation: explicit prototype averages, Lemma 2.2, and Lemma 2.3 -/

section WeakChannelMeans

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- Optimal single-channel prototype set `𝒜(w, φ)`: equals `Set.univ` when `w = 0` a.e. on `Ω`,
and the singleton `{(∫_Ω |w| dμ)⁻¹ ∫_Ω φ w dμ}` otherwise. -/
def channelMeanSet (μ : Measure E) (Ω : Opens E) (w φ : E → ℝ) : Set ℝ :=
  @ite (Set ℝ) (w =ᵐ[μ.restrict Ω] 0) (Classical.propDecidable _) Set.univ
    {((∫ x in Ω, |w x| ∂μ)⁻¹ * ∫ x in Ω, φ x * w x ∂μ)}

theorem channelMeanSet_def (μ : Measure E) (Ω : Opens E) (w φ : E → ℝ) :
    channelMeanSet μ Ω w φ = @ite (Set ℝ) (w =ᵐ[μ.restrict Ω] 0) (Classical.propDecidable _)
      Set.univ {((∫ x in Ω, |w x| ∂μ)⁻¹ * ∫ x in Ω, φ x * w x ∂μ)} := by rfl

theorem channelMeanSet_of_ae_eq_zero {w : E → ℝ} (hw : w =ᵐ[μ.restrict Ω] 0) (φ : E → ℝ) :
    channelMeanSet μ Ω w φ = Set.univ := by classical simp [channelMeanSet, hw]

theorem channelMeanSet_of_not_ae_eq_zero {w : E → ℝ} (hw : ¬ (w =ᵐ[μ.restrict Ω] 0)) (φ : E → ℝ) :
    channelMeanSet μ Ω w φ = {((∫ x in Ω, |w x| ∂μ)⁻¹ * ∫ x in Ω, φ x * w x ∂μ)} := by
  classical simp [channelMeanSet, hw]

/-- Reformulation of `channelMeanSet` for `w ∈ L¹(Ω)` via `hw.integrable.toL1 w = 0` and
`‖hw.integrable.toL1 w‖⁻¹ * ∫_Ω φ w dμ`. -/
theorem channelMeanSet_eq_norm_toL1 {w : E → ℝ} (hw : IntegrableOn w Ω μ) (φ : E → ℝ) :
    channelMeanSet μ Ω w φ = @ite (Set ℝ) (hw.integrable.toL1 w = 0) (Classical.propDecidable _)
      Set.univ {(‖hw.integrable.toL1 w‖⁻¹ * ∫ x in Ω, φ x * w x ∂μ)} := by
  have hzero : (w =ᵐ[μ.restrict Ω] 0) ↔ hw.integrable.toL1 w = 0 := by
    rw [Lp.ext_iff]
    exact ⟨fun h ↦ (hw.integrable.coeFn_toL1.trans h).trans (Lp.coeFn_zero ℝ 1 (μ.restrict Ω)).symm,
      fun h ↦ hw.integrable.coeFn_toL1.symm.trans (h.trans (Lp.coeFn_zero ℝ 1 (μ.restrict Ω)))⟩
  have hnorm : ∫ x in Ω, |w x| ∂μ = ‖hw.integrable.toL1 w‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hw.integrable.coeFn_toL1.mono fun _ hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs])
  rw [channelMeanSet_def, propext hzero, hnorm]

/-- Canonical representative in `𝒜(w, φ)` selecting `0` when `w = 0` a.e. on `Ω`. -/
def canonicalChannelMean (μ : Measure E) (Ω : Opens E) (w φ : E → ℝ) : ℝ :=
  @ite ℝ (w =ᵐ[μ.restrict Ω] 0) (Classical.propDecidable _) 0
    ((∫ x in Ω, |w x| ∂μ)⁻¹ * ∫ x in Ω, φ x * w x ∂μ)

theorem canonicalChannelMean_def (μ : Measure E) (Ω : Opens E) (w φ : E → ℝ) :
    canonicalChannelMean μ Ω w φ = @ite ℝ (w =ᵐ[μ.restrict Ω] 0) (Classical.propDecidable _) 0
      ((∫ x in Ω, |w x| ∂μ)⁻¹ * ∫ x in Ω, φ x * w x ∂μ) := by rfl

theorem canonicalChannelMean_of_ae_eq_zero {w : E → ℝ} (hw : w =ᵐ[μ.restrict Ω] 0) (φ : E → ℝ) :
    canonicalChannelMean μ Ω w φ = 0 := by classical simp [canonicalChannelMean, hw]

theorem canonicalChannelMean_of_not_ae_eq_zero {w : E → ℝ} (hw : ¬ (w =ᵐ[μ.restrict Ω] 0))
    (φ : E → ℝ) :
    canonicalChannelMean μ Ω w φ = (∫ x in Ω, |w x| ∂μ)⁻¹ * ∫ x in Ω, φ x * w x ∂μ := by
  classical simp [canonicalChannelMean, hw]

theorem canonicalChannelMean_mem_channelMeanSet (w φ : E → ℝ) :
    canonicalChannelMean μ Ω w φ ∈ channelMeanSet μ Ω w φ := by
  classical by_cases hw : w =ᵐ[μ.restrict Ω] 0 <;> simp [canonicalChannelMean, channelMeanSet, hw]

/-- `L^∞` bound on the canonical weighted average for any integrable weight `w`. -/
theorem abs_canonicalChannelMean_le (φ : Lp ℝ ∞ (μ.restrict Ω)) {w : E → ℝ}
    (hw : IntegrableOn w Ω μ) : |canonicalChannelMean μ Ω w φ| ≤ ‖φ‖ := by
  by_cases hw0 : w =ᵐ[μ.restrict Ω] 0
  · simp [canonicalChannelMean_of_ae_eq_zero hw0, norm_nonneg]
  · rw [canonicalChannelMean_of_not_ae_eq_zero hw0]
    set W : ℝ := ∫ x in Ω, |w x| ∂μ
    have hW_nn : 0 ≤ W := integral_nonneg fun x ↦ abs_nonneg (w x)
    have hφ_bd : ∀ᵐ x ∂μ.restrict Ω, ‖(φ : E → ℝ) x‖ ≤ ‖φ‖ :=
      (ae_abs_le_norm_lp_top φ).mono fun _ hx ↦ by rwa [Real.norm_eq_abs]
    have hφw_int : IntegrableOn (fun x ↦ φ x * w x) Ω μ :=
      Integrable.bdd_mul hw (Lp.aestronglyMeasurable φ) hφ_bd
    have hnorm_le : |∫ x in Ω, φ x * w x ∂μ| ≤ ∫ x in Ω, |φ x * w x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x ↦ φ x * w x)
    have hpt_le : (fun x ↦ |φ x * w x|) ≤ᵐ[μ.restrict Ω] fun x ↦ ‖φ‖ * |w x| :=
      (ae_abs_le_norm_lp_top φ).mono fun x hx ↦
        (abs_mul (φ x) (w x)).trans_le (mul_le_mul_of_nonneg_right hx (abs_nonneg (w x)))
    have habs_int : |∫ x in Ω, φ x * w x ∂μ| ≤ ‖φ‖ * W := hnorm_le.trans
      ((integral_mono_ae hφw_int.norm (hw.norm.const_mul ‖φ‖) hpt_le).trans_eq
        (integral_const_mul ‖φ‖ _))
    by_cases hW0 : W = 0
    · simp [hW0, norm_nonneg]
    · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hW_nn)]
      exact (mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr hW_nn)).trans_eq
        (by rw [mul_comm ‖φ‖ W, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul])

/-- Single-channel quadratic minimization: for integrable `w ≥ 0` a.e. on `Ω` and `φ ∈ L^∞(Ω)`,
`argmin_c ∫_Ω (c - φ(x))² w(x) dμ(x) = 𝒜(w, φ)`. -/
theorem argminReal_integral_sq_sub_mul (φ : Lp ℝ ∞ (μ.restrict Ω)) {w : E → ℝ}
    (hw : IntegrableOn w Ω μ) (hw_nn : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ w x) :
    argminReal (fun c : ℝ ↦ ∫ x in Ω, (c - φ x) ^ 2 * w x ∂μ) = channelMeanSet μ Ω w φ := by
  by_cases hw0 : w =ᵐ[μ.restrict Ω] 0
  · rw [channelMeanSet_of_ae_eq_zero hw0]
    have hzero : ∀ c : ℝ, ∫ x in Ω, (c - φ x) ^ 2 * w x ∂μ = 0 := fun c ↦ by
      have hae : (fun x ↦ (c - φ x) ^ 2 * w x) =ᵐ[μ.restrict Ω] 0 :=
        hw0.mono fun x hx ↦ by simp at hx; simp [hx]
      simpa using integral_congr_ae hae
    ext c; simp [mem_argminReal_iff, hzero]
  · rw [channelMeanSet_of_not_ae_eq_zero hw0]
    set W : ℝ := ∫ x in Ω, |w x| ∂μ; set P : ℝ := ∫ x in Ω, φ x * w x ∂μ
    set Q : ℝ := ∫ x in Ω, (φ x) ^ 2 * w x ∂μ; set m : ℝ := W⁻¹ * P
    have hW_eq : ∫ x in Ω, w x ∂μ = W :=
      integral_congr_ae (hw_nn.mono fun _ hx ↦ (abs_of_nonneg hx).symm)
    have hW_pos : 0 < W := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ abs_nonneg (w x)) hw.norm]
      by_contra hnot
      have hmeas0 := le_antisymm (not_lt.mp hnot) zero_le
      apply hw0; rw [Filter.EventuallyEq, ae_iff]
      convert hmeas0 using 2; ext x; simp [Function.mem_support]
    have hφ_bd : ∀ᵐ x ∂μ.restrict Ω, ‖(φ : E → ℝ) x‖ ≤ ‖φ‖ :=
      (ae_abs_le_norm_lp_top φ).mono fun _ hx ↦ by rwa [Real.norm_eq_abs]
    have hφw_int : IntegrableOn (fun x ↦ φ x * w x) Ω μ :=
      Integrable.bdd_mul hw (Lp.aestronglyMeasurable φ) hφ_bd
    have hφ2w_int : IntegrableOn (fun x ↦ (φ x) ^ 2 * w x) Ω μ := by
      simpa using integrableOn_sq_sub_mul_of_integrableOn φ hw 0
    have hexpand : ∀ c : ℝ,
        ∫ x in Ω, (c - φ x) ^ 2 * w x ∂μ = c ^ 2 * W - 2 * c * P + Q := fun c ↦ by
      have hint1 : IntegrableOn (fun x ↦ c ^ 2 * w x) Ω μ := hw.const_mul (c ^ 2)
      have hint2 : IntegrableOn (fun x ↦ 2 * c * (φ x * w x)) Ω μ := hφw_int.const_mul (2 * c)
      have hint12 : IntegrableOn (fun x ↦ c ^ 2 * w x - 2 * c * (φ x * w x)) Ω μ := hint1.sub hint2
      have hpt : (fun x ↦ (c - φ x) ^ 2 * w x) =
          fun x ↦ (c ^ 2 * w x - 2 * c * (φ x * w x)) + (φ x) ^ 2 * w x := by ext x; ring
      rw [hpt, integral_add hint12 hφ2w_int, integral_sub hint1 hint2,
        integral_const_mul, integral_const_mul, hW_eq]
    have hWm : W * m = P := by dsimp [m]; rw [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul]
    have hdiff : ∀ c : ℝ, (∫ x in Ω, (c - φ x) ^ 2 * w x ∂μ) -
        (∫ x in Ω, (m - φ x) ^ 2 * w x ∂μ) = W * (c - m) ^ 2 := fun c ↦ by
      rw [hexpand c, hexpand m, ← hWm]; ring
    ext c; rw [mem_argminReal_iff, mem_singleton_iff]
    refine ⟨fun hc ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith [hc m, hdiff c]) hW_pos) (sq_nonneg _))), ?_⟩
    rintro rfl y; linarith [hdiff y, mul_nonneg hW_pos.le (sq_nonneg (y - m))]

end WeakChannelMeans

section BVChannelMeans

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

/-- Reformulation of `channelMeanSet` for `w : BV μ Ω` in terms of `w = 0` and `‖w.toL1‖`. -/
theorem channelMeanSet_bv_eq (w : BV μ Ω) (φ : E → ℝ) :
    channelMeanSet μ Ω w φ = @ite (Set ℝ) (w = 0) (Classical.propDecidable _) Set.univ
      {(‖w.toL1‖⁻¹ * ∫ x in Ω, φ x * (w : E → ℝ) x ∂μ)} := by
  have hzero : ((w : E → ℝ) =ᵐ[μ.restrict Ω] 0) ↔ w = 0 := by
    rw [BV.ext_iff]; exact ⟨fun h ↦ h.trans BV.coeFn_zero.symm, fun h ↦ h.trans BV.coeFn_zero⟩
  have hnorm : ∫ x in Ω, |(w : E → ℝ) x| ∂μ = ‖w.toL1‖ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm)
  rw [channelMeanSet_def, propext hzero, hnorm]

/-- Product set `𝒞(u, φ)` of optimal prototypes `(a, b) ∈ ℝ^K × ℝ^K` satisfying
`a_k ∈ 𝒜(u_k, φ_k)` and `b_k ∈ 𝒜(1 - u_k, φ_k)` for all `k`. -/
def optimalConstantsSet {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) : Set ((Fin K → ℝ) × (Fin K → ℝ)) :=
  {p | ∀ k, p.1 k ∈ channelMeanSet μ Ω (u k) (φ k) ∧
    p.2 k ∈ channelMeanSet μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k)}

theorem optimalConstantsSet_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) : optimalConstantsSet φ u =
      {p | ∀ k, p.1 k ∈ channelMeanSet μ Ω (u k) (φ k) ∧
        p.2 k ∈ channelMeanSet μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k)} := by rfl

@[simp]
theorem mem_optimalConstantsSet_iff {K : ℕ} {φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)}
    {u : Fin K → BV μ Ω} {p : (Fin K → ℝ) × (Fin K → ℝ)} :
    p ∈ optimalConstantsSet φ u ↔ ∀ k, p.1 k ∈ channelMeanSet μ Ω (u k) (φ k) ∧
      p.2 k ∈ channelMeanSet μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k) := by rfl

/-- Canonical `L^∞`-bounded selection `(a, b) ∈ 𝒞(u, φ)` choosing `0` on degenerate channels. -/
def boundedOptimalConstants {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) : (Fin K → ℝ) × (Fin K → ℝ) :=
  (fun k ↦ canonicalChannelMean μ Ω (u k) (φ k),
   fun k ↦ canonicalChannelMean μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k))

theorem boundedOptimalConstants_def {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) : boundedOptimalConstants φ u =
      (fun k ↦ canonicalChannelMean μ Ω (u k) (φ k),
       fun k ↦ canonicalChannelMean μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k)) := by rfl

@[simp]
theorem boundedOptimalConstants_fst {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) (k : Fin K) :
    (boundedOptimalConstants φ u).1 k = canonicalChannelMean μ Ω (u k) (φ k) := by rfl

@[simp]
theorem boundedOptimalConstants_snd {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) (k : Fin K) : (boundedOptimalConstants φ u).2 k =
      canonicalChannelMean μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k) := by rfl

/-- `boundedOptimalConstants φ u` always lies in `optimalConstantsSet φ u`. -/
theorem boundedOptimalConstants_mem {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω))
    (u : Fin K → BV μ Ω) : boundedOptimalConstants φ u ∈ optimalConstantsSet φ u := by
  rw [mem_optimalConstantsSet_iff]
  exact fun k ↦ ⟨canonicalChannelMean_mem_channelMeanSet (u k) (φ k),
    canonicalChannelMean_mem_channelMeanSet (fun x ↦ 1 - (u k : E → ℝ) x) (φ k)⟩

/-- Partial minimization of `ℰ_{φ; λ}(u, ·)` agrees with `argmin 𝒟_φ(u, ·)` for `u ∈ 𝔸`. -/
theorem argmin_segmentationEnergy_snd_eq_argmin_dataFidelity {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) :
    argminENNReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ segmentationEnergy φ lam u p.1 p.2) =
      argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) := by
  ext p; rw [mem_argminENNReal_iff, mem_argminReal_iff]
  have hfin : segmentationEnergy φ lam u p.1 p.2 ≠ ∞ :=
    ((segmentationEnergy_lt_top_iff φ lam).mpr hu).ne
  have ha_fin : ENNReal.ofReal (lam * tvRegularizer u) ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨fun ⟨_, h⟩ q ↦ ?_, fun h ↦ ⟨hfin, fun q ↦ ?_⟩⟩
  · have hq := h q
    rw [segmentationEnergy_def, segmentationEnergy_def, admissibleIndicator_of_mem hu,
      zero_add, ENNReal.add_le_add_iff_left ha_fin] at hq
    exact (ENNReal.ofReal_le_ofReal_iff
      (dataFidelity_nonneg_of_mem_admissibleSet φ hu q.1 q.2)).mp hq
  · rw [segmentationEnergy_def, segmentationEnergy_def, admissibleIndicator_of_mem hu, zero_add]
    gcongr; exact h q

/-- Evaluating `ℰ_{φ; λ}(u, ·)` at any partial minimizer of `𝒟_φ(u, ·)` yields `ℛ_{φ, λ}(u)`. -/
theorem reducedEnergy_eq_segmentationEnergy_of_mem_argmin_dataFidelity {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) {p : (Fin K → ℝ) × (Fin K → ℝ)}
    (hp : p ∈ argminReal (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u q.1 q.2)) :
    reducedEnergy φ lam u = segmentationEnergy φ lam u p.1 p.2 := by
  rw [← argmin_segmentationEnergy_snd_eq_argmin_dataFidelity φ lam hu] at hp
  rw [reducedEnergy_eq_iInf_segmentationEnergy]
  exact (apply_eq_iInf_of_mem_argminENNReal hp).symm

/-- Joint minimization equivalence: `(u, a, b)` minimizes `ℰ_{φ; λ}` iff `u` minimizes
`ℛ_{φ, λ}` and `(a, b)` minimizes `𝒟_φ(u, ·)`. -/
theorem mem_argmin_segmentationEnergy_iff {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} {a b : Fin K → ℝ} :
    (u, a, b) ∈ argminENNReal (fun q : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) ↦
        segmentationEnergy φ lam q.1 q.2.1 q.2.2) ↔
      u ∈ argminENNReal (reducedEnergy φ lam) ∧
        (a, b) ∈ argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) := by
  rw [mem_argminENNReal_iff, mem_argminENNReal_iff]
  constructor
  · rintro ⟨hfin, hmin⟩
    have hu : u ∈ admissibleSet μ Ω K := (segmentationEnergy_lt_top_iff φ lam).mp hfin.lt_top
    have hab : (a, b) ∈ argminReal
        (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) := by
      rw [← argmin_segmentationEnergy_snd_eq_argmin_dataFidelity φ lam hu, mem_argminENNReal_iff]
      exact ⟨hfin, fun p ↦ hmin (u, p.1, p.2)⟩
    have heq := reducedEnergy_eq_segmentationEnergy_of_mem_argmin_dataFidelity φ lam hu hab
    refine ⟨⟨heq.symm ▸ hfin, fun w ↦ ?_⟩, hab⟩
    rw [reducedEnergy_eq_iInf_segmentationEnergy φ lam w]
    exact le_iInf fun p ↦ heq ▸ hmin (w, p.1, p.2)
  · rintro ⟨⟨hu_fin, hu_min⟩, hab⟩
    have hu : u ∈ admissibleSet μ Ω K := (reducedEnergy_lt_top_iff φ lam).mp hu_fin.lt_top
    have heq := reducedEnergy_eq_segmentationEnergy_of_mem_argmin_dataFidelity φ lam hu hab
    exact ⟨heq ▸ hu_fin, fun q ↦ heq.symm.trans_le
      ((hu_min q.1).trans (reducedEnergy_le_segmentationEnergy φ lam q.1 q.2.1 q.2.2))⟩

end BVChannelMeans

section BoundedDomainPartial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- On a bounded domain `Ω`, `boundedOptimalConstants φ u` is bounded in each channel by `‖φ_k‖`. -/
theorem abs_boundedOptimalConstants_le (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {u : Fin K → BV μ Ω} (k : Fin K) :
    |(boundedOptimalConstants φ u).1 k| ≤ ‖φ k‖ ∧
      |(boundedOptimalConstants φ u).2 k| ≤ ‖φ k‖ :=
  ⟨abs_canonicalChannelMean_le (φ k) (u k).integrableOn,
    abs_canonicalChannelMean_le (φ k)
      ((integrableOn_const (hs := hΩ.measure_lt_top.ne)).sub (u k).integrableOn)⟩

/-- Explicit characterization `argmin 𝒟_φ(u, ·) = 𝒞(u, φ)` on a bounded domain `Ω` for `u ∈ 𝔸`. -/
theorem argmin_dataFidelity_eq_optimalConstantsSet (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) :
    argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) =
      optimalConstantsSet φ u := by
  let F₁ : Fin K → ℝ → ℝ := fun k c ↦ ∫ x in Ω, (c - φ k x) ^ 2 * (u k : E → ℝ) x ∂μ
  let F₂ : Fin K → ℝ → ℝ := fun k c ↦ ∫ x in Ω, (c - φ k x) ^ 2 * (1 - (u k : E → ℝ) x) ∂μ
  have h1u_int : ∀ k, IntegrableOn (fun x ↦ 1 - (u k : E → ℝ) x) Ω μ := fun k ↦
    (integrableOn_const (hs := hΩ.measure_lt_top.ne)).sub (u k).integrableOn
  have hsplit : ∀ (a b : Fin K → ℝ),
      dataFidelity φ u a b = ∑ k, (F₁ k (a k) + F₂ k (b k)) := fun a b ↦ by
    rw [dataFidelity_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [channelFidelity_def, integral_add
      (integrableOn_sq_sub_mul_of_integrableOn (φ k) (u k).integrableOn (a k))
      (integrableOn_sq_sub_mul_of_integrableOn (φ k) (h1u_int k) (b k))]
  have harg₁ : ∀ k, argminReal (F₁ k) = channelMeanSet μ Ω (u k) (φ k) := fun k ↦
    argminReal_integral_sq_sub_mul (φ k) (u k).integrableOn
      ((ae_nonneg_and_le_one_of_mem_admissibleSet hu k).mono fun _ hx ↦ hx.1)
  have harg₂ : ∀ k,
      argminReal (F₂ k) = channelMeanSet μ Ω (fun x ↦ 1 - (u k : E → ℝ) x) (φ k) := fun k ↦
    argminReal_integral_sq_sub_mul (φ k) (h1u_int k)
      ((ae_nonneg_and_le_one_of_mem_admissibleSet hu k).mono fun _ hx ↦ sub_nonneg.mpr hx.2)
  let p₀ := boundedOptimalConstants φ u
  have hp₀ : p₀ ∈ optimalConstantsSet φ u := boundedOptimalConstants_mem φ u
  ext p; rw [mem_argminReal_iff, mem_optimalConstantsSet_iff]
  constructor
  · intro hp
    have hle_sum : ∑ k, (F₁ k (p.1 k) + F₂ k (p.2 k)) ≤
        ∑ k, (F₁ k (p₀.1 k) + F₂ k (p₀.2 k)) := by simpa only [hsplit] using hp p₀
    have hp₀_min₁ : ∀ k y, F₁ k (p₀.1 k) ≤ F₁ k y := fun k ↦ by
      have hk1 := (hp₀ k).1; rwa [← harg₁ k, mem_argminReal_iff] at hk1
    have hp₀_min₂ : ∀ k y, F₂ k (p₀.2 k) ≤ F₂ k y := fun k ↦ by
      have hk2 := (hp₀ k).2; rwa [← harg₂ k, mem_argminReal_iff] at hk2
    have hle_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        F₁ k (p₀.1 k) + F₂ k (p₀.2 k) ≤ F₁ k (p.1 k) + F₂ k (p.2 k) := fun k _ ↦
      add_le_add (hp₀_min₁ k (p.1 k)) (hp₀_min₂ k (p.2 k))
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le hle_term).mp
      (le_antisymm (Finset.sum_le_sum hle_term) hle_sum)
    intro k
    have hk_eq := hterm_eq k (Finset.mem_univ k)
    have h₁_eq : F₁ k (p.1 k) = F₁ k (p₀.1 k) := by
      linarith [hp₀_min₁ k (p.1 k), hp₀_min₂ k (p.2 k), hk_eq]
    have h₂_eq : F₂ k (p.2 k) = F₂ k (p₀.2 k) := by
      linarith [hp₀_min₁ k (p.1 k), hp₀_min₂ k (p.2 k), hk_eq]
    rw [← harg₁ k, ← harg₂ k, mem_argminReal_iff, mem_argminReal_iff]
    exact ⟨fun y ↦ h₁_eq.trans_le (hp₀_min₁ k y), fun y ↦ h₂_eq.trans_le (hp₀_min₂ k y)⟩
  · intro hp q; simp only [hsplit]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := hp k; rw [← harg₁ k, ← harg₂ k, mem_argminReal_iff, mem_argminReal_iff] at hk
    exact add_le_add (hk.1 (q.1 k)) (hk.2 (q.2 k))

/-- For every `u ∈ 𝔸` on a bounded domain `Ω`, `argmin ℰ_{φ; λ}(u, ·)` is nonempty, equals
`argmin 𝒟_φ(u, ·)`, and equals `𝒞(u, φ)`. -/
theorem argmin_segmentationEnergy_snd (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) {u : Fin K → BV μ Ω}
    (hu : u ∈ admissibleSet μ Ω K) :
    (argminENNReal fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
        segmentationEnergy φ lam u p.1 p.2).Nonempty ∧
      argminENNReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ segmentationEnergy φ lam u p.1 p.2) =
        argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) ∧
      argminReal (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ dataFidelity φ u p.1 p.2) =
        optimalConstantsSet φ u := by
  have heq₁ := argmin_segmentationEnergy_snd_eq_argmin_dataFidelity φ lam hu
  have heq₂ := argmin_dataFidelity_eq_optimalConstantsSet hΩ φ hu
  exact ⟨heq₁.symm ▸ heq₂.symm ▸ ⟨boundedOptimalConstants φ u, boundedOptimalConstants_mem φ u⟩,
    heq₁, heq₂⟩

/-- For `u ∈ 𝔸` on a bounded domain `Ω` and `p ∈ 𝒞(u, φ)`, `ℛ_{φ, λ}(u) = ℰ_{φ; λ}(u, p)`. -/
theorem reducedEnergy_eq_segmentationEnergy_of_mem_optimalConstantsSet
    (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} (hu : u ∈ admissibleSet μ Ω K) {p : (Fin K → ℝ) × (Fin K → ℝ)}
    (hp : p ∈ optimalConstantsSet φ u) :
    reducedEnergy φ lam u = segmentationEnergy φ lam u p.1 p.2 := by
  rw [← argmin_dataFidelity_eq_optimalConstantsSet hΩ φ hu] at hp
  exact reducedEnergy_eq_segmentationEnergy_of_mem_argmin_dataFidelity φ lam hu hp

/-- On a bounded domain `Ω`, `(u, a, b)` minimizes `ℰ_{φ; λ}` iff `u` minimizes `ℛ_{φ, λ}` and
`(a, b) ∈ 𝒞(u, φ)`. -/
theorem mem_argmin_segmentationEnergy_iff_optimalConstantsSet
    (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ} (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ)
    {u : Fin K → BV μ Ω} {a b : Fin K → ℝ} :
    (u, a, b) ∈ argminENNReal (fun q : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) ↦
        segmentationEnergy φ lam q.1 q.2.1 q.2.2) ↔
      u ∈ argminENNReal (reducedEnergy φ lam) ∧ (a, b) ∈ optimalConstantsSet φ u := by
  rw [mem_argmin_segmentationEnergy_iff]
  exact and_congr_right fun hu_min ↦ by
    rw [argmin_dataFidelity_eq_optimalConstantsSet hΩ φ
      (argmin_reducedEnergy_subset_admissibleSet φ lam hu_min)]

/-- On a bounded domain `Ω`, existence of a joint minimizer of `ℰ_{φ; λ}` is equivalent to
existence of a minimizer of `ℛ_{φ, λ}`. -/
theorem nonempty_argmin_segmentationEnergy_iff (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℕ}
    (φ : Fin K → Lp ℝ ∞ (μ.restrict Ω)) (lam : ℝ) :
    (argminENNReal fun q : (Fin K → BV μ Ω) × (Fin K → ℝ) × (Fin K → ℝ) ↦
        segmentationEnergy φ lam q.1 q.2.1 q.2.2).Nonempty ↔
      (argminENNReal (reducedEnergy φ lam)).Nonempty := by
  refine ⟨fun ⟨⟨u, a, b⟩, hmin⟩ ↦ ⟨u, ((mem_argmin_segmentationEnergy_iff φ lam).mp hmin).1⟩,
    fun ⟨u, hu_min⟩ ↦ ⟨(u, (boundedOptimalConstants φ u).1, (boundedOptimalConstants φ u).2), ?_⟩⟩
  rw [mem_argmin_segmentationEnergy_iff_optimalConstantsSet hΩ]
  exact ⟨hu_min, boundedOptimalConstants_mem φ u⟩

end BoundedDomainPartial

end Papers.arxiv_2202_04680
