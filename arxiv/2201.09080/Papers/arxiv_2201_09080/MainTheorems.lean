module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfhard Hansen, "Compactness of integral
operators and uniform integrability on measure spaces", arXiv:2201.09080 (v1),
https://arxiv.org/abs/2201.09080. Original paper copyright (c) 2022 Wolfhard Hansen, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2201_09080.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Equivalence of Compact Weighted Integral Operators and Uniform Integrability

Section 2 of Wolfhard Hansen, *Compactness of integral operators and uniform integrability on
measure spaces* (`arXiv:2201.09080v1`): on an arbitrary measure space `(E, ℰ, μ)` with a jointly
measurable kernel `G : E → E → ℝ≥0∞` (without any `SFinite` assumption on `μ`), we establish that:
- `uniformIntegrableClass G μ ⊆ compactOperatorClass G μ` whenever `compactOperatorClass G μ`
  contains a strictly positive weight;
- `compactOperatorClass G μ ⊆ uniformIntegrableClass G μ` whenever `uniformIntegrableClass G μ`
  contains a strictly positive weight;
- consequently `compactOperatorClass G μ = uniformIntegrableClass G μ` when both classes contain
  strictly positive weights, together with kernel monotonicity `compactOperatorClass G μ ⊆
  compactOperatorClass G' μ` for `G' ≤ G` and the signed decomposition extension `q = q⁺ - q⁻` for
  measurable `EReal`-valued numerical functions.

We also exhibit concrete infinite-dimensional positive and negative benchmark weights on
`(ℕ, Measure.count)` with the diagonal kernel `natDiagKernel`.

## Main declarations
- `Papers.arxiv_2201_09080.uniformIntegrableClass_subset_compactOperatorClass`: inclusion
  `ℱ_ui(G) ⊆ ℱ_co(G)` given a strictly positive weight in `ℱ_co(G)`.
- `Papers.arxiv_2201_09080.compactOperatorClass_subset_uniformIntegrableClass`: inclusion
  `ℱ_co(G) ⊆ ℱ_ui(G)` given a strictly positive weight in `ℱ_ui(G)`.
- `Papers.arxiv_2201_09080.compactOperatorClass_eq_uniformIntegrableClass`: equality
  `ℱ_co(G) = ℱ_ui(G)` when both classes contain strictly positive weights.
- `Papers.arxiv_2201_09080.uniformIntegrableClass_mono_kernel`,
  `Papers.arxiv_2201_09080.add_kernel_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.compactOperatorClass_subset_of_le`: monotonicity and subadditivity in
  the kernel.
- `Papers.arxiv_2201_09080.posPartEReal`, `Papers.arxiv_2201_09080.negPartEReal`,
  `Papers.arxiv_2201_09080.coe_posPartEReal_sub_coe_negPartEReal`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_posPartEReal_and_negPartEReal_iff`: signed
  numerical function decomposition `q = q⁺ - q⁻` and equivalence of class membership.
- `Papers.arxiv_2201_09080.natDiagKernel`, `Papers.arxiv_2201_09080.natGeomWeight`,
  `Papers.arxiv_2201_09080.natGeomWeight_mem_uniformIntegrableClass`,
  `Papers.arxiv_2201_09080.natGeomWeight_mem_compactOperatorClass`,
  `Papers.arxiv_2201_09080.compactOperatorClass_natDiagKernel_eq`,
  `Papers.arxiv_2201_09080.const_one_notMem_uniformIntegrableClass_natDiagKernel`,
  `Papers.arxiv_2201_09080.const_one_notMem_compactOperatorClass_natDiagKernel`: concrete
  infinite-rank positive and negative witnesses on `(ℕ, Measure.count)`.

## Source correspondence
Corresponds to `arXiv:2201.09080v1`, Section 2 (lines 410–486):
- Theorem 2.1 (, lines 413–437):
  `Papers.arxiv_2201_09080.uniformIntegrableClass_subset_compactOperatorClass`.
- Theorem 2.2 (, lines 439–465):
  `Papers.arxiv_2201_09080.compactOperatorClass_subset_uniformIntegrableClass`.
- Corollary 2.3 (, lines 470–472):
  `Papers.arxiv_2201_09080.compactOperatorClass_eq_uniformIntegrableClass`.
- Kernel monotonicity and Corollary 2.4 (lines 474–479):
  `Papers.arxiv_2201_09080.uniformIntegrableClass_mono_kernel`,
  `Papers.arxiv_2201_09080.compactOperatorClass_subset_of_le`.
- Remark 2.5 (lines 481–485): `Papers.arxiv_2201_09080.posPartEReal`,
  `Papers.arxiv_2201_09080.negPartEReal`,
  `Papers.arxiv_2201_09080.coe_posPartEReal_sub_coe_negPartEReal`,
  `Papers.arxiv_2201_09080.mem_compactOperatorClass_posPartEReal_and_negPartEReal_iff`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09080
section MainResults
variable {E : Type*} [MeasurableSpace E]

private lemma exists_nat_mul_ge_of_pos_of_lt_top {a b : ℝ≥0∞} (ha : 0 < a) (hb : b < ⊤) :
    ∃ M : ℕ, b ≤ (M : ℝ≥0∞) * a := by
  by_cases ha_top : a = ⊤
  · refine ⟨1, ?_⟩
    rw [ha_top, Nat.cast_one, one_mul]
    exact le_top
  · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
    obtain ⟨M, hM⟩ := exists_nat_gt (b.toReal / a.toReal)
    refine ⟨M, ?_⟩
    have hle : b.toReal ≤ (M : ℝ) * a.toReal := (div_lt_iff₀ ha_pos).mp hM |>.le
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ ≤ ENNReal.ofReal ((M : ℝ) * a.toReal) := ENNReal.ofReal_le_ofReal hle
      _ = (M : ℝ≥0∞) * a := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
              ENNReal.ofReal_toReal ha_top]

/-- If `compactOperatorClass G μ` contains a strictly positive weight, then every weight in
`uniformIntegrableClass G μ` belongs to `compactOperatorClass G μ`. -/
theorem uniformIntegrableClass_subset_compactOperatorClass {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G))
    (hpos : ∃ q₀ ∈ compactOperatorClass G μ, ∀ x : E, 0 < q₀ x) :
    uniformIntegrableClass G μ ⊆ compactOperatorClass G μ := by
  intro q hq
  have hq_meas : Measurable q := (mem_uniformIntegrableClass G μ q).mp hq |>.1
  rw [mem_compactOperatorClass_iff_indicator_lt_top hG hq_meas]
  refine ⟨?_, kernelIntegral_indicator_top_of_mem_uniformIntegrableClass hq⟩
  let q₁ : E → ℝ≥0∞ := Set.indicator {y | q y < ⊤} q
  have hq₁_mem : q₁ ∈ uniformIntegrableClass G μ :=
    ((mem_uniformIntegrableClass_iff_indicator_lt_top hG hq_meas).mp hq).1
  have hq₁_meas : Measurable q₁ := (mem_uniformIntegrableClass G μ q₁).mp hq₁_mem |>.1
  have hq₁_lt_top : ∀ y : E, q₁ y < ⊤ := fun y ↦ by
    by_cases hy : q y < ⊤
    · simp [q₁, hy]
    · simp [q₁, hy]
  obtain ⟨q₀, hq₀_mem, hq₀_pos⟩ := hpos
  have hq₀_meas : Measurable q₀ := ((mem_compactOperatorClass G μ q₀).mp hq₀_mem).choose.measurable
  refine mem_compactOperatorClass_of_forall_decomp hG hq₁_meas fun ε hε ↦ ?_
  have hq₁_ui := ((mem_uniformIntegrableClass G μ q₁).mp hq₁_mem).2.2
  obtain ⟨g, hg_meas, hg_int, hg_tail⟩ :=
    exists_strict_lt_of_isUniformlyIntegrableSet hq₁_ui (half_pos hε)
  let A : ℕ → Set E := fun M ↦ {y | (M : ℝ≥0∞) * q₀ y < q₁ y}
  have hA_meas : ∀ M : ℕ, MeasurableSet (A M) := fun M ↦
    measurableSet_lt (hq₀_meas.const_mul _) hq₁_meas
  have hA_anti : Antitone A := fun m n hmn y (hy : (n : ℝ≥0∞) * q₀ y < q₁ y) ↦
    (mul_le_mul' (Nat.cast_le.mpr hmn) le_rfl).trans_lt hy
  let φ : ℕ → E → ℝ≥0∞ := fun M ↦ (A M).indicator g
  have hφ_meas : ∀ M : ℕ, Measurable (φ M) := fun M ↦ hg_meas.indicator (hA_meas M)
  have hφ_anti : Antitone φ := fun m n hmn y ↦ Set.indicator_le_indicator_of_subset (hA_anti hmn)
    (fun _ ↦ zero_le) y
  have hφ_fin : (∫⁻ y, φ 0 y ∂μ) ≠ ⊤ :=
    ((lintegral_mono (Set.indicator_le_self (A 0) g)).trans_lt hg_int).ne
  have hφ_inf : ∀ y : E, (⨅ M : ℕ, φ M y) = 0 := fun y ↦ by
    obtain ⟨M, hM⟩ := exists_nat_mul_ge_of_pos_of_lt_top (hq₀_pos y) (hq₁_lt_top y)
    have hyM : y ∉ A M := not_lt.mpr hM
    exact le_antisymm ((iInf_le (fun n ↦ φ n y) M).trans_eq (Set.indicator_of_notMem hyM g))
      zero_le
  have hinf_int : (⨅ M : ℕ, ∫⁻ y, φ M y ∂μ) = 0 := by
    rw [← lintegral_iInf hφ_meas hφ_anti hφ_fin]
    simp_rw [hφ_inf, lintegral_zero]
  have hpos_half : (0 : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_pos.mpr (half_pos hε)
  obtain ⟨M, hM_int⟩ := iInf_lt_iff.mp (hinf_int.trans_lt hpos_half)
  rw [lintegral_indicator (hA_meas M)] at hM_int
  let q' : E → ℝ≥0∞ := (A M)ᶜ.indicator q₁
  let q'' : E → ℝ≥0∞ := (A M).indicator q₁
  have hq'_meas : Measurable q' := hq₁_meas.indicator (hA_meas M).compl
  have hq''_meas : Measurable q'' := hq₁_meas.indicator (hA_meas M)
  have hq'_le : q' ≤ (M : ℝ≥0) • q₀ := fun y ↦ by
    by_cases hy : y ∈ A M
    · simp [q', hy]
    · have hle : q₁ y ≤ (M : ℝ≥0∞) * q₀ y := not_lt.mp hy
      simpa [q', hy, ENNReal.smul_def] using hle
  have hq'_mem : q' ∈ compactOperatorClass G μ :=
    mem_compactOperatorClass_of_le hG (smul_mem_compactOperatorClass (M : ℝ≥0) hq₀_mem)
      hq'_meas hq'_le
  refine ⟨q', hq'_mem, q'', hq''_meas, ?_, fun x ↦ ?_⟩
  · ext y; by_cases hy : y ∈ A M <;> simp [q₁, q', q'', hy]
  · let Ax : Set E := {y | g y < G x y * q₁ y}
    have hmul_x : Measurable (fun y ↦ G x y * q₁ y) :=
      (hG.comp (measurable_prodMk_left (x := x))).mul hq₁_meas
    have hAx_meas : MeasurableSet Ax := measurableSet_lt hg_meas hmul_x
    have hpt : ∀ y : E, G x y * q'' y ≤
        Ax.indicator (fun y ↦ G x y * q₁ y) y + (A M).indicator g y := fun y ↦ by
      by_cases hyA : y ∈ A M
      · rw [show q'' y = q₁ y from Set.indicator_of_mem hyA q₁]
        by_cases hyAx : y ∈ Ax
        · rw [Set.indicator_of_mem hyAx]
          exact le_self_add
        · have hle : G x y * q₁ y ≤ g y := not_lt.mp hyAx
          rw [Set.indicator_of_mem hyA]
          exact hle.trans le_add_self
      · simp [q'', hyA]
    calc kernelIntegral G μ q'' x
        = ∫⁻ y, G x y * q'' y ∂μ := kernelIntegral_apply G μ q'' x
      _ ≤ ∫⁻ y, (Ax.indicator (fun y ↦ G x y * q₁ y) y + (A M).indicator g y) ∂μ :=
          lintegral_mono hpt
      _ = (∫⁻ y in Ax, G x y * q₁ y ∂μ) + ∫⁻ y in A M, g y ∂μ := by
          rw [lintegral_add_left (hmul_x.indicator hAx_meas), lintegral_indicator hAx_meas,
            lintegral_indicator (hA_meas M)]
      _ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
          add_le_add (hg_tail _ ⟨x, rfl⟩).le hM_int.le
      _ = (ε : ℝ≥0∞) := by norm_cast; exact add_halves ε

private lemma tendsto_zero_of_antitone_pointwise_of_isCompact_closure
    {u : ℕ → BoundedBorelMap E ℝ} {K : Set (BoundedBorelMap E ℝ)} (hK : IsCompact (closure K))
    (huK : ∀ n, u n ∈ K) (hanti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x : E, u n x ≤ u m x)
    (hnn : ∀ (n : ℕ) (x : E), 0 ≤ u n x)
    (hpt : ∀ x : E, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hnorm_anti : Antitone (fun n ↦ ‖u n‖) := fun m n hmn ↦ by
    refine (BoundedBorelMap.norm_le (norm_nonneg (u m))).2 fun x ↦ ?_
    rw [Real.norm_of_nonneg (hnn n x)]
    calc u n x ≤ u m x := hanti hmn x
      _ ≤ ‖u m x‖ := le_abs_self (u m x)
      _ ≤ ‖u m‖ := BoundedBorelMap.norm_coe_le_norm (u m) x
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  have hnorm_ge : ∀ N : ℕ, ε ≤ ‖u N‖ := fun N ↦ by
    obtain ⟨n, hnN, hdist⟩ := hex N
    rw [dist_zero_right] at hdist
    exact hdist.trans (hnorm_anti hnN)
  obtain ⟨v, _, φ, hφ_mono, hφ_lim⟩ :=
    hK.isSeqCompact fun n ↦ subset_closure (huK n)
  have hv_zero : v = 0 := by
    ext x
    have hlim₁ : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) := by
      simpa only [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
        ((BoundedBorelMap.evalCLM x).continuous.tendsto v).comp hφ_lim
    have hlim₂ : Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 0) :=
      (hpt x).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hlim₁ hlim₂
  rw [hv_zero] at hφ_lim
  have hnorm_lim : Tendsto (fun k ↦ ‖u (φ k)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hφ_lim
  obtain ⟨k, hk⟩ := ((Metric.tendsto_atTop.mp hnorm_lim) ε hε)
  have hk0 := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk0
  exact (not_lt_of_ge (hnorm_ge (φ k))) hk0

/-- If `uniformIntegrableClass G μ` contains a strictly positive weight, then every weight in
`compactOperatorClass G μ` belongs to `uniformIntegrableClass G μ`. -/
theorem compactOperatorClass_subset_uniformIntegrableClass {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G))
    (hpos : ∃ q₀ ∈ uniformIntegrableClass G μ, ∀ x : E, 0 < q₀ x) :
    compactOperatorClass G μ ⊆ uniformIntegrableClass G μ := by
  intro q hq
  obtain ⟨hq_maps, hq_comp⟩ := (mem_compactOperatorClass G μ q).mp hq
  have hq_meas : Measurable q := hq_maps.measurable
  obtain ⟨q₀, hq₀_mem, hq₀_pos⟩ := hpos
  have hq₀_meas : Measurable q₀ := (mem_uniformIntegrableClass G μ q₀).mp hq₀_mem |>.1
  have hq₀_ui := ((mem_uniformIntegrableClass G μ q₀).mp hq₀_mem).2.2
  let A : ℕ → Set E := fun M ↦ {y | (M : ℝ≥0∞) * q₀ y < q y}
  have hA_meas : ∀ M : ℕ, MeasurableSet (A M) := fun M ↦
    measurableSet_lt (hq₀_meas.const_mul _) hq_meas
  have hA_anti : Antitone A := fun m n hmn y (hy : (n : ℝ≥0∞) * q₀ y < q y) ↦
    (mul_le_mul' (Nat.cast_le.mpr hmn) le_rfl).trans_lt hy
  let f : ℕ → BoundedBorelMap E ℝ := fun M ↦
    BoundedBorelMap.ofFunction ((A M).indicator 1) (measurable_const.indicator (hA_meas M))
      ⟨1, zero_le_one, fun y ↦ by by_cases hy : y ∈ A M <;> simp [hy]⟩
  have hf_apply : ∀ (M : ℕ) (y : E), f M y = (A M).indicator (1 : E → ℝ) y :=
    fun M y ↦ BoundedBorelMap.ofFunction_apply _ _ _ y
  have hf_nn : ∀ (M : ℕ) (y : E), 0 ≤ f M y := fun M y ↦ by
    rw [hf_apply]; by_cases hy : y ∈ A M <;> simp [hy]
  have hf_ball : ∀ M : ℕ, f M ∈ Metric.closedBall (0 : BoundedBorelMap E ℝ) 1 := fun M ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (BoundedBorelMap.norm_le zero_le_one).2 fun y ↦ ?_
    rw [hf_apply]; by_cases hy : y ∈ A M <;> simp [hy]
  let T := weightedKernelCLM G μ q hq_maps
  let u : ℕ → BoundedBorelMap E ℝ := fun M ↦ T (f M)
  have hu_nn : ∀ (M : ℕ) (x : E), 0 ≤ u M x := fun M x ↦ by
    change 0 ≤ weightedKernelCLM G μ q hq_maps (f M) x
    rw [weightedKernelCLM_apply, weightedKernelFun_apply]
    exact integral_nonneg fun y ↦ mul_nonneg (hf_nn M y) ENNReal.toReal_nonneg
  have hu_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x : E, u n x ≤ u m x := fun m n hmn x ↦ by
    change weightedKernelCLM G μ q hq_maps (f n) x ≤ weightedKernelCLM G μ q hq_maps (f m) x
    rw [weightedKernelCLM_apply, weightedKernelCLM_apply, weightedKernelFun_apply,
      weightedKernelFun_apply]
    refine integral_mono (hq_maps.integrable_weightedKernel (f n) x)
      (hq_maps.integrable_weightedKernel (f m) x) fun y ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [hf_apply, hf_apply]
    exact Set.indicator_le_indicator_of_subset (hA_anti hmn) (fun _ ↦ zero_le_one) y
  have hu_ofReal : ∀ (M : ℕ) (x : E),
      ENNReal.ofReal (u M x) = kernelIntegral G μ ((A M).indicator q) x := fun M x ↦ by
    change ENNReal.ofReal (weightedKernelCLM G μ q hq_maps (f M) x) = _
    rw [weightedKernelCLM_apply, ofReal_weightedKernelFun_eq_kernelIntegral hq_maps (hf_nn M) x]
    congr 1; ext y
    rw [hf_apply]
    by_cases hy : y ∈ A M <;> simp [hy]
  have hu_pt : ∀ x : E, Tendsto (fun M ↦ u M x) atTop (𝓝 0) := fun x ↦ by
    let ψ : ℕ → E → ℝ≥0∞ := fun M y ↦ G x y * (A M).indicator q y
    have hψ_eq : ∀ (M : ℕ) (y : E), ψ M y = (A M).indicator (fun y ↦ G x y * q y) y := fun M y ↦ by
      by_cases hy : y ∈ A M <;> simp [ψ, hy]
    have hψ_meas : ∀ M : ℕ, Measurable (ψ M) := fun M ↦ by
      rw [funext (hψ_eq M)]; exact (hq_maps.measurable_mul x).indicator (hA_meas M)
    have hψ_anti : Antitone ψ := fun m n hmn y ↦ by
      rw [hψ_eq m y, hψ_eq n y]
      exact Set.indicator_le_indicator_of_subset (hA_anti hmn) (fun _ ↦ zero_le) y
    have hψ_fin : (∫⁻ y, ψ 0 y ∂μ) ≠ ⊤ := by
      have hle : (∫⁻ y, ψ 0 y ∂μ) ≤ kernelIntegral G μ q x := by
        rw [kernelIntegral_apply]
        refine lintegral_mono fun y ↦ ?_
        rw [hψ_eq 0 y]; exact Set.indicator_le_self _ _ y
      exact (hle.trans_lt (hq_maps.isBoundedKernelIntegral.lt_top x)).ne
    have hψ_inf_le : ∀ y : E, (⨅ M : ℕ, ψ M y) ≤
        G x y * Set.indicator {y | q y = ⊤} q y := fun y ↦ by
      by_cases hqy : q y = ⊤
      · by_cases hq₀y : q₀ y = ⊤
        · have hy1 : y ∉ A 1 := by simp [A, hqy, hq₀y]
          exact (iInf_le (fun M ↦ ψ M y) 1).trans ((by simp [ψ, hy1] : ψ 1 y = 0).trans_le zero_le)
        · exact (iInf_le (fun M ↦ ψ M y) 0).trans (by
            rw [hψ_eq 0 y]; exact (Set.indicator_le_self _ _ y).trans_eq (by simp [hqy]))
      · obtain ⟨M, hM⟩ := exists_nat_mul_ge_of_pos_of_lt_top (hq₀_pos y) (lt_top_iff_ne_top.mpr hqy)
        have hyM : y ∉ A M := not_lt.mpr hM
        exact (iInf_le (fun n ↦ ψ n y) M).trans ((by simp [ψ, hyM] : ψ M y = 0).trans_le zero_le)
    have hinf_zero : (⨅ M : ℕ, kernelIntegral G μ ((A M).indicator q) x) = 0 := by
      have htop_zero : kernelIntegral G μ (Set.indicator {y | q y = ⊤} q) x = 0 := by
        rw [kernelIntegral_indicator_top_of_mem_compactOperatorClass hq, Pi.zero_apply]
      refine le_antisymm ?_ zero_le
      calc (⨅ M : ℕ, kernelIntegral G μ ((A M).indicator q) x)
          = ⨅ M : ℕ, ∫⁻ y, ψ M y ∂μ := by simp_rw [kernelIntegral_apply]; rfl
        _ = ∫⁻ y, (⨅ M : ℕ, ψ M y) ∂μ := (lintegral_iInf hψ_meas hψ_anti hψ_fin).symm
        _ ≤ ∫⁻ y, G x y * Set.indicator {y | q y = ⊤} q y ∂μ := lintegral_mono hψ_inf_le
        _ = 0 := by rw [← kernelIntegral_apply, htop_zero]
    have hki_anti : Antitone (fun M ↦ kernelIntegral G μ ((A M).indicator q) x) := fun m n hmn ↦ by
      change kernelIntegral G μ ((A n).indicator q) x ≤ kernelIntegral G μ ((A m).indicator q) x
      rw [kernelIntegral_apply, kernelIntegral_apply]
      exact lintegral_mono (hψ_anti hmn)
    have hki_lim : Tendsto (fun M ↦ kernelIntegral G μ ((A M).indicator q) x) atTop (𝓝 0) := by
      rw [← hinf_zero]; exact tendsto_atTop_iInf hki_anti
    have hu_eq_toReal : ∀ M : ℕ,
        u M x = (kernelIntegral G μ ((A M).indicator q) x).toReal := fun M ↦ by
      rw [← hu_ofReal M x, ENNReal.toReal_ofReal (hu_nn M x)]
    have htoReal_lim : Tendsto (fun M ↦ (kernelIntegral G μ ((A M).indicator q) x).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hki_lim
    exact htoReal_lim.congr fun M ↦ (hu_eq_toReal M).symm
  have hu_norm : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_antitone_pointwise_of_isCompact_closure
      (hq_comp.isCompact_closure_image_closedBall 1)
      (fun M ↦ ⟨f M, hf_ball M, rfl⟩) hu_anti hu_nn hu_pt
  rw [mem_uniformIntegrableClass_iff hG]
  refine ⟨hq_meas, isUniformlyIntegrableSet_iff μ _ |>.mpr ⟨?_, fun ε hε ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact hq_maps.measurable_mul x
  · have hε2_pos : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hu_norm) ((ε : ℝ) / 2) hε2_pos
    let M : ℕ := max M₀ 1
    have hM_pos : 0 < (M : ℝ≥0) := by exact_mod_cast Nat.le_max_right M₀ 1
    have hM_ne_zero : (M : ℝ≥0∞) ≠ 0 := by positivity
    have hM_ne_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    have huM_le : ‖u M‖ ≤ (ε : ℝ) / 2 := by
      have hlt := hM₀ M (Nat.le_max_left M₀ 1)
      rw [dist_zero_right] at hlt; exact hlt.le
    have hAM_le : ∀ x : E,
        kernelIntegral G μ ((A M).indicator q) x ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
      rw [← hu_ofReal M x]
      have hx_le : u M x ≤ (ε : ℝ) / 2 :=
        ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (u M).norm_coe_le_norm x)).trans
          huM_le
      calc ENNReal.ofReal (u M x)
          ≤ ENNReal.ofReal ((ε : ℝ) / 2) := ENNReal.ofReal_le_ofReal hx_le
        _ = ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
            rw [← NNReal.coe_two, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal]
    obtain ⟨g₀, hg₀_meas, hg₀_int, hg₀_tail⟩ :=
      (isUniformlyIntegrableSet_iff μ _).mp hq₀_ui |>.2 ((ε / 2) / (M : ℝ≥0))
        (div_pos (half_pos hε) hM_pos)
    refine ⟨fun y ↦ (M : ℝ≥0∞) * g₀ y, hg₀_meas.const_mul _, ?_, ?_⟩
    · rw [lintegral_const_mul' _ _ hM_ne_top]
      exact ENNReal.mul_lt_top hM_ne_top.lt_top hg₀_int
    · rintro _ ⟨x, rfl⟩
      let Bx : Set E := {y | (M : ℝ≥0∞) * g₀ y ≤ G x y * q y}
      let Ax : Set E := {y | g₀ y ≤ G x y * q₀ y}
      have hmul₀_x : Measurable (fun y ↦ G x y * q₀ y) :=
        (hG.comp (measurable_prodMk_left (x := x))).mul hq₀_meas
      have hBx_meas : MeasurableSet Bx :=
        measurableSet_le (hg₀_meas.const_mul _) (hq_maps.measurable_mul x)
      have hAx_meas : MeasurableSet Ax := measurableSet_le hg₀_meas hmul₀_x
      have hpt : ∀ y : E, Bx.indicator (fun y ↦ G x y * q y) y ≤
          G x y * (A M).indicator q y +
            (M : ℝ≥0∞) * Ax.indicator (fun y ↦ G x y * q₀ y) y := fun y ↦ by
        by_cases hyB : y ∈ Bx
        · rw [Set.indicator_of_mem hyB]
          by_cases hyA : y ∈ A M
          · rw [Set.indicator_of_mem hyA]; exact le_self_add
          · have hq_le : q y ≤ (M : ℝ≥0∞) * q₀ y := not_lt.mp hyA
            have hprod_le : G x y * q y ≤ (M : ℝ≥0∞) * (G x y * q₀ y) := by
              calc G x y * q y ≤ G x y * ((M : ℝ≥0∞) * q₀ y) := mul_le_mul' le_rfl hq_le
                _ = (M : ℝ≥0∞) * (G x y * q₀ y) := mul_left_comm _ _ _
            have hyAx : y ∈ Ax :=
              (ENNReal.mul_le_mul_iff_right hM_ne_zero hM_ne_top).mp
                ((hyB : (M : ℝ≥0∞) * g₀ y ≤ G x y * q y).trans hprod_le)
            rw [Set.indicator_of_mem hyAx]
            exact hprod_le.trans le_add_self
        · simp [hyB]
      have hm_ind : Measurable (fun y ↦ G x y * (A M).indicator q y) :=
        (hG.comp (measurable_prodMk_left (x := x))).mul (hq_meas.indicator (hA_meas M))
      calc ∫⁻ y in Bx, G x y * q y ∂μ
          = ∫⁻ y, Bx.indicator (fun y ↦ G x y * q y) y ∂μ := (lintegral_indicator hBx_meas _).symm
        _ ≤ ∫⁻ y, (G x y * (A M).indicator q y +
              (M : ℝ≥0∞) * Ax.indicator (fun y ↦ G x y * q₀ y) y) ∂μ := lintegral_mono hpt
        _ = kernelIntegral G μ ((A M).indicator q) x +
              (M : ℝ≥0∞) * ∫⁻ y in Ax, G x y * q₀ y ∂μ := by
              rw [lintegral_add_left hm_ind, kernelIntegral_apply,
                lintegral_const_mul' _ _ hM_ne_top, lintegral_indicator hAx_meas]
        _ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) +
              (M : ℝ≥0∞) * (((ε / 2) / (M : ℝ≥0) : ℝ≥0) : ℝ≥0∞) :=
              add_le_add (hAM_le x) (mul_le_mul' le_rfl (hg₀_tail _ ⟨x, rfl⟩))
        _ = (ε : ℝ≥0∞) := by
              have hM_nn : (M : ℝ≥0) ≠ 0 := hM_pos.ne'
              rw [show (M : ℝ≥0∞) = ((M : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_mul,
                mul_div_cancel₀ _ hM_nn, ← ENNReal.coe_add, add_halves]

/-- When both `uniformIntegrableClass G μ` and `compactOperatorClass G μ` contain strictly positive
weights, the two classes coincide on `(E, ℰ, μ)`. -/
theorem compactOperatorClass_eq_uniformIntegrableClass {G : E → E → ℝ≥0∞} {μ : Measure E}
    (hG : Measurable (Function.uncurry G))
    (hui : ∃ q₀ ∈ uniformIntegrableClass G μ, ∀ x : E, 0 < q₀ x)
    (hco : ∃ q₀ ∈ compactOperatorClass G μ, ∀ x : E, 0 < q₀ x) :
    compactOperatorClass G μ = uniformIntegrableClass G μ :=
  Set.Subset.antisymm (compactOperatorClass_subset_uniformIntegrableClass hG hui)
    (uniformIntegrableClass_subset_compactOperatorClass hG hco)

/-- Pointwise kernel domination `G' ≤ G` reverses inclusion on `uniformIntegrableClass`:
`uniformIntegrableClass G μ ⊆ uniformIntegrableClass G' μ`. -/
theorem uniformIntegrableClass_mono_kernel {μ : Measure E} {G G' : E → E → ℝ≥0∞}
    (hG' : Measurable (Function.uncurry G')) (hle : G' ≤ G) :
    uniformIntegrableClass G μ ⊆ uniformIntegrableClass G' μ := by
  intro q hq
  obtain ⟨hq_meas, hq_mul, hq_ui⟩ := (mem_uniformIntegrableClass G μ q).mp hq
  rw [mem_uniformIntegrableClass_iff hG']
  refine ⟨hq_meas, (isUniformlyIntegrableSet_iff μ _).mpr ⟨?_, fun ε hε ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact (hG'.comp (measurable_prodMk_left (x := x))).mul hq_meas
  · obtain ⟨g, hg_meas, hg_int, hg_tail⟩ := (isUniformlyIntegrableSet_iff μ _).mp hq_ui |>.2 ε hε
    refine ⟨g, hg_meas, hg_int, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hpt : ∀ y : E, G' x y * q y ≤ G x y * q y := fun y ↦ mul_le_mul' (hle x y) le_rfl
    calc ∫⁻ y in {y | g y ≤ G' x y * q y}, G' x y * q y ∂μ
        ≤ ∫⁻ y in {y | g y ≤ G' x y * q y}, G x y * q y ∂μ :=
          setLIntegral_mono (hq_mul x) fun y _ ↦ hpt y
      _ ≤ ∫⁻ y in {y | g y ≤ G x y * q y}, G x y * q y ∂μ :=
          lintegral_mono_set fun y (hy : g y ≤ G' x y * q y) ↦ hy.trans (hpt y)
      _ ≤ (ε : ℝ≥0∞) := hg_tail _ ⟨x, rfl⟩

/-- Subadditivity of `uniformIntegrableClass` in the kernel: if `q ∈ uniformIntegrableClass G₁ μ`
and `q ∈ uniformIntegrableClass G₂ μ`, then `q ∈ uniformIntegrableClass (G₁ + G₂) μ`. -/
theorem add_kernel_mem_uniformIntegrableClass {μ : Measure E} {G₁ G₂ : E → E → ℝ≥0∞}
    {q : E → ℝ≥0∞} (hq₁ : q ∈ uniformIntegrableClass G₁ μ)
    (hq₂ : q ∈ uniformIntegrableClass G₂ μ) :
    q ∈ uniformIntegrableClass (G₁ + G₂) μ := by
  obtain ⟨hq_meas, hm₁, hui₁⟩ := (mem_uniformIntegrableClass G₁ μ q).mp hq₁
  obtain ⟨_, hm₂, hui₂⟩ := (mem_uniformIntegrableClass G₂ μ q).mp hq₂
  have hm₁₂ : ∀ x : E, Measurable (fun y ↦ (G₁ + G₂) x y * q y) := fun x ↦ by
    simp only [Pi.add_apply, add_mul]; exact (hm₁ x).add (hm₂ x)
  refine (mem_uniformIntegrableClass (G₁ + G₂) μ q).mpr
    ⟨hq_meas, hm₁₂, (isUniformlyIntegrableSet_iff μ _).mpr ⟨?_, fun ε hε ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact hm₁₂ x
  · obtain ⟨g₁, hg₁_m, hg₁_i, hg₁_t⟩ :=
      (isUniformlyIntegrableSet_iff μ _).mp hui₁ |>.2 (ε / 4) (by positivity)
    obtain ⟨g₂, hg₂_m, hg₂_i, hg₂_t⟩ :=
      (isUniformlyIntegrableSet_iff μ _).mp hui₂ |>.2 (ε / 4) (by positivity)
    refine ⟨fun y ↦ 2 * (g₁ y + g₂ y), (hg₁_m.add hg₂_m).const_mul 2, ?_, ?_⟩
    · rw [lintegral_const_mul' 2 _ (by finiteness), lintegral_add_left hg₁_m]
      exact ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.2 ⟨hg₁_i, hg₂_i⟩)
    · rintro _ ⟨x, rfl⟩
      let f₁ : E → ℝ≥0∞ := fun y ↦ G₁ x y * q y
      let f₂ : E → ℝ≥0∞ := fun y ↦ G₂ x y * q y
      let B : Set E := {y | 2 * (g₁ y + g₂ y) ≤ (G₁ + G₂) x y * q y}
      let A₁ : Set E := {y | g₁ y ≤ f₁ y}
      let A₂ : Set E := {y | g₂ y ≤ f₂ y}
      have hB : MeasurableSet B := measurableSet_le ((hg₁_m.add hg₂_m).const_mul 2) (hm₁₂ x)
      have hA₁ : MeasurableSet A₁ := measurableSet_le hg₁_m (hm₁ x)
      have hA₂ : MeasurableSet A₂ := measurableSet_le hg₂_m (hm₂ x)
      have hpt : ∀ y : E, B.indicator (fun y ↦ (G₁ + G₂) x y * q y) y ≤
          2 * A₁.indicator f₁ y + 2 * A₂.indicator f₂ y := fun y ↦ by
        by_cases hyB : y ∈ B
        · have hyB' : 2 * (g₁ y + g₂ y) ≤ f₁ y + f₂ y := by simpa [B, f₁, f₂, add_mul] using hyB
          rw [Set.indicator_of_mem hyB]; simp only [Pi.add_apply, add_mul]
          rcases le_total (f₂ y) (f₁ y) with hle | hle
          · have h2 : 2 * (g₁ y + g₂ y) ≤ 2 * f₁ y :=
              hyB'.trans (by rw [two_mul]; exact add_le_add_right hle _)
            have hyA₁ : y ∈ A₁ := le_self_add.trans
              ((ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h2)
            rw [Set.indicator_of_mem hyA₁]
            exact (show f₁ y + f₂ y ≤ 2 * f₁ y by rw [two_mul]; exact add_le_add_right hle _).trans
              le_self_add
          · have h2 : 2 * (g₁ y + g₂ y) ≤ 2 * f₂ y :=
              hyB'.trans (by rw [two_mul]; exact add_le_add_left hle _)
            have hyA₂ : y ∈ A₂ := le_add_self.trans
              ((ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp h2)
            rw [Set.indicator_of_mem hyA₂]
            exact (show f₁ y + f₂ y ≤ 2 * f₂ y by rw [two_mul]; exact add_le_add_left hle _).trans
              le_add_self
        · simp [hyB]
      calc ∫⁻ y in B, (G₁ + G₂) x y * q y ∂μ
          = ∫⁻ y, B.indicator (fun y ↦ (G₁ + G₂) x y * q y) y ∂μ :=
            (lintegral_indicator hB _).symm
        _ ≤ ∫⁻ y, (2 * A₁.indicator f₁ y + 2 * A₂.indicator f₂ y) ∂μ := lintegral_mono hpt
        _ = 2 * (∫⁻ y in A₁, f₁ y ∂μ) + 2 * (∫⁻ y in A₂, f₂ y ∂μ) := by
            rw [lintegral_add_left (((hm₁ x).indicator hA₁).const_mul 2),
              lintegral_const_mul' 2 _ (by finiteness), lintegral_const_mul' 2 _ (by finiteness),
              lintegral_indicator hA₁, lintegral_indicator hA₂]
        _ ≤ 2 * ((ε / 4 : ℝ≥0) : ℝ≥0∞) + 2 * ((ε / 4 : ℝ≥0) : ℝ≥0∞) := by
            gcongr
            · exact hg₁_t _ ⟨x, rfl⟩
            · exact hg₂_t _ ⟨x, rfl⟩
        _ = (ε : ℝ≥0∞) := by norm_cast; ring_nf

/-- If `G' ≤ G` are jointly measurable kernels and both `uniformIntegrableClass G μ` and
`compactOperatorClass G' μ` contain strictly positive weights, then
`compactOperatorClass G μ ⊆ compactOperatorClass G' μ`. -/
theorem compactOperatorClass_subset_of_le {μ : Measure E} {G G' : E → E → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (hG' : Measurable (Function.uncurry G'))
    (hle : G' ≤ G) (hui : ∃ q₀ ∈ uniformIntegrableClass G μ, ∀ x : E, 0 < q₀ x)
    (hco' : ∃ q₀ ∈ compactOperatorClass G' μ, ∀ x : E, 0 < q₀ x) :
    compactOperatorClass G μ ⊆ compactOperatorClass G' μ :=
  (compactOperatorClass_subset_uniformIntegrableClass hG hui).trans <|
    (uniformIntegrableClass_mono_kernel hG' hle).trans
      (uniformIntegrableClass_subset_compactOperatorClass hG' hco')
end MainResults

section SignedDecomposition
section PointwiseParts
variable {E : Type*}

/-- Positive part `q⁺ : E → ℝ≥0∞` of an `EReal`-valued numerical function `q`. -/
def posPartEReal (q : E → EReal) (y : E) : ℝ≥0∞ := (q y).toENNReal
theorem posPartEReal_def (q : E → EReal) : posPartEReal q = fun y ↦ (q y).toENNReal := by rfl
@[simp, grind =] theorem posPartEReal_apply (q : E → EReal) (y : E) :
    posPartEReal q y = (q y).toENNReal := by rfl
/-- `posPartEReal q y` agrees with `(max (q y) 0).toENNReal`. -/
theorem posPartEReal_eq_max_toENNReal (q : E → EReal) (y : E) :
    posPartEReal q y = (max (q y) 0).toENNReal := by
  rw [posPartEReal_apply, max_comm, ← EReal.coe_toENNReal_eq_max, EReal.toENNReal_coe]

/-- Negative part `q⁻ : E → ℝ≥0∞` of an `EReal`-valued numerical function `q`. -/
def negPartEReal (q : E → EReal) (y : E) : ℝ≥0∞ := (-q y).toENNReal
theorem negPartEReal_def (q : E → EReal) : negPartEReal q = fun y ↦ (-q y).toENNReal := by rfl
@[simp, grind =] theorem negPartEReal_apply (q : E → EReal) (y : E) :
    negPartEReal q y = (-q y).toENNReal := by rfl
/-- `negPartEReal q y` agrees with `(max (-q y) 0).toENNReal`. -/
theorem negPartEReal_eq_max_toENNReal (q : E → EReal) (y : E) :
    negPartEReal q y = (max (-q y) 0).toENNReal := by
  rw [negPartEReal_apply, max_comm, ← EReal.coe_toENNReal_eq_max, EReal.toENNReal_coe]

/-- Exact pointwise Jordan decomposition `q y = q⁺ y - q⁻ y` in `EReal` (including `±⊤`). -/
theorem coe_posPartEReal_sub_coe_negPartEReal (q : E → EReal) (y : E) :
    (posPartEReal q y : EReal) - (negPartEReal q y : EReal) = q y := by
  rw [posPartEReal_apply, negPartEReal_apply]
  rcases le_total 0 (q y) with hnn | hnp
  · have hneg : -q y ≤ 0 := by simpa using EReal.neg_le_neg_iff.mpr hnn
    rw [EReal.coe_toENNReal hnn, EReal.toENNReal_of_nonpos hneg, EReal.coe_ennreal_zero, sub_zero]
  · have hneg : 0 ≤ -q y := EReal.neg_nonneg.mpr hnp
    rw [EReal.toENNReal_of_nonpos hnp, EReal.coe_toENNReal hneg, EReal.coe_ennreal_zero, zero_sub,
      neg_neg]
end PointwiseParts

variable {E : Type*} [MeasurableSpace E]

/-- Measurability of `posPartEReal q` for measurable `q : E → EReal`. -/
theorem posPartEReal_measurable {q : E → EReal} (hq : Measurable q) :
    Measurable (posPartEReal q) := hq.ereal_toENNReal

/-- Measurability of `negPartEReal q` for measurable `q : E → EReal`. -/
theorem negPartEReal_measurable {q : E → EReal} (hq : Measurable q) :
    Measurable (negPartEReal q) := hq.neg.ereal_toENNReal

/-- Signed numerical transfer from `uniformIntegrableClass` to `compactOperatorClass` via
`q = q⁺ - q⁻` when `compactOperatorClass G μ` contains a strictly positive weight. -/
theorem mem_compactOperatorClass_posPartEReal_and_negPartEReal_of_uniformIntegrableClass
    {G : E → E → ℝ≥0∞} {μ : Measure E} (hG : Measurable (Function.uncurry G))
    (hpos : ∃ q₀ ∈ compactOperatorClass G μ, ∀ x : E, 0 < q₀ x) {q : E → EReal}
    (hq : posPartEReal q ∈ uniformIntegrableClass G μ ∧
      negPartEReal q ∈ uniformIntegrableClass G μ) :
    posPartEReal q ∈ compactOperatorClass G μ ∧ negPartEReal q ∈ compactOperatorClass G μ :=
  ⟨uniformIntegrableClass_subset_compactOperatorClass hG hpos hq.1,
    uniformIntegrableClass_subset_compactOperatorClass hG hpos hq.2⟩

/-- Signed numerical transfer from `compactOperatorClass` to `uniformIntegrableClass` via
`q = q⁺ - q⁻` when `uniformIntegrableClass G μ` contains a strictly positive weight. -/
theorem mem_uniformIntegrableClass_posPartEReal_and_negPartEReal_of_compactOperatorClass
    {G : E → E → ℝ≥0∞} {μ : Measure E} (hG : Measurable (Function.uncurry G))
    (hpos : ∃ q₀ ∈ uniformIntegrableClass G μ, ∀ x : E, 0 < q₀ x) {q : E → EReal}
    (hq : posPartEReal q ∈ compactOperatorClass G μ ∧
      negPartEReal q ∈ compactOperatorClass G μ) :
    posPartEReal q ∈ uniformIntegrableClass G μ ∧ negPartEReal q ∈ uniformIntegrableClass G μ :=
  ⟨compactOperatorClass_subset_uniformIntegrableClass hG hpos hq.1,
    compactOperatorClass_subset_uniformIntegrableClass hG hpos hq.2⟩

/-- Signed numerical equivalence of `compactOperatorClass` and `uniformIntegrableClass` on `q⁺`
and `q⁻` when both classes contain strictly positive weights. -/
theorem mem_compactOperatorClass_posPartEReal_and_negPartEReal_iff
    {G : E → E → ℝ≥0∞} {μ : Measure E} (hG : Measurable (Function.uncurry G))
    (hui : ∃ q₀ ∈ uniformIntegrableClass G μ, ∀ x : E, 0 < q₀ x)
    (hco : ∃ q₀ ∈ compactOperatorClass G μ, ∀ x : E, 0 < q₀ x) (q : E → EReal) :
    (posPartEReal q ∈ compactOperatorClass G μ ∧ negPartEReal q ∈ compactOperatorClass G μ) ↔
      (posPartEReal q ∈ uniformIntegrableClass G μ ∧
        negPartEReal q ∈ uniformIntegrableClass G μ) := by
  rw [compactOperatorClass_eq_uniformIntegrableClass hG hui hco]
end SignedDecomposition

section NatCountWitnesses
/-- The Kronecker diagonal kernel `G(x, y) = δ_{x, y}` on `ℕ`. -/
def natDiagKernel (x y : ℕ) : ℝ≥0∞ := if x = y then 1 else 0
theorem natDiagKernel_def :
    natDiagKernel = fun x y : ℕ ↦ if x = y then (1 : ℝ≥0∞) else 0 := by rfl
@[simp, grind =] theorem natDiagKernel_apply (x y : ℕ) :
    natDiagKernel x y = if x = y then 1 else 0 := by rfl

/-- Joint measurability of `natDiagKernel` on `ℕ × ℕ`. -/
theorem measurable_uncurry_natDiagKernel : Measurable (Function.uncurry natDiagKernel) :=
  measurable_of_countable _

/-- Against `Measure.count` on `ℕ`, `kernelIntegral natDiagKernel Measure.count q x = q x`. -/
theorem kernelIntegral_natDiagKernel_count (q : ℕ → ℝ≥0∞) (x : ℕ) :
    kernelIntegral natDiagKernel Measure.count q x = q x := by
  rw [kernelIntegral_apply, lintegral_count]
  rw [tsum_eq_single x]
  · simp
  · intro y hy; simp [hy.symm]

/-- Strictly positive geometric weight `q₀(n) = 2⁻ⁿ` on `ℕ`. -/
def natGeomWeight (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ n
theorem natGeomWeight_def : natGeomWeight = fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n := by rfl
@[simp, grind =] theorem natGeomWeight_apply (n : ℕ) :
    natGeomWeight n = ((2 : ℝ≥0∞)⁻¹) ^ n := by rfl

/-- Strict positivity of `natGeomWeight` at every `n : ℕ`. -/
theorem natGeomWeight_pos (n : ℕ) : 0 < natGeomWeight n := by
  rw [natGeomWeight_apply]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n

private lemma natGeomWeight_ne_top (n : ℕ) : natGeomWeight n ≠ ⊤ := by
  rw [natGeomWeight_apply]; finiteness

/-- `natGeomWeight` belongs to `uniformIntegrableClass natDiagKernel Measure.count`. -/
theorem natGeomWeight_mem_uniformIntegrableClass :
    natGeomWeight ∈ uniformIntegrableClass natDiagKernel Measure.count := by
  rw [mem_uniformIntegrableClass_iff measurable_uncurry_natDiagKernel]
  refine ⟨measurable_of_countable _, (isUniformlyIntegrableSet_iff Measure.count _).mpr
    ⟨fun _ _ ↦ measurable_of_countable _, fun ε _ ↦ ?_⟩⟩
  refine ⟨fun y ↦ 2 * natGeomWeight y, measurable_of_countable _, ?_, ?_⟩
  · rw [lintegral_count, ENNReal.tsum_mul_left, show (∑' y : ℕ, natGeomWeight y) = 2 by
      simp_rw [natGeomWeight_apply]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by simp
      rw [ENNReal.tsum_geometric, hsub, inv_inv]]
    norm_num
  · rintro _ ⟨x, rfl⟩
    have hempty : {y : ℕ | 2 * natGeomWeight y ≤ natDiagKernel x y * natGeomWeight y} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hpos : natGeomWeight y ≠ 0 := (natGeomWeight_pos y).ne'
      have hntop : natGeomWeight y ≠ ⊤ := natGeomWeight_ne_top y
      have hle : natDiagKernel x y * natGeomWeight y ≤ natGeomWeight y * 1 := by
        rw [mul_one]
        refine (mul_le_mul' ?_ le_rfl).trans_eq (one_mul _)
        by_cases hxy : x = y <;> simp [hxy]
      exact hle.trans_lt
        ((ENNReal.mul_lt_mul_right hpos hntop ENNReal.one_lt_two).trans_eq (mul_comm _ _))
    change ∫⁻ y in {y : ℕ | 2 * natGeomWeight y ≤ natDiagKernel x y * natGeomWeight y},
      natDiagKernel x y * natGeomWeight y ∂Measure.count ≤ ε
    rw [hempty, setLIntegral_empty]
    exact zero_le

private lemma weightedKernelFun_natDiagKernel_count (q : ℕ → ℝ≥0∞)
    (f : BoundedBorelMap ℕ ℝ) (x : ℕ) :
    weightedKernelFun natDiagKernel Measure.count q f x = f x * (q x).toReal := by
  rw [weightedKernelFun_apply]
  have heq : (fun y : ℕ ↦ f y * (natDiagKernel x y * q y).toReal) =
      Set.indicator {x} (fun _ ↦ f x * (q x).toReal) := by
    ext y; by_cases hxy : y = x
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  rw [heq, integral_indicator_const _ (measurableSet_singleton x), Measure.real,
    Measure.count_singleton' (measurableSet_singleton x), ENNReal.toReal_one, one_smul]

private lemma single_mem_compactOperatorClass_natDiagKernel (k : ℕ) (c : ℝ≥0) :
    Set.indicator {k} (fun _ : ℕ ↦ (c : ℝ≥0∞)) ∈
      compactOperatorClass natDiagKernel Measure.count := by
  let qk : ℕ → ℝ≥0∞ := Set.indicator {k} (fun _ : ℕ ↦ (c : ℝ≥0∞))
  have hbdd : IsBoundedKernelIntegral natDiagKernel Measure.count qk :=
    (isBoundedKernelIntegral_iff _ _ _).mpr ⟨c, fun x ↦ by
      rw [kernelIntegral_natDiagKernel_count]
      by_cases hxk : x = k <;> simp [qk, hxk]⟩
  have hmaps : MapsToBoundedBorel natDiagKernel Measure.count qk :=
    mapsToBoundedBorel_of_sFinite measurable_uncurry_natDiagKernel (measurable_of_countable _) hbdd
  refine (mem_compactOperatorClass _ _ _).mpr ⟨hmaps, ?_⟩
  let vk : BoundedBorelMap ℕ ℝ :=
    BoundedBorelMap.ofFunction (Set.indicator {k} (fun _ ↦ (c : ℝ))) (measurable_of_countable _)
      ⟨(c : ℝ), NNReal.coe_nonneg c, fun x ↦ by
        by_cases hxk : x = k <;> simp [hxk]⟩
  let R : BoundedBorelMap ℕ ℝ →L[ℝ] BoundedBorelMap ℕ ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vk).comp (BoundedBorelMap.evalCLM k)
  have hR_comp : IsCompactOperator R :=
    (isCompactOperator_of_locallyCompactSpace_dom (BoundedBorelMap.evalCLM k)).clm_comp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vk)
  have heq : weightedKernelCLM natDiagKernel Measure.count qk hmaps = R := by
    ext f x
    rw [weightedKernelCLM_apply, weightedKernelFun_natDiagKernel_count]
    change f x * (qk x).toReal =
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vk).comp (BoundedBorelMap.evalCLM k)) f x
    simp only [ContinuousLinearMap.comp_apply, BoundedBorelMap.evalCLM_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      BoundedBorelMap.smul_apply, smul_eq_mul]
    rw [show vk x = Set.indicator {k} (fun _ ↦ (c : ℝ)) x from
      BoundedBorelMap.ofFunction_apply _ _ _ x]
    by_cases hxk : x = k <;> simp [qk, hxk]
  rw [heq]; exact hR_comp

private lemma trunc_natGeomWeight_mem_compactOperatorClass :
    ∀ N : ℕ, Set.indicator {y : ℕ | y < N} natGeomWeight ∈
      compactOperatorClass natDiagKernel Measure.count
  | 0 => by
      have hempty : Set.indicator {y : ℕ | y < 0} natGeomWeight = 0 := by ext y; simp
      rw [hempty]; exact zero_mem_compactOperatorClass _ _
  | N + 1 => by
      let cN : ℝ≥0 := (natGeomWeight N).toNNReal
      have hsplit : Set.indicator {y : ℕ | y < N + 1} natGeomWeight =
          Set.indicator {y : ℕ | y < N} natGeomWeight +
            Set.indicator {N} (fun _ : ℕ ↦ (cN : ℝ≥0∞)) := by
        ext y; simp only [Pi.add_apply]
        rcases lt_trichotomy y N with hylt | rfl | hygt
        · rw [Set.indicator_of_mem (Nat.lt_succ_of_lt hylt), Set.indicator_of_mem hylt,
            Set.indicator_of_notMem hylt.ne, add_zero]
        · rw [Set.indicator_of_mem (Nat.lt_succ_self y), Set.indicator_of_notMem (lt_irrefl y),
            Set.indicator_of_mem (Set.mem_singleton y), zero_add,
            ENNReal.coe_toNNReal (natGeomWeight_ne_top y)]
        · have hnot1 : ¬ y < N + 1 := not_lt.mpr hygt
          have hnot2 : ¬ y < N := not_lt.mpr hygt.le
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
            Set.indicator_of_notMem hygt.ne', add_zero]
      rw [hsplit]
      exact add_mem_compactOperatorClass (trunc_natGeomWeight_mem_compactOperatorClass N)
        (single_mem_compactOperatorClass_natDiagKernel N cN)

/-- `natGeomWeight` belongs to `compactOperatorClass natDiagKernel Measure.count` (exhibiting an
infinite-rank compact diagonal integral operator on `BoundedBorelMap ℕ ℝ`). -/
theorem natGeomWeight_mem_compactOperatorClass :
    natGeomWeight ∈ compactOperatorClass natDiagKernel Measure.count := by
  refine mem_compactOperatorClass_of_forall_decomp measurable_uncurry_natDiagKernel
    (measurable_of_countable _) fun ε hε ↦ ?_
  have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨N, hN⟩ := (tendsto_order.1 htend).2 ε (ENNReal.coe_pos.mpr hε) |> eventually_atTop.mp
  let q' : ℕ → ℝ≥0∞ := Set.indicator {y : ℕ | y < N} natGeomWeight
  let q'' : ℕ → ℝ≥0∞ := Set.indicator {y : ℕ | N ≤ y} natGeomWeight
  refine ⟨q', trunc_natGeomWeight_mem_compactOperatorClass N, q'', measurable_of_countable _,
    ?_, fun x ↦ ?_⟩
  · ext y; by_cases hy : y < N
    · simp [q', q'', hy, not_le.mpr hy]
    · simp [q', q'', hy, not_lt.mp hy]
  · rw [kernelIntegral_natDiagKernel_count]
    by_cases hx : N ≤ x
    · rw [show q'' x = ((2 : ℝ≥0∞)⁻¹) ^ x by simp [q'', hx, natGeomWeight_apply]]
      have hpow_le : ((2 : ℝ≥0∞)⁻¹) ^ x ≤ ((2 : ℝ≥0∞)⁻¹) ^ N :=
        pow_le_pow_of_le_one zero_le (by norm_num) hx
      exact hpow_le.trans (hN N le_rfl).le
    · simp [q'', hx]

/-- Concrete instantiation of the class equality on `(ℕ, Measure.count)` for `natDiagKernel`. -/
theorem compactOperatorClass_natDiagKernel_eq :
    compactOperatorClass natDiagKernel Measure.count =
      uniformIntegrableClass natDiagKernel Measure.count :=
  compactOperatorClass_eq_uniformIntegrableClass measurable_uncurry_natDiagKernel
    ⟨natGeomWeight, natGeomWeight_mem_uniformIntegrableClass, natGeomWeight_pos⟩
    ⟨natGeomWeight, natGeomWeight_mem_compactOperatorClass, natGeomWeight_pos⟩

/-- Constant `1` has bounded kernel integral `G1 = 1` for `(natDiagKernel, Measure.count)` yet
fails to belong to `uniformIntegrableClass natDiagKernel Measure.count`. -/
theorem const_one_notMem_uniformIntegrableClass_natDiagKernel :
    (1 : ℕ → ℝ≥0∞) ∉ uniformIntegrableClass natDiagKernel Measure.count ∧
      IsBoundedKernelIntegral natDiagKernel Measure.count 1 := by
  refine ⟨fun h1 ↦ ?_, (isBoundedKernelIntegral_iff _ _ _).mpr
    ⟨1, fun x ↦ by rw [kernelIntegral_natDiagKernel_count]; simp⟩⟩
  have hui := ((mem_uniformIntegrableClass _ _ _).mp h1).2.2
  obtain ⟨g, _, hg_int, hg_tail⟩ :=
    (isUniformlyIntegrableSet_iff Measure.count _).mp hui |>.2 (1 / 2) (by norm_num)
  have hg_gt_one : ∀ x : ℕ, 1 < g x := fun x ↦ by
    by_contra hle
    have hx_le : g x ≤ natDiagKernel x x * (1 : ℕ → ℝ≥0∞) x := by simpa using not_lt.mp hle
    have htail_x := hg_tail _ ⟨x, rfl⟩
    have hge_one : (1 : ℝ≥0∞) ≤
        ∫⁻ y in {y | g y ≤ natDiagKernel x y * (1 : ℕ → ℝ≥0∞) y},
          natDiagKernel x y * (1 : ℕ → ℝ≥0∞) y ∂Measure.count := by
      calc (1 : ℝ≥0∞)
          = ∫⁻ y in ({x} : Set ℕ), natDiagKernel x y * (1 : ℕ → ℝ≥0∞) y ∂Measure.count := by
              rw [← lintegral_indicator (measurableSet_singleton x), lintegral_count,
                tsum_eq_single x]
              · simp
              · intro y hy; simp [hy]
        _ ≤ _ := lintegral_mono_set (Set.singleton_subset_iff.mpr hx_le)
    have hbad : (1 : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := hge_one.trans htail_x
    norm_num at hbad
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ y, g y ∂Measure.count := by
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ = ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂Measure.count := (lintegral_count _).symm
      _ ≤ ∫⁻ y, g y ∂Measure.count := lintegral_mono fun y ↦ (hg_gt_one y).le
  exact not_lt_of_ge htop hg_int

/-- Constant `1` does not belong to `compactOperatorClass natDiagKernel Measure.count`. -/
theorem const_one_notMem_compactOperatorClass_natDiagKernel :
    (1 : ℕ → ℝ≥0∞) ∉ compactOperatorClass natDiagKernel Measure.count := by
  rw [compactOperatorClass_natDiagKernel_eq]
  exact const_one_notMem_uniformIntegrableClass_natDiagKernel.1
end NatCountWitnesses
end Papers.arxiv_2201_09080
