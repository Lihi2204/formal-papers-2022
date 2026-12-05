module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfhard Hansen, "Compactness of integral
operators and uniform integrability on measure spaces", arXiv:2201.09080 (v1),
https://arxiv.org/abs/2201.09080. Original paper copyright (c) 2022 Wolfhard Hansen, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.PotentialTheory.BalayageSpace.PotentialKernel
public import Papers.arxiv_2201_09080.MainTheorems

/-!
# Potential Kernels on Balayage Spaces

Section 3.2 of Wolfhard Hansen, *Compactness of integral operators and uniform integrability on
measure spaces* (`arXiv:2201.09080v1`): let `(X, W)` be a balayage space on a locally compact
Hausdorff space `X` with countable base such that `W` contains a hyperharmonic function
`0 < w₀ ≤ 1`, let `μ` be a positive Radon measure (`[IsFiniteMeasureOnCompacts μ]`) on `X`, and let
`G : X → X → ℝ≥0∞` be jointly Borel measurable such that for every `y : X`, `G · y` is a potential
on `X` harmonic on `X \ {y}`.

We formalize:
- Fatou lower semicontinuity of `kernelIntegral G μ f` for every Borel measurable `f : X → ℝ≥0∞`;
- continuity and finiteness of `kernelIntegral G μ (L.indicator q)` for compact `L ⊆ X` whenever
  `Gq` is finite and continuous on `X`;
- uniform boundedness `kernelIntegral G μ (L.indicator q) ≤ a` (via the domination principle) and
  compactness of the associated weighted kernel operator
  (`L.indicator q ∈ compactOperatorClass G μ`);
- Proposition 3.2: if there exists a Borel measurable strictly positive weight
  `q > 0` on `X` with finite continuous potential `Gq ∈ C(X)`, then
  `uniformIntegrableClass G μ ⊆ compactOperatorClass G μ`.

## Main declarations
- `Papers.arxiv_2201_09080.lowerSemicontinuous_kernelIntegral_of_isPotential`: Fatou lower
  semicontinuity of `kernelIntegral G μ f` on first-countable spaces.
- `Papers.arxiv_2201_09080.continuous_kernelIntegral_indicator_of_isCompact`: continuity of
  `kernelIntegral G μ (L.indicator q)` and its `.toReal` for compact `L ⊆ X`.
- `Papers.arxiv_2201_09080.exists_pos_bound_and_mem_compactOperatorClass_indicator_of_isCompact`:
  domination bound `G(1_L q) ≤ a` and membership `1_L q ∈ ℱ_co(G)` for compact `L ⊆ X`.
- `Papers.arxiv_2201_09080.uniformIntegrableClass_subset_compactOperatorClass_of_balayageSpace`:
  Proposition 3.2, `ℱ_ui(G) ⊆ ℱ_co(G)`.
- `Papers.arxiv_2201_09080.compactOperatorClass_eq_uniformIntegrableClass_of_balayageSpace`:
  equality `ℱ_co(G) = ℱ_ui(G)` when `ℱ_ui(G)` also contains a strictly positive weight.

## Source correspondence
Corresponds to `arXiv:2201.09080v1`, Section 3.2 (lines 540–575):
- Standing setup and Fatou lower semicontinuity of `Gf` (lines 542–551):
  `Papers.arxiv_2201_09080.lowerSemicontinuous_kernelIntegral_of_isPotential`.
- Proposition 3.2 (, lines 555–575):
  `Papers.arxiv_2201_09080.continuous_kernelIntegral_indicator_of_isCompact`,
  `Papers.arxiv_2201_09080.exists_pos_bound_and_mem_compactOperatorClass_indicator_of_isCompact`,
  `Papers.arxiv_2201_09080.uniformIntegrableClass_subset_compactOperatorClass_of_balayageSpace`,
  `Papers.arxiv_2201_09080.compactOperatorClass_eq_uniformIntegrableClass_of_balayageSpace`.
-/

public section
noncomputable section
open Filter Set Topology MeasureTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2201_09080

section BalayageKernelExample

/-- On a first-countable space `X`, if `G(·, y)` is a potential for every `y : X`, then for every
measurable `f : X → ℝ≥0∞` the kernel integral `kernelIntegral G μ f` is lower semicontinuous. -/
theorem lowerSemicontinuous_kernelIntegral_of_isPotential
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    LowerSemicontinuous (kernelIntegral G μ f) := by
  rw [kernelIntegral_def]
  exact lowerSemicontinuous_lintegral_mul (fun x ↦ hG.comp measurable_prodMk_left)
    (fun y ↦ IsBalayageSpace.lowerSemicontinuous_mem (hG_pot y).mem) hf

/-- If `Gq` is finite and continuous on `X`, then for every compact set `L ⊆ X` the truncated
kernel integral `G(1_L q)` is continuous (both into `ℝ≥0∞` and via `.toReal` into `ℝ`). -/
theorem continuous_kernelIntegral_indicator_of_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, kernelIntegral G μ q x < ⊤)
    (hq_cont : Continuous fun x ↦ (kernelIntegral G μ q x).toReal)
    {L : Set X} (hL : IsCompact L) :
    Continuous (kernelIntegral G μ (L.indicator q)) ∧
      Continuous (fun x ↦ (kernelIntegral G μ (L.indicator q) x).toReal) := by
  have hL_meas : MeasurableSet L := hL.isClosed.measurableSet
  let q₁ : X → ℝ≥0∞ := L.indicator q
  let q₂ : X → ℝ≥0∞ := Lᶜ.indicator q
  have hq₁_meas : Measurable q₁ := hq_meas.indicator hL_meas
  have hq₂_meas : Measurable q₂ := hq_meas.indicator hL_meas.compl
  have hq_split : q = q₁ + q₂ := by
    ext y
    by_cases hy : y ∈ L <;> simp [q₁, q₂, hy]
  have hsum : ∀ x, kernelIntegral G μ q₁ x + kernelIntegral G μ q₂ x = kernelIntegral G μ q x := by
    intro x
    have hadd := congr_fun (kernelIntegral_add (μ := μ) hG hq₁_meas (g := q₂)) x
    simpa [hq_split] using hadd.symm
  have hfin_sum : ∀ x, kernelIntegral G μ q₁ x + kernelIntegral G μ q₂ x < ⊤ :=
    fun x ↦ (hsum x).symm ▸ hq_fin x
  have hcont_sum : Continuous fun x ↦
      (kernelIntegral G μ q₁ x + kernelIntegral G μ q₂ x).toReal := by
    simp only [hsum]
    exact hq_cont
  have hcont := continuous_of_lowerSemicontinuous_add
    (lowerSemicontinuous_kernelIntegral_of_isPotential hG hG_pot hq₁_meas)
    (lowerSemicontinuous_kernelIntegral_of_isPotential hG hG_pot hq₂_meas)
    hfin_sum hcont_sum
  exact ⟨hcont.1, hcont.2.2.1⟩

private lemma exists_pos_lower_bound_on_isCompact
    {X : Type*} [TopologicalSpace X] {w₀ : X → ℝ≥0∞}
    (hw₀_lsc : LowerSemicontinuous w₀) (hw₀_pos : ∀ x, 0 < w₀ x)
    {L : Set X} (hL : IsCompact L) (hLne : L.Nonempty) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ z ∈ L, (c₀ : ℝ≥0∞) ≤ w₀ z := by
  choose b hb_pos hb_lt using fun z : X ↦ exists_between (hw₀_pos z)
  let r : X → ℝ≥0 := fun z ↦ (b z ⊓ 1).toNNReal
  have hr_pos : ∀ z, 0 < r z := fun z ↦ by
    rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal
      (lt_of_le_of_lt inf_le_right ENNReal.one_lt_top).ne]
    exact lt_inf_iff.mpr ⟨hb_pos z, zero_lt_one⟩
  have hr_lt : ∀ z, (r z : ℝ≥0∞) < w₀ z := fun z ↦ by
    rw [ENNReal.coe_toNNReal (lt_of_le_of_lt inf_le_right ENNReal.one_lt_top).ne]
    exact lt_of_le_of_lt inf_le_left (hb_lt z)
  obtain ⟨s, hscov⟩ := hL.elim_finite_subcover (fun z : X ↦ {w : X | (r z : ℝ≥0∞) < w₀ w})
    (fun z ↦ hw₀_lsc.isOpen_preimage (r z : ℝ≥0∞))
    fun z _ ↦ mem_iUnion.mpr ⟨z, hr_lt z⟩
  obtain ⟨zL, hzL⟩ := hLne
  obtain ⟨z₀, hz₀s, _⟩ := mem_iUnion₂.mp (hscov hzL)
  have hs_ne : s.Nonempty := ⟨z₀, hz₀s⟩
  refine ⟨s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hr_pos z, fun z hz ↦ ?_⟩
  obtain ⟨w, hws, hwz⟩ := mem_iUnion₂.mp (hscov hz)
  exact (ENNReal.coe_le_coe.mpr (Finset.inf'_le r hws)).trans hwz.le

/-- For every compact set `L ⊆ X`, if `Gq` is finite and continuous on `X`, then `G(1_L q)` is
uniformly bounded by some positive `a : ℝ≥0` (via `G(1_L q) ≤ a w₀`) and `1_L q` belongs to
`compactOperatorClass G μ`. -/
theorem exists_pos_bound_and_mem_compactOperatorClass_indicator_of_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {w₀ : X → ℝ≥0∞} (hw₀W : w₀ ∈ W) (hw₀_pos : ∀ x, 0 < w₀ x) (hw₀_le : ∀ x, w₀ x ≤ 1)
    {μ : Measure X} [SFinite μ] {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    (hG_harm : ∀ y, IsBalayageHarmonicOn W {y}ᶜ (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, kernelIntegral G μ q x < ⊤)
    (hq_cont : Continuous fun x ↦ (kernelIntegral G μ q x).toReal)
    {L : Set X} (hL : IsCompact L) :
    ∃ a : ℝ≥0, 0 < a ∧ (∀ x : X, kernelIntegral G μ (L.indicator q) x ≤ a) ∧
      L.indicator q ∈ compactOperatorClass G μ := by
  have hL_meas : MeasurableSet L := hL.isClosed.measurableSet
  let qL : X → ℝ≥0∞ := L.indicator q
  have hqL_meas : Measurable qL := hq_meas.indicator hL_meas
  have hqL_fin : ∀ x : X, (∫⁻ y, G x y * qL y ∂μ) < ⊤ := fun x ↦ by
    rw [← kernelIntegral_apply]
    exact (kernelIntegral_mono (Set.indicator_le_self L q) x).trans_lt (hq_fin x)
  obtain ⟨hpL_cont, hpL_toReal⟩ :=
    continuous_kernelIntegral_indicator_of_isCompact hG hG_pot hq_meas hq_fin hq_cont hL
  have hpL_cont' : Continuous fun x ↦ ∫⁻ y, G x y * qL y ∂μ := by
    simpa only [kernelIntegral_def] using hpL_cont
  have hpL_toReal' : Continuous fun x ↦ (∫⁻ y, G x y * qL y ∂μ).toReal := by
    simpa only [kernelIntegral_apply] using hpL_toReal
  have hpL_harm : IsBalayageHarmonicOn W Lᶜ (fun x ↦ ∫⁻ y, G x y * qL y ∂μ) :=
    isBalayageHarmonicOn_compl_lintegral_kernel_mul hG hG_harm hqL_meas
      (fun y hy ↦ Set.indicator_of_notMem hy q) (fun x _ ↦ hqL_fin x) hpL_cont'.continuousOn
  have hpL_vanish : ∀ x : X,
      (⨅ (K : Set X) (_ : IsCompact K), ⨆ A : Set X,
        ∫⁻ z in Kᶜ, (∫⁻ y, G z y * qL y ∂μ) ∂(balayageMeasure W A x)) = 0 :=
    iInf_iSup_setLIntegral_kernel_compl_eq_zero hG hG_pot hqL_meas hqL_fin
  obtain ⟨a, ha_pos, hle_L⟩ :
      ∃ a : ℝ≥0, 0 < a ∧ ∀ z ∈ L, (∫⁻ y, G z y * qL y ∂μ) ≤ (a • w₀) z := by
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact ⟨1, zero_lt_one, fun _ hz ↦ False.elim (notMem_empty _ hz)⟩
    · obtain ⟨z_max, _, hz_max⟩ :=
        hL.exists_isMaxOn hLne hpL_toReal.continuousOn
      obtain ⟨c₀, hc₀_pos, hc₀_le⟩ :=
        exists_pos_lower_bound_on_isCompact (IsBalayageSpace.lowerSemicontinuous_mem hw₀W)
          hw₀_pos hL hLne
      let M : ℝ≥0 := (kernelIntegral G μ qL z_max).toNNReal
      refine ⟨M / c₀ + 1, by positivity, fun z hzL ↦ ?_⟩
      have hz_real : (kernelIntegral G μ qL z).toReal ≤ (M : ℝ) := by
        have h1 : (kernelIntegral G μ qL z).toReal ≤ (kernelIntegral G μ qL z_max).toReal :=
          hz_max hzL
        have h2 : ((kernelIntegral G μ qL z_max).toNNReal : ℝ) =
            (kernelIntegral G μ qL z_max).toReal := rfl
        dsimp [M]
        rw [h2]
        exact h1
      have hM_le : (M : ℝ) ≤ ((M / c₀ + 1 : ℝ≥0) : ℝ) * (c₀ : ℝ) := by
        have hc₀_ne : (c₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc₀_pos.ne'
        calc
          (M : ℝ) = ((M / c₀ : ℝ≥0) : ℝ) * (c₀ : ℝ) := by
                rw [NNReal.coe_div, div_mul_cancel₀ _ hc₀_ne]
          _ ≤ ((M / c₀ + 1 : ℝ≥0) : ℝ) * (c₀ : ℝ) := by
                gcongr
                exact le_add_of_nonneg_right zero_le_one
      have hz_enn : kernelIntegral G μ qL z ≤ ((M / c₀ + 1 : ℝ≥0) : ℝ≥0∞) * (c₀ : ℝ≥0∞) := by
        rw [kernelIntegral_apply, ← ENNReal.ofReal_toReal (hqL_fin z).ne,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        rw [kernelIntegral_apply] at hz_real
        exact ENNReal.ofReal_le_ofReal (hz_real.trans hM_le)
      calc
        (∫⁻ y, G z y * qL y ∂μ) = kernelIntegral G μ qL z :=
              (kernelIntegral_apply G μ qL z).symm
        _ ≤ ((M / c₀ + 1 : ℝ≥0) : ℝ≥0∞) * (c₀ : ℝ≥0∞) := hz_enn
        _ ≤ ((M / c₀ + 1 : ℝ≥0) : ℝ≥0∞) * w₀ z :=
              mul_le_mul_of_nonneg_left (hc₀_le z hzL) zero_le
  have hdom := le_of_isSubharmonicOn_of_le_on_compact hL
    (IsBalayageSpace.smul_mem a hw₀W) hpL_cont' hqL_fin hpL_harm.isSubharmonicOn hle_L hpL_vanish
  have hle_all : ∀ x : X, kernelIntegral G μ qL x ≤ a := fun x ↦ by
    have hx : (∫⁻ y, G x y * qL y ∂μ) ≤ (a : ℝ≥0∞) * w₀ x := by
      simpa only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] using hdom x
    calc
      kernelIntegral G μ qL x = ∫⁻ y, G x y * qL y ∂μ := kernelIntegral_apply G μ qL x
      _ ≤ (a : ℝ≥0∞) * w₀ x := hx
      _ ≤ (a : ℝ≥0∞) * 1 := mul_le_mul_of_nonneg_left (hw₀_le x) zero_le
      _ = a := mul_one _
  have hbdd : IsBoundedKernelIntegral G μ qL :=
    (isBoundedKernelIntegral_iff G μ qL).mpr ⟨a, hle_all⟩
  have hmaps : MapsToBoundedBorel G μ qL := mapsToBoundedBorel_of_sFinite hG hqL_meas hbdd
  have hcomp : IsCompactOperator (weightedKernelCLM G μ qL hmaps) :=
    isCompactOperator_weightedKernel_of_isCompact_support hw₀W hw₀_pos hw₀_le
      hG hG_pot hG_harm hL hqL_meas (fun y hy ↦ Set.indicator_of_notMem hy q)
      hqL_fin hpL_toReal' (weightedKernelCLM G μ qL hmaps)
      (fun f x ↦ by rw [weightedKernelCLM_apply, weightedKernelFun_apply])
  exact ⟨a, ha_pos, hle_all, (mem_compactOperatorClass G μ qL).mpr ⟨hmaps, hcomp⟩⟩

private lemma ennreal_sum_add_tsum_nat_add (N : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = (∑ n ∈ Finset.range N, f n) + ∑' k : ℕ, f (N + k) := by
  simpa [Nat.add_comm] using
    (Summable.sum_add_tsum_nat_add' (f := f) (k := N) CompleteLattice.summable).symm

/-- On a locally compact Hausdorff second-countable balayage space `(X, W)` admitting `w₀ ∈ W`
with `0 < w₀ ≤ 1`, if `G` is a jointly Borel measurable potential kernel with `G(·, y)` harmonic
on `X \ {y}`, `μ` is a positive Radon measure, and there exists a Borel measurable strictly
positive weight `q > 0` such that `Gq` is finite and continuous on `X`, then
`uniformIntegrableClass G μ ⊆ compactOperatorClass G μ`. -/
theorem uniformIntegrableClass_subset_compactOperatorClass_of_balayageSpace
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {w₀ : X → ℝ≥0∞} (hw₀W : w₀ ∈ W) (hw₀_pos : ∀ x, 0 < w₀ x) (hw₀_le : ∀ x, w₀ x ≤ 1)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    (hG_harm : ∀ y, IsBalayageHarmonicOn W {y}ᶜ (fun x ↦ G x y))
    (hpos : ∃ q : X → ℝ≥0∞, Measurable q ∧ (∀ x : X, 0 < q x) ∧
      (∀ x : X, kernelIntegral G μ q x < ⊤) ∧
      Continuous fun x ↦ (kernelIntegral G μ q x).toReal) :
    uniformIntegrableClass G μ ⊆ compactOperatorClass G μ := by
  obtain ⟨q, hq_meas, hq_pos, hq_fin, hq_cont⟩ := hpos
  let L := CompactExhaustion.choice X
  have hex : ∀ n : ℕ, ∃ a : ℝ≥0, 0 < a ∧
      (∀ x : X, kernelIntegral G μ ((L n).indicator q) x ≤ a) ∧
      (L n).indicator q ∈ compactOperatorClass G μ := fun n ↦
    exists_pos_bound_and_mem_compactOperatorClass_indicator_of_isCompact
      hw₀W hw₀_pos hw₀_le hG hG_pot hG_harm hq_meas hq_fin hq_cont (L.isCompact n)
  choose a ha_pos ha_bound hqn_comp using hex
  let c : ℕ → ℝ≥0 := fun n ↦ (a n)⁻¹ * ((2 : ℝ≥0)⁻¹) ^ (n + 1)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    dsimp [c]
    exact mul_pos (inv_pos.mpr (ha_pos n)) (pow_pos (by norm_num) _)
  have hca_eq : ∀ n : ℕ, (c n : ℝ≥0∞) * (a n : ℝ≥0∞) = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := fun n ↦ by
    have ha_ne : a n ≠ 0 := (ha_pos n).ne'
    have hnn : c n * a n = ((2 : ℝ≥0)⁻¹) ^ (n + 1) := by
      dsimp [c]
      rw [mul_right_comm, inv_mul_cancel₀ ha_ne, one_mul]
    rw [← ENNReal.coe_mul, hnn, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num),
      ENNReal.coe_ofNat]
  let q₀ : X → ℝ≥0∞ := fun y ↦ ∑' n : ℕ, (c n : ℝ≥0∞) * (L n).indicator q y
  have hterm_meas : ∀ n : ℕ, Measurable (fun y : X ↦ (c n : ℝ≥0∞) * (L n).indicator q y) :=
    fun n ↦ (hq_meas.indicator (L.isCompact n).isClosed.measurableSet).const_mul _
  have hq₀_meas : Measurable q₀ := Measurable.tsum hterm_meas
  have hq₀_pos : ∀ y : X, 0 < q₀ y := fun y ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (L.iUnion_eq.symm ▸ mem_univ y)
    have hterm_pos : 0 < (c n : ℝ≥0∞) * (L n).indicator q y := by
      rw [Set.indicator_of_mem hn]
      exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (hc_pos n).ne') (hq_pos y).ne'
    exact hterm_pos.trans_le (le_tsum (fun m ↦ (c m : ℝ≥0∞) * (L m).indicator q y) n)
  have hq₀_comp : q₀ ∈ compactOperatorClass G μ := by
    refine mem_compactOperatorClass_of_forall_decomp hG hq₀_meas fun ε hε ↦ ?_
    have htend : Tendsto (fun N : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨N, hN⟩ :=
      ((tendsto_order.1 htend).2 ε (ENNReal.coe_pos.mpr hε) |> eventually_atTop.mp)
    let q' : X → ℝ≥0∞ := fun y ↦ ∑ n ∈ Finset.range N, (c n : ℝ≥0∞) * (L n).indicator q y
    let q'' : X → ℝ≥0∞ := fun y ↦ ∑' k : ℕ, (c (N + k) : ℝ≥0∞) * (L (N + k)).indicator q y
    have hq'_mem : q' ∈ compactOperatorClass G μ := by
      have hfin : ∀ s : Finset ℕ,
          (fun y ↦ ∑ n ∈ s, (c n : ℝ≥0∞) * (L n).indicator q y) ∈ compactOperatorClass G μ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [show (fun y ↦ ∑ n ∈ (∅ : Finset ℕ), (c n : ℝ≥0∞) * (L n).indicator q y) = 0 from
            funext fun _ ↦ Finset.sum_empty]
          exact zero_mem_compactOperatorClass G μ
        | @insert k s hks ih =>
          have heq : (fun y ↦ ∑ n ∈ insert k s, (c n : ℝ≥0∞) * (L n).indicator q y) =
              (c k • (L k).indicator q) +
                fun y ↦ ∑ n ∈ s, (c n : ℝ≥0∞) * (L n).indicator q y := by
            ext y
            rw [Finset.sum_insert hks, Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
          rw [heq]
          exact add_mem_compactOperatorClass (smul_mem_compactOperatorClass (c k) (hqn_comp k)) ih
      exact hfin (Finset.range N)
    have hq''_meas : Measurable q'' := Measurable.tsum fun k ↦ hterm_meas (N + k)
    have hq_decomp : q₀ = q' + q'' := by
      ext y
      exact ennreal_sum_add_tsum_nat_add N fun n ↦ (c n : ℝ≥0∞) * (L n).indicator q y
    refine ⟨q', hq'_mem, q'', hq''_meas, hq_decomp, fun x ↦ ?_⟩
    have hki_tsum : kernelIntegral G μ q'' x =
        ∑' k : ℕ, (c (N + k) : ℝ≥0∞) * kernelIntegral G μ ((L (N + k)).indicator q) x := by
      rw [kernelIntegral_apply]
      have hmeas_k : ∀ k : ℕ,
          Measurable (fun y : X ↦ G x y * ((c (N + k) : ℝ≥0∞) * (L (N + k)).indicator q y)) :=
        fun k ↦ (hG.comp (measurable_prodMk_left (x := x))).mul (hterm_meas (N + k))
      have hmul_sum : (fun y : X ↦ G x y * q'' y) =
          fun y : X ↦ ∑' k : ℕ, G x y * ((c (N + k) : ℝ≥0∞) * (L (N + k)).indicator q y) := by
        ext y
        dsimp [q'']
        rw [← ENNReal.tsum_mul_left]
      rw [hmul_sum, lintegral_tsum (fun k ↦ (hmeas_k k).aemeasurable)]
      congr 1
      ext k
      have hcomm : (fun y : X ↦ G x y * ((c (N + k) : ℝ≥0∞) * (L (N + k)).indicator q y)) =
          fun y : X ↦ (c (N + k) : ℝ≥0∞) * (G x y * (L (N + k)).indicator q y) := by
        ext y
        ring
      rw [hcomm, lintegral_const_mul' _ _ ENNReal.coe_ne_top, kernelIntegral_apply]
    have htsum_bound :
        (∑' k : ℕ, (c (N + k) : ℝ≥0∞) * kernelIntegral G μ ((L (N + k)).indicator q) x) ≤
          ∑' k : ℕ, (c (N + k) : ℝ≥0∞) * (a (N + k) : ℝ≥0∞) :=
      tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (ha_bound (N + k) x)
    calc
      kernelIntegral G μ q'' x
          = ∑' k : ℕ, (c (N + k) : ℝ≥0∞) * kernelIntegral G μ ((L (N + k)).indicator q) x :=
              hki_tsum
      _ ≤ ∑' k : ℕ, (c (N + k) : ℝ≥0∞) * (a (N + k) : ℝ≥0∞) := htsum_bound
      _ = ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (N + k + 1) := by
            simp_rw [hca_eq]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ N * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1
            ext k
            rw [← pow_add, add_assoc]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ N * 1 := by
            congr 1
            have hshift : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) =
                ((2 : ℝ≥0∞)⁻¹) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := by
              rw [← ENNReal.tsum_mul_left]
              congr 1
              ext k
              rw [pow_succ']
            have hgeom : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k) = 2 := by
              have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by simp
              rw [ENNReal.tsum_geometric, hsub, inv_inv]
            rw [hshift, hgeom, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]
      _ ≤ (ε : ℝ≥0∞) := by
            rw [mul_one]
            exact (hN N le_rfl).le
  exact uniformIntegrableClass_subset_compactOperatorClass hG ⟨q₀, hq₀_comp, hq₀_pos⟩

/-- Combined equality `compactOperatorClass G μ = uniformIntegrableClass G μ` in the balayage
space setting when `uniformIntegrableClass G μ` also contains a strictly positive weight. -/
theorem compactOperatorClass_eq_uniformIntegrableClass_of_balayageSpace
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {w₀ : X → ℝ≥0∞} (hw₀W : w₀ ∈ W) (hw₀_pos : ∀ x, 0 < w₀ x) (hw₀_le : ∀ x, w₀ x ≤ 1)
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    (hG_harm : ∀ y, IsBalayageHarmonicOn W {y}ᶜ (fun x ↦ G x y))
    (hui : ∃ q₀ ∈ uniformIntegrableClass G μ, ∀ x : X, 0 < q₀ x)
    (hpos : ∃ q : X → ℝ≥0∞, Measurable q ∧ (∀ x : X, 0 < q x) ∧
      (∀ x : X, kernelIntegral G μ q x < ⊤) ∧
      Continuous fun x ↦ (kernelIntegral G μ q x).toReal) :
    compactOperatorClass G μ = uniformIntegrableClass G μ :=
  Set.Subset.antisymm (compactOperatorClass_subset_uniformIntegrableClass hG hui)
    (uniformIntegrableClass_subset_compactOperatorClass_of_balayageSpace
      hw₀W hw₀_pos hw₀_le hG hG_pot hG_harm hpos)

end BalayageKernelExample
end Papers.arxiv_2201_09080
