module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v3),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import Papers.arxiv_2207_04150.FolnerMean

import PaperLib.Dynamics.Ergodic.AbelianKronecker
import PaperLib.Dynamics.Ergodic.SpatialKroneckerFactor
import PaperLib.Topology.Algebra.Group.DenseGroupRotation
import Papers.arxiv_2207_04150.Background

/-!
# Well-Distribution, Kronecker Triple Averages, and Reduction to Compact Integrals

Formalization of §2.4 and §5 of Griesmer–Le–Lê, *Bohr sets in sumsets II:
countable abelian groups* (`arXiv:2207.04150v3`; `main.tex`).

## Main declarations
* `Papers.arxiv_2207_04150.hasUCLim_char_comp_dense`,
  `Papers.arxiv_2207_04150.eq_well_distributed`: well-distribution of dense homomorphisms into
  compact Hausdorff abelian groups.
* `Papers.arxiv_2207_04150.lem_IKronecker`,
  `Papers.arxiv_2207_04150.lem_IKronecker_real`: Lemma 5.1, evaluating
  uniform Cesàro limits of triple correlation integrals on compact group rotations via `L²`
  character approximation.
* `prop_reduce_to_integral`: Proposition 5.2, reducing the triple uniform Cesàro
  correlation average of an ergodic `G`-system to a double Haar integral on a compact abelian
  group extension of the spatial Kronecker factor.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set TopologicalAddGroup TopologicalSpace Topology
open scoped BigOperators ENNReal InnerProductSpace Pointwise symmDiff

universe u

/-! ### Section 1: Well-Distribution (§2.4) and Lemma 5.1 (`lem:IKronecker`) -/

section WellDistributedAndIKronecker

private lemma hasUCLim_const_mul_complex {G : Type*} [AddCommGroup G] {u : G → ℂ} {L : ℂ}
    (c : ℂ) (hu : HasUCLim u L) : HasUCLim (fun g ↦ c * u g) (c * L) := by
  rw [hasUCLim_def]; intro F hF
  simpa only [← Finset.mul_sum, Complex.real_smul, mul_left_comm] using
    ((hasUCLim_def _ _).mp hu F hF).const_mul c

private lemma hasUCLim_re {G : Type*} [AddCommGroup G] {u : G → ℂ} {L : ℂ}
    (hu : HasUCLim u L) : HasUCLim (fun g ↦ (u g).re) L.re :=
  (hasUCLim_iff_hasAddUCLim _ _).mpr
    (((hasUCLim_iff_hasAddUCLim _ _).mp hu).map_clm Complex.reCLM)

private lemma integral_ofReal_C {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    ∫ x, (g x : ℂ) ∂μ = ((∫ x, g x ∂μ : ℝ) : ℂ) := integral_complex_ofReal

private lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℂ μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_complex {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Well-distribution of a dense homomorphism `τ : G →ₜ+ K` on a single Pontryagin character `χ`. -/
theorem hasUCLim_char_comp_dense {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ) (χ : PontryaginDual (Multiplicative K)) :
    HasUCLim (fun g : G ↦ (χ (Multiplicative.ofAdd (τ g)) : ℂ))
      (∫ z, (χ (Multiplicative.ofAdd z) : ℂ) ∂(addHaarProb K)) := by
  classical
  rw [integral_haarCharacterCMap χ]
  by_cases hχ : χ = 1
  · subst hχ; simp only [PontryaginDual.one_apply, Circle.coe_one, ↓reduceIte]
    exact hasUCLim_const 1
  · simp only [hχ, ↓reduceIte]
    have hex_z : ∃ z : K, χ (Multiplicative.ofAdd z) ≠ 1 := by
      by_contra hall; push Not at hall
      exact hχ (PontryaginDual.ext fun x ↦ hall (Multiplicative.toAdd x))
    obtain ⟨z₀, hz₀⟩ := hex_z
    have hopen : IsOpen {z : K | χ (Multiplicative.ofAdd z) ≠ 1} :=
      isOpen_ne.preimage ((map_continuous χ).comp continuous_ofAdd)
    obtain ⟨g₀, hg₀⟩ := hτ.exists_mem_open hopen ⟨z₀, hz₀⟩
    set c : ℂ := (χ (Multiplicative.ofAdd (τ g₀)) : ℂ) - 1
    have hc : c ≠ 0 := sub_ne_zero.mpr fun heq ↦ hg₀ (Circle.coe_injective heq)
    rw [hasUCLim_def]; intro F hF
    let u : G → ℂ := fun g ↦ (χ (Multiplicative.ofAdd (τ g)) : ℂ)
    have hshift := tendsto_folner_shift_sub_zero (u := u) (B := 1) (fun g ↦ by simp [u])
      ((isFolnerSeq_iff_isAddFolnerSeq F).mp hF) g₀
    have hmul : Tendsto (fun N ↦ c⁻¹ * ((((F N).card : ℝ)⁻¹) •
        (∑ g ∈ F N, u (g₀ + g) - ∑ g ∈ F N, u g))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hshift.const_mul c⁻¹
    refine hmul.congr fun N ↦ ?_
    have hsum : ∑ g ∈ F N, u (g₀ + g) - ∑ g ∈ F N, u g = c * ∑ g ∈ F N, u g := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [u, map_add, ofAdd_add, map_mul, Circle.coe_mul, c]; ring
    change c⁻¹ * ((((F N).card : ℝ)⁻¹) • (∑ g ∈ F N, u (g₀ + g) - ∑ g ∈ F N, u g)) =
      (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, u g
    rw [hsum, Complex.real_smul, Complex.real_smul]
    calc _ = (c⁻¹ * c) * ((((F N).card : ℝ)⁻¹ : ℝ) • ∑ g ∈ F N, u g) := by
            rw [Complex.real_smul]; ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_mul, Complex.real_smul]

/-- **Well-distribution (`\label{eq:well-distributed}`, §2.4)**: if `τ : G →ₜ+ K` has dense range
into a compact Hausdorff abelian group `K`, then
`UC-lim_{g ∈ G} h (τ g) = ∫ z, h z ∂(addHaarProb K)` for every continuous function `h : C(K, ℂ)`. -/
theorem eq_well_distributed {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ) (h : C(K, ℂ)) :
    HasUCLim (fun g : G ↦ h (τ g)) (∫ z, h z ∂(addHaarProb K)) := by
  have hspan : ∀ p ∈ Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))),
      HasUCLim (fun g : G ↦ p (τ g)) (∫ z, p z ∂(addHaarProb K)) := fun p hp ↦ by
    induction hp using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨χ, rfl⟩; simpa using hasUCLim_char_comp_dense hτ χ
    | zero => simpa using hasUCLim_const (G := G) (0 : ℂ)
    | add x y _ _ hx hy =>
      simpa only [ContinuousMap.add_apply,
        integral_add (x.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))] using hx.add hy
    | smul c x _ hx =>
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using
        hasUCLim_const_mul_complex c hx
  rw [hasUCLim_def]; intro F hF; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hmem : h ∈ closure (Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))) :
        Set C(K, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, continuousMap_span_dense_in_C (K := K)]
    exact Submodule.mem_top
  obtain ⟨p, hp, hp_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hp_dist
  have hint_diff : ‖∫ z, h z ∂(addHaarProb K) - ∫ z, p z ∂(addHaarProb K)‖ ≤ ‖h - p‖ := by
    rw [← integral_sub (h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
      (ae_of_all _ fun z ↦ (h - p).norm_coe_le_norm z)).trans_eq (by simp))
  filter_upwards [(Metric.tendsto_nhds.mp ((hasUCLim_def _ _).mp (hspan p hp) F hF))
      (ε / 3) (by positivity)] with N hN
  have hpos : (0 : ℝ) < (F N).card := hF.cast_card_pos N
  have havg_diff : ‖(((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, h (τ g) -
      (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, p (τ g)‖ ≤ ‖h - p‖ := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun g _ ↦ (h - p).norm_coe_le_norm (τ g))) (by positivity)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])
  rw [dist_eq_norm] at hN ⊢
  calc ‖(((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, h (τ g) - ∫ z, h z ∂(addHaarProb K)‖
      = ‖((((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, h (τ g) -
            (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, p (τ g)) +
          ((((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, p (τ g) - ∫ z, p z ∂(addHaarProb K)) -
          (∫ z, h z ∂(addHaarProb K) - ∫ z, p z ∂(addHaarProb K))‖ := by congr 1; ring
    _ ≤ ‖(((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, h (τ g) -
            (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, p (τ g)‖ +
        ‖(((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, p (τ g) - ∫ z, p z ∂(addHaarProb K)‖ +
        ‖∫ z, h z ∂(addHaarProb K) - ∫ z, p z ∂(addHaarProb K)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

private lemma integral_norm_le_norm_toLp {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {h : K → ℂ} (hh : MemLp h 2 (addHaarProb K)) :
    ∫ z, ‖h z‖ ∂(addHaarProb K) ≤ ‖hh.toLp h‖ := by
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (μ := addHaarProb K) one_le_two hh.aestronglyMeasurable
  rw [measure_univ, ENNReal.one_rpow, mul_one,
    eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable] at h12
  have hint : ∫ z, ‖h z‖ ∂(addHaarProb K) =
      (∫⁻ z, ENNReal.ofReal ‖h z‖ ∂(addHaarProb K)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      hh.aestronglyMeasurable.norm
  have hlin : ∫⁻ z, ENNReal.ofReal ‖h z‖ ∂(addHaarProb K) =
      ∫⁻ z, ‖h z‖ₑ ∂(addHaarProb K) :=
    lintegral_congr fun z ↦ by rw [← Real.eNorm_eq_ofReal (norm_nonneg (h z)), eNorm_norm]
  rw [Lp.norm_toLp, hint, hlin]
  exact ENNReal.toReal_mono hh.eLpNorm_lt_top.ne h12

private lemma exists_charSpan_integral_norm_sub_lt {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ∈ Submodule.span ℂ
        (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))),
      ∫ z, ‖f z - p z‖ ∂(addHaarProb K) < δ := by
  have hmem : hf.toLp f ∈ closure (Submodule.span ℂ (Set.range (haarCharacterBasis K)) :
      Set (Lp ℂ 2 (addHaarProb K))) := by
    rw [← Submodule.topologicalClosure_coe, (haarCharacterBasis K).dense_span]
    exact Submodule.mem_top
  obtain ⟨v, hv, hv_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  have hlift : ∀ w ∈ Submodule.span ℂ (Set.range (haarCharacterBasis K)),
      ∃ p ∈ Submodule.span ℂ
        (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))),
        ContinuousMap.toLp 2 (addHaarProb K) ℂ p = w := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨γ, rfl⟩
      exact ⟨haarCharacterCMap γ, Submodule.subset_span ⟨γ, rfl⟩, (haarCharacterBasis_apply γ).symm⟩
    | zero =>
      exact ⟨0, Submodule.zero_mem _, Lp.ext <|
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) 0).trans
          (Lp.coeFn_zero ℂ 2 _).symm⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨px, hpx, rfl⟩; rcases hy with ⟨py, hpy, rfl⟩
      refine ⟨px + py, Submodule.add_mem _ hpx hpy, Lp.ext ?_⟩
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) (px + py),
        Lp.coeFn_add (ContinuousMap.toLp 2 (addHaarProb K) ℂ px)
          (ContinuousMap.toLp 2 (addHaarProb K) ℂ py),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) px,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) py] with z h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]; rfl
    | smul c x _ hx =>
      rcases hx with ⟨px, hpx, rfl⟩
      refine ⟨(c : ℂ) • px, Submodule.smul_mem _ c hpx, Lp.ext ?_⟩
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) ((c : ℂ) • px),
        Lp.coeFn_smul (c : ℂ) (ContinuousMap.toLp 2 (addHaarProb K) ℂ px),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) px] with z h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]; rfl
  obtain ⟨p, hp, rfl⟩ := hlift v hv
  refine ⟨p, hp, ?_⟩
  have hp_mem : MemLp (p : K → ℂ) 2 (addHaarProb K) := ContinuousMap.memLp (addHaarProb K) ℂ p
  have hsub : (hf.sub hp_mem).toLp (f - ⇑p) =
      hf.toLp f - ContinuousMap.toLp 2 (addHaarProb K) ℂ p := Lp.ext <| by
    filter_upwards [(hf.sub hp_mem).coeFn_toLp,
      Lp.coeFn_sub (hf.toLp f) (ContinuousMap.toLp 2 (addHaarProb K) ℂ p),
      hf.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K) p] with
      z h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  calc ∫ z, ‖f z - p z‖ ∂(addHaarProb K)
      ≤ ‖(hf.sub hp_mem).toLp (f - ⇑p)‖ := integral_norm_le_norm_toLp (hf.sub hp_mem)
    _ = dist (hf.toLp f) (ContinuousMap.toLp 2 (addHaarProb K) ℂ p) := by rw [hsub, dist_eq_norm]
    _ < δ := hv_dist

private lemma continuous_trilinear_charSpan {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ψ₁ ψ₂ ψ₃ : K →ₜ+ K) {p₁ p₂ p₃ : C(K, ℂ)}
    (hp₁ : p₁ ∈ Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))))
    (hp₂ : p₂ ∈ Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))))
    (hp₃ : p₃ ∈ Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ)))) :
    Continuous (fun t : K ↦
      ∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * p₃ (z + ψ₃ t) ∂(addHaarProb K)) := by
  obtain ⟨c₁, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp₁
  obtain ⟨c₂, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp₂
  obtain ⟨c₃, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp₃
  have hsum_eq (t : K) :
      ∫ z, (c₁.sum fun χ a ↦ a • haarCharacterCMap χ) (z + ψ₁ t) *
          (c₂.sum fun χ a ↦ a • haarCharacterCMap χ) (z + ψ₂ t) *
          (c₃.sum fun χ a ↦ a • haarCharacterCMap χ) (z + ψ₃ t) ∂(addHaarProb K) =
        ∑ χ₃ ∈ c₃.support, ∑ χ₂ ∈ c₂.support, ∑ χ₁ ∈ c₁.support,
          (c₁ χ₁ * c₂ χ₂ * c₃ χ₃ *
            ∫ z, haarCharacterCMap χ₁ z * haarCharacterCMap χ₂ z *
              haarCharacterCMap χ₃ z ∂(addHaarProb K)) *
          (haarCharacterCMap χ₁ (ψ₁ t) * haarCharacterCMap χ₂ (ψ₂ t) *
            haarCharacterCMap χ₃ (ψ₃ t)) := by
    have hpt (z : K) :
        (c₁.sum fun χ a ↦ a • haarCharacterCMap χ) (z + ψ₁ t) *
          (c₂.sum fun χ a ↦ a • haarCharacterCMap χ) (z + ψ₂ t) *
          (c₃.sum fun χ a ↦ a • haarCharacterCMap χ) (z + ψ₃ t) =
        ∑ χ₃ ∈ c₃.support, ∑ χ₂ ∈ c₂.support, ∑ χ₁ ∈ c₁.support,
          (c₁ χ₁ * haarCharacterCMap χ₁ (z + ψ₁ t)) *
            (c₂ χ₂ * haarCharacterCMap χ₂ (z + ψ₂ t)) *
            (c₃ χ₃ * haarCharacterCMap χ₃ (z + ψ₃ t)) := by
      simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    have hint (χ₁ χ₂ χ₃ : PontryaginDual (Multiplicative K)) :
        Integrable (fun z ↦ (c₁ χ₁ * haarCharacterCMap χ₁ (z + ψ₁ t)) *
          (c₂ χ₂ * haarCharacterCMap χ₂ (z + ψ₂ t)) *
          (c₃ χ₃ * haarCharacterCMap χ₃ (z + ψ₃ t))) (addHaarProb K) :=
      (((continuous_const.mul ((haarCharacterCMap χ₁).continuous.comp
          (continuous_id.add continuous_const))).mul
        (continuous_const.mul ((haarCharacterCMap χ₂).continuous.comp
          (continuous_id.add continuous_const)))).mul
        (continuous_const.mul ((haarCharacterCMap χ₃).continuous.comp
          (continuous_id.add continuous_const))))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp_rw [hpt]
    rw [integral_finset_sum_complex _ fun χ₃ _ ↦ integrable_finset_sum_complex _ fun χ₂ _ ↦
      integrable_finset_sum_complex _ fun χ₁ _ ↦ hint χ₁ χ₂ χ₃]
    refine Finset.sum_congr rfl fun χ₃ _ ↦ ?_
    rw [integral_finset_sum_complex _ fun χ₂ _ ↦ integrable_finset_sum_complex _ fun χ₁ _ ↦
      hint χ₁ χ₂ χ₃]
    refine Finset.sum_congr rfl fun χ₂ _ ↦ ?_
    rw [integral_finset_sum_complex _ fun χ₁ _ ↦ hint χ₁ χ₂ χ₃]
    refine Finset.sum_congr rfl fun χ₁ _ ↦ ?_
    rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [haarCharacterCMap_apply, ofAdd_add, map_mul, Circle.coe_mul]; ring
  simp_rw [hsum_eq]
  refine continuous_finset_sum_complex _ fun χ₃ _ ↦ continuous_finset_sum_complex _ fun χ₂ _ ↦
    continuous_finset_sum_complex _ fun χ₁ _ ↦ continuous_const.mul ?_
  fun_prop

private lemma norm_integral_mul3_le {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {u v w : K → ℂ} {Bu Bv Bw : ℝ} (hu : AEStronglyMeasurable u (addHaarProb K))
    (hv : AEStronglyMeasurable v (addHaarProb K)) (hw : AEStronglyMeasurable w (addHaarProb K))
    (hBu : ∀ z, ‖u z‖ ≤ Bu) (hBv : ∀ z, ‖v z‖ ≤ Bv) (hBw : ∀ z, ‖w z‖ ≤ Bw) (a b c : K) :
    ‖∫ z, u (z + a) * v (z + b) * w (z + c) ∂(addHaarProb K)‖ ≤
      Bv * Bw * ∫ z, ‖u z‖ ∂(addHaarProb K) := by
  have hBu0 : 0 ≤ Bu := (norm_nonneg _).trans (hBu 0)
  have hBv0 : 0 ≤ Bv := (norm_nonneg _).trans (hBv 0)
  have hBw0 : 0 ≤ Bw := (norm_nonneg _).trans (hBw 0)
  have hu_tr := hu.comp_measurePreserving (measurePreserving_add_right (addHaarProb K) a)
  have hv_tr := hv.comp_measurePreserving (measurePreserving_add_right (addHaarProb K) b)
  have hw_tr := hw.comp_measurePreserving (measurePreserving_add_right (addHaarProb K) c)
  have hint_u : Integrable (fun z ↦ ‖u (z + a)‖) (addHaarProb K) :=
    Integrable.of_bound hu_tr.norm Bu (ae_of_all _ fun z ↦ by simpa using hBu (z + a))
  have hint_prod : Integrable (fun z ↦ ‖u (z + a) * v (z + b) * w (z + c)‖) (addHaarProb K) :=
    Integrable.of_bound ((hu_tr.mul hv_tr).mul hw_tr).norm (Bu * Bv * Bw) (ae_of_all _ fun z ↦ by
      rw [norm_norm, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hBu _) (hBv _) (norm_nonneg _) hBu0) (hBw _) (norm_nonneg _)
        (mul_nonneg hBu0 hBv0))
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z, ‖u (z + a) * v (z + b) * w (z + c)‖ ∂(addHaarProb K)
      ≤ ∫ z, Bv * Bw * ‖u (z + a)‖ ∂(addHaarProb K) :=
        integral_mono hint_prod (hint_u.const_mul _) fun z ↦ by
          rw [norm_mul, norm_mul]
          calc ‖u (z + a)‖ * ‖v (z + b)‖ * ‖w (z + c)‖
              ≤ ‖u (z + a)‖ * Bv * Bw :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hBv _) (norm_nonneg _)) (hBw _)
                  (norm_nonneg _) (mul_nonneg (norm_nonneg _) hBv0)
            _ = Bv * Bw * ‖u (z + a)‖ := by ring
    _ = Bv * Bw * ∫ z, ‖u z‖ ∂(addHaarProb K) := by
        rw [integral_const_mul, integral_addHaarProb_add_right a (fun y ↦ ‖u y‖)]

private lemma continuous_trilinear_integral {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ψ₁ ψ₂ ψ₃ : K →ₜ+ K) {f₁ f₂ f₃ : K → ℂ} {M : ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (addHaarProb K))
    (hf₂ : AEStronglyMeasurable f₂ (addHaarProb K))
    (hf₃ : AEStronglyMeasurable f₃ (addHaarProb K))
    (hb₁ : ∀ z, ‖f₁ z‖ ≤ M) (hb₂ : ∀ z, ‖f₂ z‖ ≤ M) (hb₃ : ∀ z, ‖f₃ z‖ ≤ M) :
    Continuous (fun t : K ↦
      ∫ z, f₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)) := by
  let F : K → ℂ := fun t ↦ ∫ z, f₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)
  set M₁ : ℝ := max M 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hb₁' (z : K) : ‖f₁ z‖ ≤ M₁ := (hb₁ z).trans (le_max_left M 1)
  have hb₂' (z : K) : ‖f₂ z‖ ≤ M₁ := (hb₂ z).trans (le_max_left M 1)
  have hb₃' (z : K) : ‖f₃ z‖ ≤ M₁ := (hb₃ z).trans (le_max_left M 1)
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ P : K → ℂ, Continuous P ∧ ∀ t : K, ‖F t - P t‖ < ε := by
    obtain ⟨p₁, hp₁_span, hp₁_lt⟩ := exists_charSpan_integral_norm_sub_lt
      (MemLp.of_bound hf₁ M₁ (ae_of_all _ hb₁')) (show 0 < ε / (3 * M₁ * M₁) by positivity)
    set B₁ : ℝ := max ‖p₁‖ 1
    have hB₁ : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨p₂, hp₂_span, hp₂_lt⟩ := exists_charSpan_integral_norm_sub_lt
      (MemLp.of_bound hf₂ M₁ (ae_of_all _ hb₂')) (show 0 < ε / (3 * B₁ * M₁) by positivity)
    set B₂ : ℝ := max ‖p₂‖ 1
    have hB₂ : 0 < B₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨p₃, hp₃_span, hp₃_lt⟩ := exists_charSpan_integral_norm_sub_lt
      (MemLp.of_bound hf₃ M₁ (ae_of_all _ hb₃')) (show 0 < ε / (3 * B₁ * B₂) by positivity)
    have hp1b (z : K) : ‖p₁ z‖ ≤ B₁ := (p₁.norm_coe_le_norm z).trans (le_max_left _ _)
    have hp2b (z : K) : ‖p₂ z‖ ≤ B₂ := (p₂.norm_coe_le_norm z).trans (le_max_left _ _)
    refine ⟨fun t ↦ ∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * p₃ (z + ψ₃ t) ∂(addHaarProb K),
      continuous_trilinear_charSpan ψ₁ ψ₂ ψ₃ hp₁_span hp₂_span hp₃_span, fun t ↦ ?_⟩
    have hint3 {a b c : K → ℂ} {Ba Bb Bc : ℝ}
        (ha : AEStronglyMeasurable a (addHaarProb K))
        (hb : AEStronglyMeasurable b (addHaarProb K))
        (hc : AEStronglyMeasurable c (addHaarProb K))
        (hBa : ∀ z, ‖a z‖ ≤ Ba) (hBb : ∀ z, ‖b z‖ ≤ Bb) (hBc : ∀ z, ‖c z‖ ≤ Bc) :
        Integrable (fun z ↦ a (z + ψ₁ t) * b (z + ψ₂ t) * c (z + ψ₃ t)) (addHaarProb K) :=
      Integrable.of_bound
        (((ha.comp_measurePreserving (measurePreserving_add_right _ _)).mul
          (hb.comp_measurePreserving (measurePreserving_add_right _ _))).mul
          (hc.comp_measurePreserving (measurePreserving_add_right _ _))) (Ba * Bb * Bc)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (hBa _) (hBb _) (norm_nonneg _)
            ((norm_nonneg _).trans (hBa 0))) (hBc _) (norm_nonneg _)
            (mul_nonneg ((norm_nonneg _).trans (hBa 0)) ((norm_nonneg _).trans (hBb 0))))
    have hsplit : F t - ∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * p₃ (z + ψ₃ t) ∂(addHaarProb K) =
        (∫ z, (f₁ - ⇑p₁) (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)) +
        (∫ z, (f₂ - ⇑p₂) (z + ψ₂ t) * p₁ (z + ψ₁ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)) +
        (∫ z, (f₃ - ⇑p₃) (z + ψ₃ t) * p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) ∂(addHaarProb K)) := by
      have hi1 := hint3 hf₁ hf₂ hf₃ hb₁' hb₂' hb₃'
      have hi2 := hint3 p₁.continuous.aestronglyMeasurable hf₂ hf₃ hp1b hb₂' hb₃'
      have hi3 := hint3 p₁.continuous.aestronglyMeasurable p₂.continuous.aestronglyMeasurable
        hf₃ hp1b hp2b hb₃'
      have hi4 := hint3 p₁.continuous.aestronglyMeasurable p₂.continuous.aestronglyMeasurable
        p₃.continuous.aestronglyMeasurable hp1b hp2b (fun z ↦ p₃.norm_coe_le_norm z)
      calc F t - ∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * p₃ (z + ψ₃ t) ∂(addHaarProb K)
          = (F t - ∫ z, p₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)) +
            ((∫ z, p₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)) -
              (∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K))) +
            ((∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K)) -
              (∫ z, p₁ (z + ψ₁ t) * p₂ (z + ψ₂ t) * p₃ (z + ψ₃ t) ∂(addHaarProb K))) := by ring
        _ = _ := by
            rw [← integral_sub hi1 hi2, ← integral_sub hi2 hi3, ← integral_sub hi3 hi4]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
            · exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring)
            · exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring)
            · exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring)
    have h1 := norm_integral_mul3_le (hf₁.sub p₁.continuous.aestronglyMeasurable) hf₂ hf₃
      (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hb₁' z) (hp1b z))) hb₂' hb₃'
      (ψ₁ t) (ψ₂ t) (ψ₃ t)
    have h2 := norm_integral_mul3_le (hf₂.sub p₂.continuous.aestronglyMeasurable)
      p₁.continuous.aestronglyMeasurable hf₃
      (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hb₂' z) (hp2b z))) hp1b hb₃'
      (ψ₂ t) (ψ₁ t) (ψ₃ t)
    have h3 := norm_integral_mul3_le (hf₃.sub p₃.continuous.aestronglyMeasurable)
      p₁.continuous.aestronglyMeasurable p₂.continuous.aestronglyMeasurable
      (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hb₃' z) (p₃.norm_coe_le_norm z))) hp1b hp2b
      (ψ₃ t) (ψ₁ t) (ψ₂ t)
    simp only [Pi.sub_apply] at hsplit h1 h2 h3
    have hlt₁ : M₁ * M₁ * ∫ z, ‖f₁ z - p₁ z‖ ∂(addHaarProb K) < ε / 3 := by
      calc M₁ * M₁ * ∫ z, ‖f₁ z - p₁ z‖ ∂(addHaarProb K)
          < M₁ * M₁ * (ε / (3 * M₁ * M₁)) := by gcongr
        _ = ε / 3 := by field_simp [hM₁.ne']
    have hlt₂ : B₁ * M₁ * ∫ z, ‖f₂ z - p₂ z‖ ∂(addHaarProb K) < ε / 3 := by
      calc B₁ * M₁ * ∫ z, ‖f₂ z - p₂ z‖ ∂(addHaarProb K)
          < B₁ * M₁ * (ε / (3 * B₁ * M₁)) := by gcongr
        _ = ε / 3 := by field_simp [hB₁.ne', hM₁.ne']
    have hlt₃ : B₁ * B₂ * ∫ z, ‖f₃ z - p₃ z‖ ∂(addHaarProb K) < ε / 3 := by
      calc B₁ * B₂ * ∫ z, ‖f₃ z - p₃ z‖ ∂(addHaarProb K)
          < B₁ * B₂ * (ε / (3 * B₁ * B₂)) := by gcongr
        _ = ε / 3 := by field_simp [hB₁.ne', hB₂.ne']
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨P, hP_cont, hP_close⟩ := happrox (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hP_cont.continuousAt (ε / 3) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  calc ‖F t - F t₀‖ = ‖(F t - P t) + (P t - P t₀) - (F t₀ - P t₀)‖ := by congr 1; ring
    _ ≤ ‖F t - P t‖ + ‖P t - P t₀‖ + ‖F t₀ - P t₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith [hP_close t, hP_close t₀]

/-- **Lemma 5.1 (`\label{lem:IKronecker}`, complex form)**: if `τ : G →ₜ+ K` has dense range and
`ψᵢ ∘ τ = τ ∘ φᵢ`, then for all bounded a.e.-strongly-measurable `f₁, f₂, f₃ : K → ℂ`, the uniform
Cesàro limit of `∫ z, f₁(z + τ(φ₁ g)) f₂(z + τ(φ₂ g)) f₃(z + τ(φ₃ g))` equals the double Haar
integral `∬ f₁(z + ψ₁ t) f₂(z + ψ₂ t) f₃(z + ψ₃ t)`. -/
theorem lem_IKronecker {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (φ₁ φ₂ φ₃ : G →+ G) (ψ₁ ψ₂ ψ₃ : K →ₜ+ K)
    (h₁ : ∀ g : G, ψ₁ (τ g) = τ (φ₁ g)) (h₂ : ∀ g : G, ψ₂ (τ g) = τ (φ₂ g))
    (h₃ : ∀ g : G, ψ₃ (τ g) = τ (φ₃ g))
    {f₁ f₂ f₃ : K → ℂ} {M : ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (addHaarProb K))
    (hf₂ : AEStronglyMeasurable f₂ (addHaarProb K))
    (hf₃ : AEStronglyMeasurable f₃ (addHaarProb K))
    (hb₁ : ∀ z, ‖f₁ z‖ ≤ M) (hb₂ : ∀ z, ‖f₂ z‖ ≤ M) (hb₃ : ∀ z, ‖f₃ z‖ ≤ M) :
    HasUCLim
      (fun g : G ↦ ∫ z, f₁ (z + τ (φ₁ g)) * f₂ (z + τ (φ₂ g)) * f₃ (z + τ (φ₃ g))
        ∂(addHaarProb K))
      (∫ t, ∫ z, f₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t)
        ∂(addHaarProb K) ∂(addHaarProb K)) := by
  let h : C(K, ℂ) :=
    ⟨fun t ↦ ∫ z, f₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t) ∂(addHaarProb K),
      continuous_trilinear_integral ψ₁ ψ₂ ψ₃ hf₁ hf₂ hf₃ hb₁ hb₂ hb₃⟩
  refine (eq_well_distributed hτ h).congr fun g ↦ ?_
  change ∫ z, f₁ (z + ψ₁ (τ g)) * f₂ (z + ψ₂ (τ g)) * f₃ (z + ψ₃ (τ g)) ∂(addHaarProb K) = _
  simp only [h₁, h₂, h₃]

/-- **Lemma 5.1 (`\label{lem:IKronecker}`, real form)**: real-valued specialization of
`lem_IKronecker`. -/
theorem lem_IKronecker_real {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ)
    (φ₁ φ₂ φ₃ : G →+ G) (ψ₁ ψ₂ ψ₃ : K →ₜ+ K)
    (h₁ : ∀ g : G, ψ₁ (τ g) = τ (φ₁ g)) (h₂ : ∀ g : G, ψ₂ (τ g) = τ (φ₂ g))
    (h₃ : ∀ g : G, ψ₃ (τ g) = τ (φ₃ g))
    {f₁ f₂ f₃ : K → ℝ} {M : ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (addHaarProb K))
    (hf₂ : AEStronglyMeasurable f₂ (addHaarProb K))
    (hf₃ : AEStronglyMeasurable f₃ (addHaarProb K))
    (hb₁ : ∀ z, ‖f₁ z‖ ≤ M) (hb₂ : ∀ z, ‖f₂ z‖ ≤ M) (hb₃ : ∀ z, ‖f₃ z‖ ≤ M) :
    HasUCLim
      (fun g : G ↦ ∫ z, f₁ (z + τ (φ₁ g)) * f₂ (z + τ (φ₂ g)) * f₃ (z + τ (φ₃ g))
        ∂(addHaarProb K))
      (∫ t, ∫ z, f₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t)
        ∂(addHaarProb K) ∂(addHaarProb K)) := by
  have hre := hasUCLim_re <| lem_IKronecker hτ φ₁ φ₂ φ₃ ψ₁ ψ₂ ψ₃ h₁ h₂ h₃
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf₁)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf₂)
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf₃)
    (fun z ↦ by simpa using hb₁ z) (fun z ↦ by simpa using hb₂ z) (fun z ↦ by simpa using hb₃ z)
  have hrhs : (∫ t, ∫ z, (f₁ (z + ψ₁ t) : ℂ) * (f₂ (z + ψ₂ t) : ℂ) * (f₃ (z + ψ₃ t) : ℂ)
        ∂(addHaarProb K) ∂(addHaarProb K)).re =
      ∫ t, ∫ z, f₁ (z + ψ₁ t) * f₂ (z + ψ₂ t) * f₃ (z + ψ₃ t)
        ∂(addHaarProb K) ∂(addHaarProb K) := by
    simp_rw [← Complex.ofReal_mul, integral_ofReal_C, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre.congr fun g ↦ by
    simp_rw [← Complex.ofReal_mul, integral_ofReal_C, Complex.ofReal_re]

end WellDistributedAndIKronecker

/-! ### Section 2: Reduction to a Compact Integral (§5 Proposition 5.2) -/

section ReduceToIntegral

private lemma range_neg_eq {G : Type*} [AddCommGroup G] (φ : G →+ G) : (-φ).range = φ.range := by
  ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩

private lemma range_neg_sub_eq_add {G : Type*} [AddCommGroup G] (φ₂ φ₃ : G →+ G) :
    (-φ₂ - φ₃).range = (φ₂ + φ₃).range := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩ <;>
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply,
        map_neg] at hx ⊢
      rw [← hx]; abel

private lemma compChar_add {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (φ₂ φ₃ : G →+ G) (χ : PontryaginDual (Multiplicative G)) :
    compChar (φ₂ + φ₃) continuous_of_discreteTopology χ =
      compChar φ₂ continuous_of_discreteTopology χ *
        compChar φ₃ continuous_of_discreteTopology χ :=
  PontryaginDual.ext fun x ↦ by
    change χ (Multiplicative.ofAdd (φ₂ x.toAdd + φ₃ x.toAdd)) =
      χ (Multiplicative.ofAdd (φ₂ x.toAdd)) * χ (Multiplicative.ofAdd (φ₃ x.toAdd))
    rw [ofAdd_add, map_mul]

private lemma exists_closed_subgroup_ge {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (Λ₀ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ₂ φ₃ : G →+ G) :
    ∃ Λ : Subgroup (PontryaginDual (Multiplicative G)),
      Λ₀ ≤ Λ ∧
      (∀ χ ∈ Λ, compChar φ₂ continuous_of_discreteTopology χ ∈ Λ) ∧
      (∀ χ ∈ Λ, compChar φ₃ continuous_of_discreteTopology χ ∈ Λ) := by
  let d₂ : PontryaginDual (Multiplicative G) →* PontryaginDual (Multiplicative G) :=
    (dualMap ⟨φ₂, continuous_of_discreteTopology⟩).toMonoidHom
  let d₃ : PontryaginDual (Multiplicative G) →* PontryaginDual (Multiplicative G) :=
    (dualMap ⟨φ₃, continuous_of_discreteTopology⟩).toMonoidHom
  let step : ℕ → Subgroup (PontryaginDual (Multiplicative G)) :=
    Nat.rec Λ₀ fun _ S ↦ S ⊔ S.map d₂ ⊔ S.map d₃
  have hmono : Monotone step := monotone_nat_of_le_succ fun n ↦ le_sup_left.trans le_sup_left
  let Λ : Subgroup (PontryaginDual (Multiplicative G)) := ⨆ n : ℕ, step n
  refine ⟨Λ, le_iSup step 0, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hχ
    exact le_iSup step (n + 1) (Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨χ, hn, rfl⟩))
  · obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp hχ
    exact le_iSup step (n + 1) (Subgroup.mem_sup_right ⟨χ, hn, rfl⟩)

private lemma memLp_top_ofReal_of_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Measurable g) (hIcc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun x ↦ (g x : ℂ)) ⊤ μ :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp hg).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hIcc x).1]; exact (hIcc x).2)

private lemma eq_kroneckerProj_of_mem_of_orth {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) {u v : Lp ℂ 2 μ}
    (hv : v ∈ abelianKroneckerSubspace T hT_mp)
    (horth : u - v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ) :
    v = abelianKroneckerProj T hT_mp u := by
  have hsplit : u = v + (u - v) := by abel
  conv_rhs => rw [hsplit, map_add, (abelianKroneckerProj_eq_self_iff hT_mp).mpr hv,
    (abelianKroneckerProj_eq_zero_iff hT_mp).mpr horth, add_zero]

private lemma integral_comp_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hg)]

/-- **Proposition 5.2**: for an ergodic
measure-preserving `G`-system `(X, μ, T)` with separable `L²(μ)`, measurable `f : X → [0, 1]`, and
endomorphisms `φ₂, φ₃ : G →+ G` such that `φ₂, φ₃, φ₂ + φ₃` have finite-index ranges, there exist
a compact Hausdorff Borel abelian group `K`, a dense homomorphism `τ : G →ₜ+ K`, continuous
endomorphisms `ψ₂, ψ₃ : K →ₜ+ K` intertwining `φ₂, φ₃` with finite-index ranges bounded by the
corresponding discrete indices, and measurable `fK : K → [0, 1]` with `∫ fK = ∫ f` such that for
every `w : G`, the uniform Cesàro limit of `∫ f · T_{φ₃ g} f · T_{w - φ₂ g} f` equals the double
Haar integral `∬ fK(z) fK(z + ψ₃ t) fK(z + τ w - ψ₂ t)`. -/
theorem prop_reduce_to_integral {G : Type u} {X : Type*}
    [AddCommGroup G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    {T : G → X → X} (hT_zero : T 0 = id) (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (φ₂ φ₃ : G →+ G) [φ₂.range.FiniteIndex] [φ₃.range.FiniteIndex]
    [(φ₂ + φ₃).range.FiniteIndex] :
    ∃ (K : Type u) (_ : AddCommGroup K) (_ : TopologicalSpace K) (_ : IsTopologicalAddGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (τ : G →ₜ+ K) (ψ₂ ψ₃ : K →ₜ+ K) (fK : K → ℝ),
      DenseRange τ ∧ Measurable fK ∧ (∀ z, fK z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∫ z, fK z ∂(addHaarProb K) = ∫ x, f x ∂μ) ∧
      (∀ g : G, ψ₂ (τ g) = τ (φ₂ g)) ∧ (∀ g : G, ψ₃ (τ g) = τ (φ₃ g)) ∧
      ψ₂.toAddMonoidHom.range.FiniteIndex ∧
      ψ₃.toAddMonoidHom.range.FiniteIndex ∧
      (ψ₂ + ψ₃).toAddMonoidHom.range.FiniteIndex ∧
      ψ₂.toAddMonoidHom.range.index ≤ φ₂.range.index ∧
      ψ₃.toAddMonoidHom.range.index ≤ φ₃.range.index ∧
      (ψ₂ + ψ₃).toAddMonoidHom.range.index ≤ (φ₂ + φ₃).range.index ∧
      ∀ w : G,
        HasUCLim (fun g : G ↦ ∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ)
          (∫ t, ∫ z, fK z * fK (z + ψ₃ t) * fK (z + τ w - ψ₂ t)
            ∂(addHaarProb K) ∂(addHaarProb K)) := by
  let Λ₀ := spatialEigenvalueSubgroup T hT_mp hT_erg
  obtain ⟨π, hπ_mp, -, hπ_meas, hπ_equiv, hπ_range, -⟩ := lem_rotations_kronecker hT_mp hT_erg
  let Z := DiscreteDual Λ₀; let τ₀ : G →ₜ+ Z := evalToDual Λ₀
  let fZ : Z → ℝ := factorCondExp π μ (addHaarProb Z) f
  have hfZ_meas : Measurable fZ := measurable_factorCondExp π μ (addHaarProb Z) f
  have hfZ_mem : ∀ z, fZ z ∈ Set.Icc (0 : ℝ) 1 := factorCondExp_mem_Icc π μ (addHaarProb Z) f
  have hrange_eq : LinearMap.range (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ π hπ_mp
      ).toLinearMap = abelianKroneckerSubspace T hT_mp := by
    rw [abelianKroneckerSubspace_def]
    have hk (g : G) (v : Lp ℂ 2 μ) :
        koopmanOp T hT_mp g v = Lp.compMeasurePreserving (T g) (hT_mp g) v := by
      rw [koopmanOp_def]; rfl
    simpa only [hk] using hπ_range
  obtain ⟨Λ, hΛ₀_le, hΛ₂, hΛ₃⟩ := exists_closed_subgroup_ge Λ₀ φ₂ φ₃
  have hΛ₂₃ : ∀ χ ∈ Λ, compChar (φ₂ + φ₃) continuous_of_discreteTopology χ ∈ Λ := fun χ hχ ↦ by
    rw [compChar_add]; exact Λ.mul_mem (hΛ₂ χ hχ) (hΛ₃ χ hχ)
  let K := DiscreteDual Λ; let τ : G →ₜ+ K := evalToDual Λ
  let ψ₂ : K →ₜ+ K := inducedDualEndoDiscrete Λ φ₂ hΛ₂
  let ψ₃ : K →ₜ+ K := inducedDualEndoDiscrete Λ φ₃ hΛ₃
  let ψ₂₃ : K →ₜ+ K := inducedDualEndoDiscrete Λ (φ₂ + φ₃) hΛ₂₃
  have hsum_endo : ψ₂ + ψ₃ = ψ₂₃ := ContinuousAddMonoidHom.ext fun ψ ↦ DiscreteDual.ext fun χ ↦ by
    change (ψ₂ ψ + ψ₃ ψ) χ = _
    rw [DiscreteDual.add_apply, inducedDualEndoDiscrete_apply, inducedDualEndoDiscrete_apply,
      inducedDualEndoDiscrete_apply, ← DiscreteDual.apply_mul]
    congr 1; exact Subtype.ext (compChar_add φ₂ φ₃ χ.1).symm
  obtain ⟨hfi₂, hidx₂⟩ := inducedDualEndoDiscrete_finiteIndex_and_index_range_le Λ φ₂ hΛ₂
  obtain ⟨hfi₃, hidx₃⟩ := inducedDualEndoDiscrete_finiteIndex_and_index_range_le Λ φ₃ hΛ₃
  obtain ⟨hfi₂₃, hidx₂₃⟩ := inducedDualEndoDiscrete_finiteIndex_and_index_range_le Λ (φ₂ + φ₃) hΛ₂₃
  let p : K →ₜ+ Z := restrictDual hΛ₀_le; let fK : K → ℝ := fZ ∘ p
  have hp_mp : MeasurePreserving p (addHaarProb K) (addHaarProb Z) :=
    measurePreserving_restrictDual hΛ₀_le
  have hfK_meas : Measurable fK := hfZ_meas.comp p.continuous.measurable
  have hfK_mem : ∀ z, fK z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ hfZ_mem (p z)
  have hfK_int : ∫ z, fK z ∂(addHaarProb K) = ∫ x, f x ∂μ :=
    (integral_comp_measurePreserving hp_mp hfZ_meas.aestronglyMeasurable).trans
      (integral_factorCondExp hπ_mp hf_meas hf_mem)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, τ, ψ₂, ψ₃, fK, denseRange_evalToDual Λ, hfK_meas, hfK_mem,
    hfK_int, inducedDualEndoDiscrete_evalToDual Λ φ₂ hΛ₂,
    inducedDualEndoDiscrete_evalToDual Λ φ₃ hΛ₃, hfi₂, hfi₃, hsum_endo ▸ hfi₂₃,
    hidx₂, hidx₃, hsum_endo ▸ hidx₂₃, fun w ↦ ?_⟩
  have hfi_neg₂ : (-φ₂).range.FiniteIndex := by rw [range_neg_eq]; infer_instance
  have hfi_diff : (-φ₂ - φ₃).range.FiniteIndex := by rw [range_neg_sub_eq_add]; infer_instance
  let fC : X → ℂ := fun x ↦ (f x : ℂ); let fCw : X → ℂ := fun x ↦ (f (T w x) : ℂ)
  let pC : X → ℂ := fun x ↦ (fZ (π x) : ℂ); let pCw : X → ℂ := fun x ↦ (fZ (π x + τ₀ w) : ℂ)
  have hfC_top : MemLp fC ⊤ μ := memLp_top_ofReal_of_Icc hf_meas hf_mem
  have hfCw_top : MemLp fCw ⊤ μ := hfC_top.comp_measurePreserving (hT_mp w)
  have hpC_top : MemLp pC ⊤ μ := memLp_top_ofReal_of_Icc (hfZ_meas.comp hπ_meas) (fun _ ↦ hfZ_mem _)
  have hpCw_top : MemLp pCw ⊤ μ := memLp_top_ofReal_of_Icc
    (hfZ_meas.comp ((continuous_id.add continuous_const).measurable.comp hπ_meas))
      (fun _ ↦ hfZ_mem _)
  have hpC_proj : (hpC_top.mono_exponent le_top).toLp pC =
      abelianKroneckerProj T hT_mp ((hfC_top.mono_exponent le_top).toLp fC) := by
    refine eq_kroneckerProj_of_mem_of_orth hT_mp ?_ ?_
    · rw [← hrange_eq]
      refine ⟨(memLp_ofReal_factorCondExp π μ (addHaarProb Z) f).toLp (fun z ↦ (fZ z : ℂ)),
        Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_compMeasurePreserving
          ((memLp_ofReal_factorCondExp π μ (addHaarProb Z) f).toLp (fun z ↦ (fZ z : ℂ))) hπ_mp,
        hπ_mp.quasiMeasurePreserving.ae_eq_comp
          (memLp_ofReal_factorCondExp π μ (addHaarProb Z) f).coeFn_toLp,
        (hpC_top.mono_exponent le_top).coeFn_toLp] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    · rw [← hrange_eq]
      exact sub_factorCondExp_mem_orthogonal hπ_mp hf_meas hf_mem
        (hfC_top.mono_exponent le_top).coeFn_toLp (hpC_top.mono_exponent le_top).coeFn_toLp
  have hpCw_proj : (hpCw_top.mono_exponent le_top).toLp pCw =
      abelianKroneckerProj T hT_mp ((hfCw_top.mono_exponent le_top).toLp fCw) := by
    let u : Lp ℂ 2 μ := (hfC_top.mono_exponent le_top).toLp fC
    let v : Lp ℂ 2 μ := (hpC_top.mono_exponent le_top).toLp pC
    let u₂ : Lp ℂ 2 μ := (hfCw_top.mono_exponent le_top).toLp fCw
    let v₂ : Lp ℂ 2 μ := (hpCw_top.mono_exponent le_top).toLp pCw
    have hu₂_eq : u₂ = koopmanOp T hT_mp w u := Lp.ext <| by
      filter_upwards [(hfCw_top.mono_exponent le_top).coeFn_toLp, coeFn_koopmanOp T hT_mp w u,
        (hT_mp w).quasiMeasurePreserving.ae_eq_comp (hfC_top.mono_exponent le_top).coeFn_toLp] with
        x h1 h2 h3
      exact h1.trans (h3.symm.trans h2.symm)
    have hv₂_eq : v₂ = koopmanOp T hT_mp w v := Lp.ext <| by
      filter_upwards [(hpCw_top.mono_exponent le_top).coeFn_toLp, coeFn_koopmanOp T hT_mp w v,
        (hT_mp w).quasiMeasurePreserving.ae_eq_comp (hpC_top.mono_exponent le_top).coeFn_toLp,
        hπ_equiv w] with x h1 h2 h3 h4
      have h3' : v (T w x) = (fZ (π (T w x)) : ℂ) := h3
      rw [h1, h2, h3', h4]
    refine eq_kroneckerProj_of_mem_of_orth hT_mp ?_ ?_
    · rw [← hrange_eq]
      have hmemZ : MemLp (fun z ↦ (fZ (z + τ₀ w) : ℂ)) 2 (addHaarProb Z) :=
        (memLp_ofReal_factorCondExp π μ (addHaarProb Z) f).comp_measurePreserving
          (measurePreserving_add_right (addHaarProb Z) (τ₀ w))
      refine ⟨hmemZ.toLp (fun z ↦ (fZ (z + τ₀ w) : ℂ)), Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (hmemZ.toLp (fun z ↦ (fZ (z + τ₀ w) : ℂ))) hπ_mp,
        hπ_mp.quasiMeasurePreserving.ae_eq_comp hmemZ.coeFn_toLp,
        (hpCw_top.mono_exponent le_top).coeFn_toLp] with x h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    · rw [mem_abelianKroneckerSubspace_orthogonal_iff]
      intro χ e he
      change ⟪e, u₂ - v₂⟫_ℂ = 0
      have hinner := inner_koopmanOp_left hT_zero hT_add hT_mp (-w) e (u - v)
      rw [neg_neg] at hinner
      rw [hu₂_eq, hv₂_eq, ← map_sub, ← hinner, he (-w), inner_smul_left]
      have huv_orth : u - v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ := by
        dsimp only [u, v]
        rw [hpC_proj]
        exact sub_abelianKroneckerProj_mem_orthogonal hT_mp _
      rw [(Submodule.mem_orthogonal _ _).mp huv_orth e
        (mem_abelianKroneckerSubspace_of_eigenvector hT_mp he), mul_zero]
  have hmeasZ (g : G) : Measurable
      (fun z : Z ↦ fZ z * fZ (z + τ₀ (φ₃ g)) * fZ (z + τ₀ w - τ₀ (φ₂ g))) :=
    (hfZ_meas.mul (hfZ_meas.comp (continuous_id.add continuous_const).measurable)).mul
      (hfZ_meas.comp ((continuous_id.sub continuous_const).measurable.comp
        (continuous_id.add continuous_const).measurable))
  have hdiff_R : HasUCLim (fun g : G ↦
      (∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ) -
      (∫ z, fZ z * fZ (z + τ₀ (φ₃ g)) * fZ (z + τ₀ w - τ₀ (φ₂ g)) ∂(addHaarProb Z))) 0 := by
    have hre := hasUCLim_re <| (hasUCLim_iff_hasAddUCLim _ _).mpr <|
      hasAddUCLim_threeTerm_eq_kroneckerProj hT_zero hT_add hT_mp hT_erg
        (φ := φ₃) (ψ := -φ₂) hfC_top hfC_top hfCw_top hpC_top hpC_top hpCw_top
        hpC_proj hpC_proj hpCw_proj
    rw [Complex.zero_re] at hre
    refine hre.congr fun g ↦ ?_
    have hf_eq : ∫ x, fC x * fC (T (φ₃ g) x) * fCw (T ((-φ₂) g) x) ∂μ =
        ((∫ x, f x * f (T (φ₃ g) x) * f (T (w - φ₂ g) x) ∂μ : ℝ) : ℂ) := by
      rw [← integral_ofReal_C]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hTw : T w (T ((-φ₂) g) x) = T (w - φ₂ g) x := by
        change (T w ∘ T (-φ₂ g)) x = _; rw [← hT_add, ← sub_eq_add_neg]
      simp only [fC, fCw, hTw, Complex.ofReal_mul]
    have hp_eq : ∫ x, pC x * pC (T (φ₃ g) x) * pCw (T ((-φ₂) g) x) ∂μ =
        ((∫ z, fZ z * fZ (z + τ₀ (φ₃ g)) * fZ (z + τ₀ w - τ₀ (φ₂ g)) ∂(addHaarProb Z) : ℝ) :
          ℂ) := by
      rw [← integral_ofReal_C]
      have hcomp : ∫ x, pC x * pC (T (φ₃ g) x) * pCw (T ((-φ₂) g) x) ∂μ =
          ∫ x, ((fZ (π x) * fZ (π x + τ₀ (φ₃ g)) * fZ (π x + τ₀ w - τ₀ (φ₂ g)) : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hπ_equiv (φ₃ g), hπ_equiv ((-φ₂) g)] with x hx3 hx2
        have hx3' : π (T (φ₃ g) x) = π x + τ₀ (φ₃ g) := hx3
        have hx2' : π (T ((-φ₂) g) x) = π x + τ₀ ((-φ₂) g) := hx2
        have hsub : π x + τ₀ ((-φ₂) g) + τ₀ w = π x + τ₀ w - τ₀ (φ₂ g) := by
          simp only [AddMonoidHom.neg_apply, map_neg]; abel
        simp only [pC, pCw, hx3', hx2', hsub, Complex.ofReal_mul]
      exact hcomp.trans (integral_comp_measurePreserving hπ_mp
        (Complex.measurable_ofReal.comp (hmeasZ g)).aestronglyMeasurable)
    rw [hf_eq, hp_eq, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hK_lim : HasUCLim (fun g : G ↦
      ∫ z, fZ z * fZ (z + τ₀ (φ₃ g)) * fZ (z + τ₀ w - τ₀ (φ₂ g)) ∂(addHaarProb Z))
      (∫ t, ∫ z, fK z * fK (z + ψ₃ t) * fK (z + τ w - ψ₂ t)
        ∂(addHaarProb K) ∂(addHaarProb K)) := by
    let negψ₂ : K →ₜ+ K := ⟨-ψ₂.toAddMonoidHom, ψ₂.continuous.neg⟩
    have hIK := lem_IKronecker_real (denseRange_evalToDual Λ) 0 φ₃ (-φ₂) 0 ψ₃ negψ₂
      (fun _ ↦ by simp) (inducedDualEndoDiscrete_evalToDual Λ φ₃ hΛ₃)
      (fun g ↦ by
        change -ψ₂ (τ g) = τ (-φ₂ g)
        rw [map_neg, inducedDualEndoDiscrete_evalToDual])
      (f₁ := fK) (f₂ := fK) (f₃ := fun z ↦ fK (z + τ w)) (M := 1)
      hfK_meas.aestronglyMeasurable hfK_meas.aestronglyMeasurable
      (hfK_meas.comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      (fun z ↦ by rw [Real.norm_of_nonneg (hfK_mem z).1]; exact (hfK_mem z).2)
      (fun z ↦ by rw [Real.norm_of_nonneg (hfK_mem z).1]; exact (hfK_mem z).2)
      (fun z ↦ by rw [Real.norm_of_nonneg (hfK_mem _).1]; exact (hfK_mem _).2)
    have hrhs_eq : (∫ t, ∫ z, fK (z + (0 : K →ₜ+ K) t) * fK (z + ψ₃ t) *
        fK (z + negψ₂ t + τ w) ∂(addHaarProb K) ∂(addHaarProb K)) =
        ∫ t, ∫ z, fK z * fK (z + ψ₃ t) * fK (z + τ w - ψ₂ t)
          ∂(addHaarProb K) ∂(addHaarProb K) :=
      integral_congr_ae (ae_of_all _ fun t ↦ integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only
        have h0 : z + (0 : K →ₜ+ K) t = z := add_zero z
        have h1 : z + negψ₂ t + τ w = z + τ w - ψ₂ t := by change z + (-ψ₂ t) + τ w = _; abel
        rw [h0, h1]))
    rw [hrhs_eq] at hIK
    refine hIK.congr fun g ↦ ?_
    have hlhs_p : (∫ z, fK (z + τ ((0 : G →+ G) g)) * fK (z + τ (φ₃ g)) *
        fK (z + τ ((-φ₂) g) + τ w) ∂(addHaarProb K)) =
        ∫ z, fZ (p z) * fZ (p z + τ₀ (φ₃ g)) * fZ (p z + τ₀ w - τ₀ (φ₂ g)) ∂(addHaarProb K) :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        have h0 : p (z + τ ((0 : G →+ G) g)) = p z := by
          rw [AddMonoidHom.zero_apply, map_zero, add_zero]
        have h1 : p (z + τ (φ₃ g)) = p z + τ₀ (φ₃ g) := by
          rw [map_add]; exact congrArg (p z + ·) (restrictDual_evalToDual hΛ₀_le (φ₃ g))
        have h2 : p (z + τ ((-φ₂) g) + τ w) = p z + τ₀ w - τ₀ (φ₂ g) := by
          rw [map_add, map_add, AddMonoidHom.neg_apply, map_neg, map_neg]
          change p z + -restrictDual hΛ₀_le (evalToDual Λ (φ₂ g)) +
            restrictDual hΛ₀_le (evalToDual Λ w) = p z + τ₀ w - τ₀ (φ₂ g)
          rw [restrictDual_evalToDual, restrictDual_evalToDual]; abel
        change fZ (p (z + τ ((0 : G →+ G) g))) * fZ (p (z + τ (φ₃ g))) *
          fZ (p (z + τ ((-φ₂) g) + τ w)) = _
        rw [h0, h1, h2])
    exact hlhs_p.trans (integral_comp_measurePreserving hp_mp (hmeasZ g).aestronglyMeasurable)
  simpa only [zero_add] using (hdiff_R.add hK_lim).congr fun g ↦ sub_add_cancel _ _

end ReduceToIntegral

end Papers.arxiv_2207_04150
end
