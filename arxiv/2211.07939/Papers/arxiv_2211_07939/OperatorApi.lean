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

public import Papers.arxiv_2211_07939.Defs
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Change-of-Variables Formulas and Conditional Operator Iterates

This module builds on `Defs` to provide the deeper measure-theoretic and operator-theoretic API
needed in Section 2 of M. R. Azimi and Z. Naghdi, *Subspace-hypercyclic conditional type operators
on $L^p$-spaces* (`arXiv:2211.07939`, `main.tex:159-255`): subalgebra a.e.-surjectivity
consequences, pushforward $\sigma$-finiteness, Radon-Nikodym change-of-variables formulas in
`lintegral` form, and explicit iterate formulas for $T_u^n$ on $L^p(\mathcal{A})$ and $L^p(\Sigma)$.

All results are proved under standard Lean axioms.

## Main declarations

- `IsSubalgebraAeSurjective.aestronglyMeasurable_comp_normalInverse_iterate`,
  `IsSubalgebraAeSurjective.sigmaFinite_trim_comap_iterate`:
  Pullback measurability and $\sigma$-finiteness of $\mu|_{\varphi^{-n}(\mathcal{A})}$.
- `Papers.arxiv_2211_07939.sigmaFinite_map_iterate_of_isNormal`,
  `Papers.arxiv_2211_07939.sigmaFinite_map_normalInverse_iterate_of_isNormal`,
  `Papers.arxiv_2211_07939.sigmaFinite_trim_map_iterate_of_comap`:
  $\sigma$-finiteness of pushed-forward measures under iterates of $\varphi$ and $\varphi^{-1}$.
- `Papers.arxiv_2211_07939.setLIntegral_comp_iterate_eq_rnDerivIterSub`,
  `Papers.arxiv_2211_07939.setLIntegral_comp_iterate_eq_ofReal_rnDerivIterSub`,
  `Papers.arxiv_2211_07939.setLIntegral_comp_iterate_eq_rnDerivIter`,
  `Papers.arxiv_2211_07939.setLIntegral_comp_normalInverse_iterate_eq_rnDerivSharpIter`,
  `Papers.arxiv_2211_07939.setLIntegral_comp_normalInverse_iterate_eq_rnDerivSharpIterSub`,
  `Papers.arxiv_2211_07939.rnDerivSharpIterSub_ae_le_essSup_rnDerivSharpIter`:
  Change-of-variables formulas and Radon-Nikodym bounds.
- `Papers.arxiv_2211_07939.coeFn_condWeightedCompCLM_of_mem_lpMeas`,
  `Papers.arxiv_2211_07939.coeFn_condWeightedCompCLM_pow_of_mem_lpMeas`,
  `Papers.arxiv_2211_07939.coeFn_condWeightedCompCLM_pow_succ`:
  Explicit formulas for $T_u$ and $T_u^n$ acting on $L^p(\mathcal{A})$ and $L^p(\Sigma)$.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

section OperatorApi

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Subalgebra a.e.-Surjectivity Consequences -/

theorem IsSubalgebraAeSurjective.aestronglyMeasurable_comp_normalInverse_iterate
    {μ : @Measure X m₀} {φ : X → X} (hφ : IsNormalTransformation μ φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) {f : X → ℝ} (hf : StronglyMeasurable[m] f) (n : ℕ) :
    AEStronglyMeasurable[m] (f ∘ (normalInverse μ φ)^[n]) μ := by
  let ψ := normalInverse μ φ
  have hψn_qmp : QuasiMeasurePreserving (ψ^[n]) μ μ :=
    (normalInverse_quasiMeasurePreserving hφ).iterate n
  have h_ind : ∀ (s : Set X), MeasurableSet[m] s → ∀ c : ℝ,
      AEStronglyMeasurable[m] ((s.indicator (fun _ ↦ c)) ∘ (ψ^[n])) μ := by
    intro s hs c
    rcases hsub.iterate (isNormalTransformation_iff.mp hφ).1 n s hs with ⟨t, ht, hst⟩
    have hpre : (ψ^[n]) ⁻¹' s =ᵐ[μ] t := by
      have h1 := hψn_qmp.preimage_ae_eq hst
      have heq : (ψ^[n]) ⁻¹' ((φ^[n]) ⁻¹' t) = t := by
        ext x; change (φ^[n]) ((ψ^[n]) x) ∈ t ↔ x ∈ t
        rw [normalInverse_iterate_rightInverse hφ n x]
      rwa [heq] at h1
    refine ⟨t.indicator (fun _ ↦ c), stronglyMeasurable_const.indicator ht, ?_⟩
    filter_upwards [hpre] with x hx
    change s.indicator (fun _ ↦ c) ((ψ^[n]) x) = t.indicator (fun _ ↦ c) x
    have hiff : (ψ^[n]) x ∈ s ↔ x ∈ t := by simpa [Set.mem_preimage] using hx
    by_cases hxt : x ∈ t
    · simp [hxt, hiff.mpr hxt]
    · simp [hxt, show (ψ^[n]) x ∉ s from fun h ↦ hxt (hiff.mp h)]
  have h_sf : ∀ g : @SimpleFunc X m ℝ, AEStronglyMeasurable[m] (g ∘ (ψ^[n])) μ := by
    intro g
    have hsum : (g ∘ (ψ^[n])) = fun x ↦
        ∑ c ∈ @SimpleFunc.range X ℝ m g, ((g ⁻¹' {c}).indicator (fun _ ↦ c)) ((ψ^[n]) x) := by
      ext x
      change g ((ψ^[n]) x) = _
      rw [Finset.sum_eq_single (g ((ψ^[n]) x))]
      · simp
      · intro c _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro h; exact absurd (@SimpleFunc.mem_range_self X ℝ m g ((ψ^[n]) x)) h
    rw [hsum]
    have hterm : ∀ c ∈ @SimpleFunc.range X ℝ m g,
        AEStronglyMeasurable[m] (fun x ↦ ((g ⁻¹' {c}).indicator (fun _ ↦ c)) ((ψ^[n]) x)) μ :=
      fun c _ ↦ h_ind (g ⁻¹' {c}) (@SimpleFunc.measurableSet_preimage X ℝ m g {c}) c
    refine Finset.induction_on (@SimpleFunc.range X ℝ m g) ?_ ?_ hterm
    · intro _; simpa using (aestronglyMeasurable_const (m := m) (μ := μ) (b := (0 : ℝ)))
    · intro a s ha ih hs
      have h1 : (fun x ↦ ∑ c ∈ insert a s, ((g ⁻¹' {c}).indicator (fun _ ↦ c)) ((ψ^[n]) x)) =
          (fun x ↦ ((g ⁻¹' {a}).indicator (fun _ ↦ a)) ((ψ^[n]) x) +
            ∑ c ∈ s, ((g ⁻¹' {c}).indicator (fun _ ↦ c)) ((ψ^[n]) x)) := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun c hc ↦ hs c (Finset.mem_insert_of_mem hc))
  exact TauCeti.MeasureTheory.aestronglyMeasurable_of_tendsto_ae'
    (fun k ↦ h_sf (@StronglyMeasurable.approx X ℝ f _ m hf k))
    (Filter.Eventually.of_forall fun x ↦
      @StronglyMeasurable.tendsto_approx X ℝ f _ m hf ((ψ^[n]) x))

theorem IsSubalgebraAeSurjective.sigmaFinite_trim_comap_iterate (hm : m ≤ m₀)
    {μ : @Measure X m₀} [SigmaFinite (μ.trim hm)] {φ : X → X}
    (hφ_qmp : QuasiMeasurePreserving φ μ μ) (hφ_meas : Measurable[m, m] φ)
    (hsub : IsSubalgebraAeSurjective m μ φ) (n : ℕ) :
    SigmaFinite (μ.trim (comap_iterate_le hm hφ_meas n)) := by
  let S := @spanningSets X m (μ.trim hm) _
  have hS_meas : ∀ k, MeasurableSet[m] (S k) :=
    fun k ↦ @measurableSet_spanningSets X m (μ.trim hm) _ k
  have hS_fin : ∀ k, μ (S k) < ⊤ := fun k ↦ by
    rw [← trim_measurableSet_eq hm (hS_meas k)]
    exact @measure_spanningSets_lt_top X m (μ.trim hm) _ k
  have h_ex : ∀ k, ∃ t : Set X, MeasurableSet[m] t ∧ (S k : Set X) =ᵐ[μ] (φ^[n]) ⁻¹' t :=
    fun k ↦ hsub.iterate hφ_qmp n (S k) (hS_meas k)
  choose T hT_meas hST using h_ex
  let U : ℕ → Set X := fun k ↦ (φ^[n]) ⁻¹' (T k)
  have hU_meas : ∀ k, MeasurableSet[m.comap (φ^[n])] (U k) := fun k ↦ ⟨T k, hT_meas k, rfl⟩
  let N : Set X := (⋃ k, U k)ᶜ
  have hN_meas : MeasurableSet[m.comap (φ^[n])] N := (MeasurableSet.iUnion hU_meas).compl
  have hN_zero : μ N = 0 := by
    have hsub_union : N ⊆ ⋃ k, S k \ U k := by
      intro x hx
      have hxS : x ∈ ⋃ k, S k := by rw [@iUnion_spanningSets X m (μ.trim hm) _]; trivial
      rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
      exact Set.mem_iUnion.mpr ⟨k, hxk, fun hxu ↦ hx (Set.mem_iUnion.mpr ⟨k, hxu⟩)⟩
    refine measure_mono_null hsub_union (measure_iUnion_null fun k ↦ ?_)
    exact ae_subset.mp (hST k).subset
  let W : ℕ → Set X := fun k ↦ U k ∪ N
  refine ⟨⟨{
    set := W
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      rw [trim_measurableSet_eq (comap_iterate_le hm hφ_meas n) ((hU_meas k).union hN_meas)]
      have hUk : μ (U k) = μ (S k) := (measure_congr (hST k)).symm
      calc μ (U k ∪ N) ≤ μ (U k) + μ N := measure_union_le _ _
        _ = μ (S k) := by rw [hUk, hN_zero, add_zero]
        _ < ⊤ := hS_fin k
    spanning := by
      ext x; simp only [mem_iUnion, mem_union, mem_univ, iff_true, W, N]
      by_cases hx : ∃ k, x ∈ U k
      · rcases hx with ⟨k, hk⟩; exact ⟨k, Or.inl hk⟩
      · exact ⟨0, Or.inr fun h ↦ hx (Set.mem_iUnion.mp h)⟩ }⟩⟩

/-! ## Pushforward $\sigma$-Finiteness and Change of Variables (`main.tex:162-212`) -/

theorem sigmaFinite_map_iterate_of_isNormal {μ : @Measure X m₀} [SigmaFinite μ] {φ : X → X}
    (hφ : IsNormalTransformation μ φ) (n : ℕ) : SigmaFinite (Measure.map (φ^[n]) μ) := by
  let ψn := (normalInverse μ φ)^[n]
  have hψn_meas : Measurable[m₀, m₀] ψn := (normalInverse_measurable hφ).iterate n
  have hφn_ae : AEMeasurable (φ^[n]) μ :=
    ((isNormalTransformation_iff.mp hφ).1.iterate n).aemeasurable
  refine ⟨⟨{
    set := fun k ↦ ψn ⁻¹' (spanningSets μ k)
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      rw [Measure.map_apply_of_aemeasurable hφn_ae (hψn_meas (measurableSet_spanningSets μ k))]
      have heq : (φ^[n]) ⁻¹' (ψn ⁻¹' (spanningSets μ k)) = spanningSets μ k := by
        ext x; simp [ψn, normalInverse_iterate_leftInverse hφ n x]
      rw [heq]
      exact measure_spanningSets_lt_top μ k
    spanning := by
      rw [← Set.preimage_iUnion, iUnion_spanningSets μ, Set.preimage_univ] }⟩⟩

theorem sigmaFinite_map_normalInverse_iterate_of_isNormal {μ : @Measure X m₀} [SigmaFinite μ]
    {φ : X → X} (hφ : IsNormalTransformation μ φ) (n : ℕ) :
    SigmaFinite (Measure.map ((normalInverse μ φ)^[n]) μ) := by
  let ψn := (normalInverse μ φ)^[n]
  have hφn_ae : AEMeasurable (φ^[n]) μ :=
    ((isNormalTransformation_iff.mp hφ).1.iterate n).aemeasurable
  have hψn_meas : Measurable[m₀, m₀] ψn := (normalInverse_measurable hφ).iterate n
  have hψn_qmp : QuasiMeasurePreserving ψn μ μ :=
    (normalInverse_quasiMeasurePreserving hφ).iterate n
  refine ⟨⟨{
    set := fun k ↦ (φ^[n]) ⁻¹' (spanningSets μ k)
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      have hnull : NullMeasurableSet ((φ^[n]) ⁻¹' (spanningSets μ k)) (Measure.map ψn μ) :=
        (hφn_ae.nullMeasurableSet_preimage (measurableSet_spanningSets μ k)).mono_ac
          hψn_qmp.absolutelyContinuous
      rw [Measure.map_apply₀ hψn_meas.aemeasurable hnull]
      have heq : ψn ⁻¹' ((φ^[n]) ⁻¹' (spanningSets μ k)) = spanningSets μ k := by
        ext x; simp [ψn, normalInverse_iterate_rightInverse hφ n x]
      rw [heq]
      exact measure_spanningSets_lt_top μ k
    spanning := by
      rw [← Set.preimage_iUnion, iUnion_spanningSets μ, Set.preimage_univ] }⟩⟩

theorem sigmaFinite_trim_map_iterate_of_comap (hm : m ≤ m₀) {μ : @Measure X m₀} {φ : X → X}
    (hφ : Measurable[m, m] φ) (n : ℕ)
    (hcomap : SigmaFinite (μ.trim (comap_iterate_le hm hφ n))) :
    SigmaFinite ((Measure.map (φ^[n]) μ).trim hm) := by
  by_cases h_ae : AEMeasurable (φ^[n]) μ
  · let S := @spanningSets X (m.comap (φ^[n])) (μ.trim (comap_iterate_le hm hφ n)) hcomap
    have hS_meas : ∀ k, MeasurableSet[m.comap (φ^[n])] (S k) :=
      fun k ↦ @measurableSet_spanningSets X (m.comap (φ^[n])) _ hcomap k
    have h_ex : ∀ k, ∃ t : Set X, MeasurableSet[m] t ∧ (φ^[n]) ⁻¹' t = S k := fun k ↦ hS_meas k
    choose T hT_meas hTS using h_ex
    let N : Set X := (⋃ k, T k)ᶜ
    have hN_meas : MeasurableSet[m] N := (MeasurableSet.iUnion hT_meas).compl
    have hN_zero : (Measure.map (φ^[n]) μ) N = 0 := by
      rw [Measure.map_apply_of_aemeasurable h_ae (hm _ hN_meas)]
      have hemp : (φ^[n]) ⁻¹' N = ∅ := by
        ext x; simp only [N, mem_preimage, mem_compl_iff, mem_iUnion, mem_empty_iff_false,
          iff_false, not_not]
        have hx : x ∈ ⋃ k, S k := by
          rw [@iUnion_spanningSets X (m.comap (φ^[n])) _ hcomap]; trivial
        rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
        exact ⟨k, by rwa [← hTS k] at hxk⟩
      rw [hemp, measure_empty]
    refine ⟨⟨{
      set := fun k ↦ T k ∪ N
      set_mem := fun _ ↦ trivial
      finite := fun k ↦ by
        rw [trim_measurableSet_eq hm ((hT_meas k).union hN_meas)]
        calc Measure.map (φ^[n]) μ (T k ∪ N)
            ≤ Measure.map (φ^[n]) μ (T k) + Measure.map (φ^[n]) μ N := measure_union_le _ _
          _ = μ ((φ^[n]) ⁻¹' (T k)) := by
              rw [hN_zero, add_zero, Measure.map_apply_of_aemeasurable h_ae (hm _ (hT_meas k))]
          _ = (μ.trim (comap_iterate_le hm hφ n)) (S k) := by
              rw [hTS k, trim_measurableSet_eq (comap_iterate_le hm hφ n) (hS_meas k)]
          _ < ⊤ := @measure_spanningSets_lt_top X (m.comap (φ^[n])) _ hcomap k
      spanning := by
        ext x; simp only [mem_iUnion, mem_union, mem_univ, iff_true, N]
        by_cases hx : ∃ k, x ∈ T k
        · rcases hx with ⟨k, hk⟩; exact ⟨k, Or.inl hk⟩
        · exact ⟨0, Or.inr fun h ↦ hx (Set.mem_iUnion.mp h)⟩ }⟩⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · have : @IsFiniteMeasure X m ((Measure.map (φ^[n]) μ).trim hm) :=
        ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, Set.univ_eq_empty_iff.mpr hX]; simp⟩
      infer_instance
    · by_cases hμ : μ = 0
      · have h0 : (Measure.map (φ^[n]) μ).trim hm = 0 :=
          @Measure.ext X m _ _ fun s hs ↦ by
            rw [hμ, Measure.map_zero, trim_measurableSet_eq hm hs]; simp
        rw [h0]; infer_instance
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero h_ae hμ]
        have : @IsFiniteMeasure X m ((Measure.dirac Classical.ofNonempty).trim hm) :=
          ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ]; simp⟩
        infer_instance

private lemma setLIntegral_comp_eq_rnDeriv_trim (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {g : X → X} (hg : QuasiMeasurePreserving g μ μ)
    [SigmaFinite ((Measure.map g μ).trim hm)] {f : X → ℝ≥0∞} (hf : Measurable[m] f)
    {s : Set X} (hs : MeasurableSet[m] s) :
    ∫⁻ x in g ⁻¹' s, f (g x) ∂μ =
      ∫⁻ x in s, f x * (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm)) x ∂μ := by
  have h_ac : @Measure.AbsolutelyContinuous X m ((Measure.map g μ).trim hm) (μ.trim hm) := by
    refine @Measure.AbsolutelyContinuous.mk X m _ _ fun t ht hμt ↦ ?_
    rw [trim_measurableSet_eq hm ht] at hμt ⊢
    exact hg.absolutelyContinuous hμt
  have h_wd : (μ.trim hm).withDensity
      (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm)) = (Measure.map g μ).trim hm :=
    @Measure.withDensity_rnDeriv_eq X m ((Measure.map g μ).trim hm) (μ.trim hm) _ h_ac
  have h_ind_meas : Measurable[m] (s.indicator f) := hf.indicator hs
  have h_lhs : ∫⁻ x in g ⁻¹' s, f (g x) ∂μ = ∫⁻ x, s.indicator f x ∂(Measure.map g μ) := by
    rw [← lintegral_indicator₀ (hg.aemeasurable.nullMeasurableSet_preimage (hm s hs)),
      lintegral_map' (h_ind_meas.mono hm le_rfl).aemeasurable hg.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : g x ∈ s <;> simp [hx]
  have h_rn_meas : Measurable[m]
      (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm)) :=
    @Measure.measurable_rnDeriv X m _ _
  calc ∫⁻ x in g ⁻¹' s, f (g x) ∂μ
      = ∫⁻ x, s.indicator f x ∂(Measure.map g μ) := h_lhs
    _ = ∫⁻ x, s.indicator f x ∂((Measure.map g μ).trim hm) := (lintegral_trim hm h_ind_meas).symm
    _ = ∫⁻ x, s.indicator f x ∂((μ.trim hm).withDensity
          (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm))) := by rw [h_wd]
    _ = ∫⁻ x, (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm) x) *
          s.indicator f x ∂(μ.trim hm) :=
        @lintegral_withDensity_eq_lintegral_mul X m (μ.trim hm) _ h_rn_meas _ h_ind_meas
    _ = ∫⁻ x, s.indicator (fun y ↦ f y *
          (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm) y)) x ∂(μ.trim hm) := by
        congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx, mul_comm]
    _ = ∫⁻ x, s.indicator (fun y ↦ f y *
          (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm) y)) x ∂μ :=
        lintegral_trim hm ((hf.mul h_rn_meas).indicator hs)
    _ = ∫⁻ x in s, f x *
          (@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm) x) ∂μ :=
        lintegral_indicator (hm s hs) _

private lemma setLIntegral_comp_eq_ofReal_rnDeriv_trim (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {g : X → X} (hg : QuasiMeasurePreserving g μ μ)
    [SigmaFinite ((Measure.map g μ).trim hm)] {f : X → ℝ≥0∞} (hf : Measurable[m] f)
    {s : Set X} (hs : MeasurableSet[m] s) :
    ∫⁻ x in g ⁻¹' s, f (g x) ∂μ =
      ∫⁻ x in s, f x * ENNReal.ofReal
        ((@Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm) x).toReal) ∂μ := by
  rw [setLIntegral_comp_eq_rnDeriv_trim hm hg hf hs]
  have hlt : ∀ᵐ x ∂μ,
      @Measure.rnDeriv X m ((Measure.map g μ).trim hm) (μ.trim hm) x < ⊤ :=
    ae_of_ae_trim hm (@Measure.rnDeriv_lt_top X m ((Measure.map g μ).trim hm) (μ.trim hm) _)
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hlt] with x hx
  rw [ENNReal.ofReal_toReal hx.ne]

private lemma setLIntegral_comp_eq_ofReal_rnDeriv {μ : @Measure X m₀} [SigmaFinite μ]
    {g : X → X} (hg : QuasiMeasurePreserving g μ μ) [SigmaFinite (Measure.map g μ)]
    {f : X → ℝ≥0∞} (hf : Measurable[m₀] f) {s : Set X} (hs : MeasurableSet[m₀] s) :
    ∫⁻ x in g ⁻¹' s, f (g x) ∂μ =
      ∫⁻ x in s, f x * ENNReal.ofReal (((Measure.map g μ).rnDeriv μ x).toReal) ∂μ := by
  have : SigmaFinite (μ.trim (le_refl m₀)) := by rwa [trim_eq_self]
  have : SigmaFinite ((Measure.map g μ).trim (le_refl m₀)) := by rwa [trim_eq_self]
  have h1 := setLIntegral_comp_eq_ofReal_rnDeriv_trim (le_refl m₀) hg hf hs
  simpa only [trim_eq_self] using h1

theorem setLIntegral_comp_iterate_eq_rnDerivIterSub (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {φ : X → X} (hφ : QuasiMeasurePreserving φ μ μ) (n : ℕ)
    [SigmaFinite ((Measure.map (φ^[n]) μ).trim hm)] {f : X → ℝ≥0∞} (hf : Measurable[m] f)
    {s : Set X} (hs : MeasurableSet[m] s) :
    ∫⁻ x in (φ^[n]) ⁻¹' s, f ((φ^[n]) x) ∂μ =
      ∫⁻ x in s, f x * (@Measure.rnDeriv X m ((Measure.map (φ^[n]) μ).trim hm) (μ.trim hm)) x ∂μ :=
  setLIntegral_comp_eq_rnDeriv_trim hm (hφ.iterate n) hf hs

theorem setLIntegral_comp_iterate_eq_ofReal_rnDerivIterSub (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {φ : X → X} (hφ : QuasiMeasurePreserving φ μ μ) (n : ℕ)
    [SigmaFinite ((Measure.map (φ^[n]) μ).trim hm)] {f : X → ℝ≥0∞} (hf : Measurable[m] f)
    {s : Set X} (hs : MeasurableSet[m] s) :
    ∫⁻ x in (φ^[n]) ⁻¹' s, f ((φ^[n]) x) ∂μ =
      ∫⁻ x in s, f x * ENNReal.ofReal (rnDerivIterSub hm μ φ n x) ∂μ := by
  simpa only [rnDerivIterSub_def] using
    setLIntegral_comp_eq_ofReal_rnDeriv_trim hm (hφ.iterate n) hf hs

theorem setLIntegral_comp_iterate_eq_rnDerivIter {μ : @Measure X m₀} [SigmaFinite μ]
    {φ : X → X} (hφ : QuasiMeasurePreserving φ μ μ) (n : ℕ)
    [SigmaFinite (Measure.map (φ^[n]) μ)] {f : X → ℝ≥0∞} (hf : Measurable[m₀] f)
    {s : Set X} (hs : MeasurableSet[m₀] s) :
    ∫⁻ x in (φ^[n]) ⁻¹' s, f ((φ^[n]) x) ∂μ =
      ∫⁻ x in s, f x * ENNReal.ofReal (rnDerivIter μ φ n x) ∂μ := by
  simpa only [rnDerivIter_def] using setLIntegral_comp_eq_ofReal_rnDeriv (hφ.iterate n) hf hs

theorem setLIntegral_comp_normalInverse_iterate_eq_rnDerivSharpIter {μ : @Measure X m₀}
    [SigmaFinite μ] {φ : X → X} (hφ : IsNormalTransformation μ φ) (n : ℕ)
    {f : X → ℝ≥0∞} (hf : Measurable[m₀] f) {s : Set X} (hs : MeasurableSet[m₀] s) :
    ∫⁻ x in (normalInverse μ φ)^[n] ⁻¹' s, f (((normalInverse μ φ)^[n]) x) ∂μ =
      ∫⁻ x in s, f x * ENNReal.ofReal (rnDerivSharpIter μ φ n x) ∂μ := by
  have : SigmaFinite (Measure.map ((normalInverse μ φ)^[n]) μ) :=
    sigmaFinite_map_normalInverse_iterate_of_isNormal hφ n
  simpa only [rnDerivSharpIter_def] using
    setLIntegral_comp_eq_ofReal_rnDeriv
      ((normalInverse_quasiMeasurePreserving hφ).iterate n) hf hs

theorem setLIntegral_comp_normalInverse_iterate_eq_rnDerivSharpIterSub (hm : m ≤ m₀)
    {μ : @Measure X m₀} [SigmaFinite (μ.trim hm)] {φ : X → X} (hφ : IsNormalTransformation μ φ)
    (n : ℕ) [SigmaFinite ((Measure.map ((normalInverse μ φ)^[n]) μ).trim hm)]
    {f : X → ℝ≥0∞} (hf : Measurable[m] f) {s : Set X} (hs : MeasurableSet[m] s) :
    ∫⁻ x in (normalInverse μ φ)^[n] ⁻¹' s, f (((normalInverse μ φ)^[n]) x) ∂μ =
      ∫⁻ x in s, f x * ENNReal.ofReal (rnDerivSharpIterSub hm μ φ n x) ∂μ := by
  simpa only [rnDerivSharpIterSub_def] using
    setLIntegral_comp_eq_ofReal_rnDeriv_trim hm
      ((normalInverse_quasiMeasurePreserving hφ).iterate n) hf hs

theorem rnDerivSharpIterSub_ae_le_essSup_rnDerivSharpIter (hm : m ≤ m₀) {μ : @Measure X m₀}
    [SigmaFinite μ] [SigmaFinite (μ.trim hm)] {φ : X → X} (hφ : IsNormalTransformation μ φ)
    (n : ℕ) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (rnDerivSharpIterSub hm μ φ n x) ≤
      essSup (fun y ↦ ENNReal.ofReal (rnDerivSharpIter μ φ n y)) μ := by
  let C : ℝ≥0∞ := essSup (fun y ↦ ENNReal.ofReal (rnDerivSharpIter μ φ n y)) μ
  let ν := Measure.map ((normalInverse μ φ)^[n]) μ
  have hbound : ν.trim hm ≤ C • (μ.trim hm) := by
    refine @Measure.le_iff X m (ν.trim hm) (C • μ.trim hm) |>.mpr fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      Measure.map_apply ((normalInverse_measurable hφ).iterate n) (hm s hs)]
    have h1 := setLIntegral_comp_normalInverse_iterate_eq_rnDerivSharpIter hφ n
      (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const (hm s hs)
    simp only [setLIntegral_const, one_mul] at h1
    rw [h1]
    have hle := ENNReal.ae_le_essSup
      (f := fun y ↦ ENNReal.ofReal (rnDerivSharpIter μ φ n y)) (μ := μ)
    calc ∫⁻ x in s, ENNReal.ofReal (rnDerivSharpIter μ φ n x) ∂μ
        ≤ ∫⁻ _ in s, C ∂μ := lintegral_mono_ae (ae_restrict_of_ae hle)
      _ = C * μ s := setLIntegral_const s C
  have h_ae_trim : ∀ᵐ x ∂(μ.trim hm), @Measure.rnDeriv X m (ν.trim hm) (μ.trim hm) x ≤ C := by
    refine @ae_le_of_forall_setLIntegral_le_of_sigmaFinite X m (μ.trim hm) _ _ _
      (@Measure.measurable_rnDeriv X m (ν.trim hm) (μ.trim hm)) fun t _ _ ↦ ?_
    calc
      ∫⁻ x in t, @Measure.rnDeriv X m (ν.trim hm) (μ.trim hm) x ∂(μ.trim hm)
          ≤ (ν.trim hm) t := @Measure.setLIntegral_rnDeriv_le X m (ν.trim hm) (μ.trim hm) t
      _ ≤ (C • (μ.trim hm)) t := hbound t
      _ = ∫⁻ _ in t, C ∂(μ.trim hm) := by
          rw [@setLIntegral_const X m (μ.trim hm) t C, smul_apply, smul_eq_mul]
  filter_upwards [ae_of_ae_trim hm h_ae_trim] with x hx
  rw [rnDerivSharpIterSub_def]
  exact ENNReal.ofReal_toReal_le.trans hx

/-! ## Conditional Weighted Composition Operator Iterates (`main.tex:243-255`) -/

theorem coeFn_condWeightedCompCLM_of_mem_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] {φ : X → X} (hφ : Measurable[m, m] φ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u) {f : Lp ℝ p μ}
    (hf : f ∈ lpMeas ℝ ℝ m p μ) :
    condWeightedCompCLM hm μ p φ u hu f =ᵐ[μ] fun x ↦ sigmaCondExp hm μ u x * f (φ x) := by
  have hu' := isBoundedWeightedComp_iff.mp hu
  have hf_meas : AEStronglyMeasurable[m] (f : X → ℝ) μ :=
    (mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)).mp hf
  have hfφ_meas : AEStronglyMeasurable[m] (fun x ↦ f (φ x)) μ :=
    ⟨hf_meas.mk (f : X → ℝ) ∘ φ, hf_meas.stronglyMeasurable_mk.comp_measurable hφ,
      hu'.1.ae_eq_comp hf_meas.ae_eq_mk⟩
  have hug_loc : IsLocallyIntegrableOnSubalgebra hm μ (fun x ↦ u x * f (φ x)) :=
    .of_memLp Fact.out (hu'.2.2.choose_spec f (Lp.memLp f)).1
  exact (coeFn_condWeightedCompCLM hm μ p φ u hu f).trans
    (sigmaCondExp_mul_of_aestronglyMeasurable_right hfφ_meas hu_loc hug_loc)

theorem coeFn_condWeightedCompCLM_pow_of_mem_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] {φ : X → X} (hφ : Measurable[m, m] φ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u) {f : Lp ℝ p μ}
    (hf : f ∈ lpMeas ℝ ℝ m p μ) (n : ℕ) :
    ((condWeightedCompCLM hm μ p φ u hu) ^ n) f =ᵐ[μ]
      fun x ↦ iterCondWeight hm μ φ u n x * f ((φ^[n]) x) := by
  have hφ_qmp : QuasiMeasurePreserving φ μ μ := (isBoundedWeightedComp_iff.mp hu).1
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun x ↦ by simp
  | succ k ih =>
    have hpow_mem : ((condWeightedCompCLM hm μ p φ u hu) ^ k) f ∈ lpMeas ℝ ℝ m p μ := by
      cases k with
      | zero => simpa using hf
      | succ j =>
        rw [pow_succ']
        exact condWeightedCompCLM_mem_lpMeas hm μ p φ u hu _
    have h1 : ((condWeightedCompCLM hm μ p φ u hu) ^ (k + 1)) f =
        condWeightedCompCLM hm μ p φ u hu (((condWeightedCompCLM hm μ p φ u hu) ^ k) f) := by
      rw [pow_succ']; rfl
    rw [h1]
    refine (coeFn_condWeightedCompCLM_of_mem_lpMeas hm μ p hφ hu hu_loc hpow_mem).trans ?_
    filter_upwards [hφ_qmp.ae_eq_comp ih] with x hx
    dsimp only [Function.comp_apply] at hx
    rw [hx, ← mul_assoc, ← iterCondWeight_succ', ← Function.iterate_succ_apply]

theorem coeFn_condWeightedCompCLM_pow_succ (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] {φ : X → X} (hφ : Measurable[m, m] φ)
    {u : X → ℝ} (hu : IsBoundedWeightedComp μ p φ u)
    (hu_loc : IsLocallyIntegrableOnSubalgebra hm μ u) (f : Lp ℝ p μ) (n : ℕ) :
    ((condWeightedCompCLM hm μ p φ u hu) ^ (n + 1)) f =ᵐ[μ]
      fun x ↦ iterCondWeight hm μ φ u n x *
        (condWeightedCompCLM hm μ p φ u hu f) ((φ^[n]) x) := by
  have h1 : ((condWeightedCompCLM hm μ p φ u hu) ^ (n + 1)) f =
      ((condWeightedCompCLM hm μ p φ u hu) ^ n) (condWeightedCompCLM hm μ p φ u hu f) := by
    rw [pow_succ]; rfl
  rw [h1]
  exact coeFn_condWeightedCompCLM_pow_of_mem_lpMeas hm μ p hφ hu hu_loc
    (condWeightedCompCLM_mem_lpMeas hm μ p φ u hu f) n

end OperatorApi

end Papers.arxiv_2211_07939
