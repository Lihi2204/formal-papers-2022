module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Ziegel, David Ginsbourger, Lutz
   Dümbgen, "Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures",
   arXiv:2206.07588 (v1), https://arxiv.org/abs/2206.07588. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07588.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Basic
import Papers.arxiv_2206_07588.RadonFubini
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Characteristic Kernels on Banach Spaces

This module formalizes the first half of Section 4.1 (Theorem 4.1) of
Ziegel, Ginsbourger, and Dümbgen (arXiv:2206.07588v1):

- **Radon measure determinacy via dual characteristic functions** (Bogachev Proposition A.3.18):
  `ext_of_charFunDual_of_innerRegular`, showing that two finite inner-regular Borel measures on any
  Banach space with identical `charFunDual` coincide.
- **Full support of non-degenerate centered Radon Gaussian measures**:
  `IsNondegCenteredRadonGaussian` and `IsNondegCenteredRadonGaussian.fullSupport`.
- **Gaussian-type covariance kernels on Banach spaces**:
  `banachCovarianceKernel_isIntegrallyStrictlyPosDef`, proving that
  $k(x, y) = \varphi(\langle A(x - y), x - y \rangle)$ is integrally strictly positive definite with
  respect to $\mathcal{M}^*(B)$ whenever $A \in L(B'', B')$ induces a non-degenerate centered
  Radon Gaussian measure on $B'$ and $\varphi \in \Phi_\infty^+$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2206_07588

/-! ### Radon measure determinacy and full support of Radon Gaussian measures -/

section RadonCharFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_pi_eq_of_charFunDual_eq {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : charFunDual μ = charFunDual ν) {n : ℕ} (L : Fin n → StrongDual ℝ E) :
    μ.map (ContinuousLinearMap.pi L) = ν.map (ContinuousLinearMap.pi L) := by
  let π : E →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi L
  refine Measure.ext_of_charFunDual ?_
  ext ξ
  rw [charFunDual_map π ξ, charFunDual_map π ξ, h]

private lemma measure_compact_le_open_of_charFunDual_eq {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : ν.InnerRegular)
    (h : charFunDual μ = charFunDual ν)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    μ K ≤ ν U := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_thickening_subset_open hU hKU
  have : ν.InnerRegular := hν
  obtain ⟨K₂, _, hK₂, hK₂_diff⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top ν _)
      (ENNReal.coe_ne_zero.mpr hε.ne')
  have hK₂_compl : ν K₂ᶜ < (ε : ℝ≥0∞) := by simpa [Set.compl_eq_univ_sdiff] using hK₂_diff
  let M : Set E := K ∪ K₂
  have hM : IsCompact M := hK.union hK₂
  let C : Set E := (fun p : E × E ↦ p.1 - p.2) '' (M ×ˢ M)
  have hC : IsCompact C := (hM.prod hM).image (continuous_fst.sub continuous_snd)
  have hex_dual : ∀ z ∈ C, ∃ Lz : StrongDual ℝ E, ‖Lz‖ ≤ 1 ∧ Lz z = ‖z‖ := by
    intro z _
    by_cases hz : z = 0
    · refine ⟨0, by simp, by simp [hz]⟩
    · obtain ⟨Lz, hLz_norm, hLz_z⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hz)
      exact ⟨Lz, hLz_norm.le, hLz_z⟩
  choose Lz hLz_norm hLz_val using hex_dual
  let V : C → Set E := fun z ↦ {w : E | ‖w‖ - |Lz z.1 z.2 w| < r / 2}
  have hV_open : ∀ z : C, IsOpen (V z) := fun z ↦
    isOpen_lt (continuous_norm.sub (Lz z.1 z.2).continuous.norm) continuous_const
  have hC_cov : C ⊆ ⋃ z : C, V z := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    simp only [V, Set.mem_ofPred_eq, hLz_val z hz, abs_norm, sub_self]
    linarith
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover V hV_open hC_cov
  let n : ℕ := s.card
  let e : Fin n ≃ s := s.equivFin.symm
  let L : Fin n → StrongDual ℝ E := fun i ↦ Lz (e i).1.1 (e i).1.2
  let π : E →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi L
  have h_approx : ∀ x ∈ M, ∀ y ∈ M, ‖x - y‖ < ‖π x - π y‖ + r / 2 := by
    intro x hx y hy
    have hxy : x - y ∈ C := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    obtain ⟨z, hz_mem, hzV⟩ := Set.mem_iUnion₂.mp (hs hxy)
    simp only [V, Set.mem_ofPred_eq] at hzV
    let i : Fin n := e.symm ⟨z, hz_mem⟩
    have hLi : L i = Lz z.1 z.2 := by simp [L, i]
    have hcoord : |L i (x - y)| ≤ ‖π x - π y‖ := by
      have hsub : (π x - π y) i = L i (x - y) := by simp [π, map_sub]
      rw [← hsub, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (π x - π y) i
    linarith [hLi ▸ hcoord]
  let W : Set (Fin n → ℝ) := Metric.thickening (r / 2) (π '' K)
  have hW_open : IsOpen W := Metric.isOpen_thickening
  have hK_pre : K ⊆ π ⁻¹' W := fun x hx ↦
    Metric.self_subset_thickening (half_pos hr_pos) (π '' K) (Set.mem_image_of_mem π hx)
  have hpre_inter_U : π ⁻¹' W ∩ K₂ ⊆ U := by
    intro x ⟨hxW, hxK₂⟩
    rw [Set.mem_preimage, Metric.mem_thickening_iff] at hxW
    obtain ⟨_, ⟨y, hyK, rfl⟩, hdist⟩ := hxW
    rw [dist_eq_norm] at hdist
    have hlt : ‖x - y‖ < r := by
      linarith [h_approx x (Set.mem_union_right K hxK₂) y (Set.mem_union_left K₂ hyK)]
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨y, hyK, by rwa [dist_eq_norm]⟩)
  have hν_split : ν (π ⁻¹' W) ≤ ν U + (ε : ℝ≥0∞) := by
    calc ν (π ⁻¹' W)
      _ = ν (π ⁻¹' W ∩ K₂) + ν (π ⁻¹' W \ K₂) :=
        (measure_inter_add_sdiff (π ⁻¹' W) hK₂.measurableSet).symm
      _ ≤ ν U + ν K₂ᶜ :=
        add_le_add (measure_mono hpre_inter_U) (measure_mono (Set.sdiff_subset_compl _ _))
      _ ≤ ν U + (ε : ℝ≥0∞) := add_le_add_right hK₂_compl.le _
  calc μ K
    _ ≤ μ (π ⁻¹' W) := measure_mono hK_pre
    _ = (μ.map π) W := (Measure.map_apply π.measurable hW_open.measurableSet).symm
    _ = (ν.map π) W := by rw [map_pi_eq_of_charFunDual_eq h L]
    _ = ν (π ⁻¹' W) := Measure.map_apply π.measurable hW_open.measurableSet
    _ ≤ ν U + (ε : ℝ≥0∞) := hν_split

/-- **Radon measure determinacy via dual characteristic functions** (Bogachev Proposition A.3.18):
two finite inner-regular Borel measures on any Banach space with identical `charFunDual` are
equal. -/
theorem ext_of_charFunDual_of_innerRegular {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ.InnerRegular) (hν : ν.InnerRegular)
    (h : charFunDual μ = charFunDual ν) :
    μ = ν := by
  have hle (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
      (h₁ : μ₁.InnerRegular) (h₂ : μ₂.InnerRegular)
      (heq : charFunDual μ₁ = charFunDual μ₂)
      (U : Set E) (hU : IsOpen U) : μ₁ U ≤ μ₂ U := by
    have : μ₁.InnerRegular := h₁
    rw [hU.measurableSet.measure_eq_iSup_isCompact μ₁]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    exact measure_compact_le_open_of_charFunDual_eq h₂ heq hK hU hKU
  have huniv : μ Set.univ = ν Set.univ := by
    have h0 := congrArg (fun f ↦ f 0) h
    rw [charFunDual_apply, charFunDual_apply] at h0
    simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top μ Set.univ) (measure_ne_top ν Set.univ)] using h0
  refine MeasureTheory.ext_of_generate_finite {U : Set E | IsOpen U}
    BorelSpace.measurable_eq isPiSystem_isOpen (fun U hU ↦ ?_) huniv
  exact le_antisymm (hle μ ν hμ hν h U hU) (hle ν μ hν hμ h.symm U hU)

end RadonCharFun

/-! ### Non-degenerate centered Radon Gaussian measures and Theorem 4.1 -/

section BanachGaussian

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MeasurableSpace B] [BorelSpace B]

/-- A probability measure $\mathcal{W}$ on $B'$ is a non-degenerate centered Radon Gaussian
measure with covariance operator $A \in L(B'', B')$ if $\mathcal{W}$ is
inner regular, $\int_{B'} \exp(i \langle x'', x' \rangle)\,d\mathcal{W}(x') =
\exp(-\langle A x'', x'' \rangle / 2)$ for all $x'' \in B''$, and $\langle A x'', x'' \rangle > 0$
for all $x'' \in B'' \setminus \{0\}$. -/
structure IsNondegCenteredRadonGaussian
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    (A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B)
    (𝒲 : Measure (StrongDual ℝ B)) : Prop where
  isProbability : IsProbabilityMeasure 𝒲
  innerRegular : 𝒲.InnerRegular
  charFunDual_eq : ∀ x'' : StrongDual ℝ (StrongDual ℝ B),
    charFunDual 𝒲 x'' = Complex.exp (-((x'' (A x'') : ℝ) : ℂ) / 2)
  nondeg : ∀ x'' : StrongDual ℝ (StrongDual ℝ B), x'' ≠ 0 → 0 < x'' (A x'')

private lemma lowerSemicontinuous_measure_open_preimage {α β : Type*}
    [TopologicalSpace α] [FirstCountableTopology α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ : Measure β) {f : α → β → β} (hf : Continuous (Function.uncurry f))
    {U : Set β} (hU : IsOpen U) :
    LowerSemicontinuous (fun a : α ↦ μ ((f a) ⁻¹' U)) := by
  intro a y hy
  have hev_seq : ∀ u : ℕ → α, Tendsto u atTop (𝓝 a) →
      ∀ᶠ n in atTop, y < μ ((f (u n)) ⁻¹' U) := by
    intro u hu
    by_contra! hle
    have hliminf : liminf (fun n ↦ μ ((f (u n)) ⁻¹' U)) atTop ≤ y :=
      liminf_le_of_frequently_le' hle
    have hpt : ∀ b : β, U.indicator (1 : β → ℝ≥0∞) (f a b) ≤
        liminf (fun n ↦ U.indicator (1 : β → ℝ≥0∞) (f (u n) b)) atTop := by
      intro b
      by_cases hb : f a b ∈ U
      · simp only [Set.indicator_of_mem hb, Pi.one_apply]
        have hconv : Tendsto (fun n ↦ f (u n) b) atTop (𝓝 (f a b)) :=
          (hf.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu
        have hev : ∀ᶠ n in atTop, f (u n) b ∈ U :=
          Tendsto.eventually_mem hconv (IsOpen.mem_nhds hU hb)
        have hev_eq : ∀ᶠ n in atTop, U.indicator (1 : β → ℝ≥0∞) (f (u n) b) = 1 :=
          hev.mono fun n hn ↦ by simp [Set.indicator_of_mem hn]
        rw [liminf_congr hev_eq, liminf_const]
      · simp [Set.indicator_of_notMem hb]
    have hfatou : μ ((f a) ⁻¹' U) ≤ liminf (fun n ↦ μ ((f (u n)) ⁻¹' U)) atTop := by
      have h1 (x : α) : μ ((f x) ⁻¹' U) = ∫⁻ b : β, U.indicator (1 : β → ℝ≥0∞) (f x b) ∂μ := by
        have hmeas : MeasurableSet ((f x) ⁻¹' U) :=
          (hf.comp (continuous_const.prodMk continuous_id)).isOpen_preimage U hU |>.measurableSet
        rw [← lintegral_indicator_one hmeas]
        refine lintegral_congr fun b ↦ ?_
        by_cases hb : f x b ∈ U <;> simp [Set.mem_preimage, hb]
      simp_rw [h1]
      exact (lintegral_mono hpt).trans
        (lintegral_liminf_le fun n ↦ Measurable.indicator measurable_const
          ((hf.comp (continuous_const.prodMk continuous_id)).isOpen_preimage U hU).measurableSet)
    exact not_lt_of_ge (hfatou.trans hliminf) hy
  have ht : Tendsto (id : α → α) (𝓝 a) (𝓟 {x : α | y < μ ((f x) ⁻¹' U)}) :=
    tendsto_iff_seq_tendsto.mpr fun u hu ↦ tendsto_principal.mpr (hev_seq u hu)
  exact tendsto_principal.mp ht

omit [MeasurableSpace B] [BorelSpace B] in
/-- Every non-degenerate centered Radon Gaussian measure $\mathcal{W}$ on $B'$ has full support:
$\mathcal{W}(U) > 0$ for every nonempty open set $U \subseteq B'$. -/
theorem IsNondegCenteredRadonGaussian.fullSupport
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲)
    {U : Set (StrongDual ℝ B)} (hU : IsOpen U) (hUne : U.Nonempty) :
    0 < 𝒲 U := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  have : 𝒲.InnerRegular := h𝒲.innerRegular
  let S : Set (StrongDual ℝ B) := {x' | ∀ r > 0, 0 < 𝒲 (Metric.ball x' r)}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x' hx'
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt,
      nonpos_iff_eq_zero] at hx'
    obtain ⟨r, hr, hball⟩ := hx'
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x' (half_pos hr)) fun y' hy' ↦ ?_
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, nonpos_iff_eq_zero]
    refine ⟨r / 2, half_pos hr, measure_mono_null ?_ hball⟩
    intro z' hz'
    rw [Metric.mem_ball] at hy' hz' ⊢
    linarith [dist_triangle z' y' x']
  have hSc_zero : 𝒲 Sᶜ = 0 := by
    rw [hS_closed.isOpen_compl.measurableSet.measure_eq_iSup_isCompact 𝒲]
    refine iSup₂_eq_bot.mpr fun K hKSc ↦ iSup_eq_bot.mpr fun hK ↦ ?_
    have hex : ∀ x' ∈ K, ∃ r > 0, 𝒲 (Metric.ball x' r) = 0 := by
      intro x' hx'
      have hxS : x' ∈ Sᶜ := hKSc hx'
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt,
        nonpos_iff_eq_zero] at hxS
      rcases hxS with ⟨r, hr, hball⟩
      exact ⟨r, hr, hball⟩
    choose r hr hball using hex
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x' : K ↦ Metric.ball x'.1 (r x'.1 x'.2))
      (fun x' ↦ Metric.isOpen_ball) (fun x' hx' ↦ Set.mem_iUnion.mpr ⟨⟨x', hx'⟩,
        Metric.mem_ball_self (hr x' hx')⟩)
    refine measure_mono_null ht ?_
    rw [← nonpos_iff_eq_zero]
    calc 𝒲 (⋃ x' ∈ t, Metric.ball x'.1 (r x'.1 x'.2))
      _ ≤ ∑ x' ∈ t, 𝒲 (Metric.ball x'.1 (r x'.1 x'.2)) := measure_biUnion_finset_le t _
      _ = 0 := by simp [hball]
  have hS_ne : S.Nonempty := by
    by_contra! hempty
    have hSc_univ : Sᶜ = Set.univ := by simp [hempty]
    have h1 : 𝒲 Set.univ = 0 := hSc_univ ▸ hSc_zero
    simp at h1
  have hS_rot : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ x' ∈ S, ∀ y' ∈ S, a • x' + b • y' ∈ S := by
    intro a b hab x' hx' y' hy' r hr
    let f_ab : StrongDual ℝ B → StrongDual ℝ B → StrongDual ℝ B := fun u v ↦ a • u + b • v
    have hf_cont : Continuous (Function.uncurry f_ab) := by
      unfold f_ab Function.uncurry
      fun_prop
    have hf_u_cont (u : StrongDual ℝ B) : Continuous (f_ab u) :=
      hf_cont.comp (continuous_const.prodMk continuous_id)
    let K : StrongDual ℝ B → Measure (StrongDual ℝ B) := fun u ↦ 𝒲.map (f_ab u)
    have hK_prob (u : StrongDual ℝ B) : IsProbabilityMeasure (K u) :=
      ⟨by rw [Measure.map_apply (hf_u_cont u).measurable MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
    have hK_meas : Measurable K := by
      refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
      induction E, hE using MeasurableSpace.induction_on_inter
          (BorelSpace.measurable_eq (α := StrongDual ℝ B))
          (isPiSystem_isOpen (α := StrongDual ℝ B)) with
      | empty => simp [K]
      | basic U hU =>
        have hU_open : IsOpen U := hU
        have hlsc : LowerSemicontinuous (fun u : StrongDual ℝ B ↦ 𝒲 ((f_ab u) ⁻¹' U)) :=
          lowerSemicontinuous_measure_open_preimage 𝒲 hf_cont hU_open
        have heq : (fun u : StrongDual ℝ B ↦ K u U) = fun u ↦ 𝒲 ((f_ab u) ⁻¹' U) := by
          ext u
          exact Measure.map_apply (hf_u_cont u).measurable hU_open.measurableSet
        rw [heq]
        exact hlsc.measurable
      | compl E hE ih =>
        have heq : (fun u : StrongDual ℝ B ↦ K u Eᶜ) = fun u ↦ 1 - K u E := by
          ext u
          have : IsProbabilityMeasure (K u) := hK_prob u
          exact prob_compl_eq_one_sub hE
        rw [heq]
        exact measurable_const.sub ih
      | iUnion f hdisj hf ih =>
        have heq : (fun u : StrongDual ℝ B ↦ K u (⋃ i, f i)) = fun u ↦ ∑' i, K u (f i) := by
          ext u
          exact measure_iUnion hdisj hf
        rw [heq]
        exact Measurable.tsum ih
    let μ_ab : Measure (StrongDual ℝ B) := 𝒲.bind K
    have hμ_prob : IsProbabilityMeasure μ_ab := by
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
      simp [K]
    have hμ_reg : μ_ab.InnerRegular := by
      refine ⟨fun s hs r₀ hr₀ ↦ ?_⟩
      let ε : ℝ≥0∞ := μ_ab s - r₀
      have hε_pos : 0 < ε := tsub_pos_of_lt hr₀
      let δ : ℝ≥0∞ := ε / 2
      have hδ_ne : δ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε_pos.ne', by norm_num⟩
      obtain ⟨C₁, _, hC₁, hC₁_diff⟩ :=
        MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top 𝒲 _) hδ_ne
      obtain ⟨C₂, _, hC₂, hC₂_diff⟩ :=
        MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top 𝒲 _) hδ_ne
      have hC₁_compl : 𝒲 C₁ᶜ < δ := by simpa [Set.compl_eq_univ_sdiff] using hC₁_diff
      have hC₂_compl : 𝒲 C₂ᶜ < δ := by simpa [Set.compl_eq_univ_sdiff] using hC₂_diff
      let M : Set (StrongDual ℝ B) := (Function.uncurry f_ab) '' (C₁ ×ˢ C₂)
      have hM_comp : IsCompact M := (hC₁.prod hC₂).image hf_cont
      have hMc_lt : μ_ab Mᶜ < ε := by
        rw [Measure.bind_apply hM_comp.isClosed.measurableSet.compl hK_meas.aemeasurable]
        have h_est : ∀ u : StrongDual ℝ B,
            K u Mᶜ ≤ C₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) u + 𝒲 C₂ᶜ := by
          intro u
          by_cases hu : u ∈ C₁
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), zero_add,
              Measure.map_apply (hf_u_cont u).measurable hM_comp.isClosed.measurableSet.compl]
            refine measure_mono fun v hv hMv ↦ hv ?_
            exact ⟨(u, v), ⟨hu, hMv⟩, rfl⟩
          · rw [Set.indicator_of_mem hu]
            have : IsProbabilityMeasure (K u) := hK_prob u
            exact (prob_le_one).trans le_self_add
        calc ∫⁻ u, K u Mᶜ ∂𝒲
          _ ≤ ∫⁻ u, (C₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) u + 𝒲 C₂ᶜ) ∂𝒲 := lintegral_mono h_est
          _ = 𝒲 C₁ᶜ + 𝒲 C₂ᶜ := by
              rw [lintegral_add_right _ measurable_const,
                lintegral_indicator hC₁.isClosed.measurableSet.compl, lintegral_const]
              simp
          _ < δ + δ := ENNReal.add_lt_add hC₁_compl hC₂_compl
          _ = ε := ENNReal.add_halves ε
      have hsM_gt : r₀ < μ_ab (s ∩ M) := by
        have hle : μ_ab s ≤ μ_ab (s ∩ M) + μ_ab Mᶜ := by
          calc μ_ab s
            _ = μ_ab (s ∩ M) + μ_ab (s \ M) :=
              (measure_inter_add_sdiff s hM_comp.isClosed.measurableSet).symm
            _ ≤ μ_ab (s ∩ M) + μ_ab Mᶜ := by gcongr; exact Set.sdiff_subset_compl s M
        have hr₀_ne : r₀ ≠ ⊤ := (hr₀.trans (measure_lt_top μ_ab s)).ne
        have h1 : r₀ + μ_ab Mᶜ < r₀ + ε := ENNReal.add_lt_add_left hr₀_ne hMc_lt
        rw [add_comm r₀ ε, tsub_add_cancel_of_le hr₀.le] at h1
        exact (lt_tsub_iff_right.mpr h1).trans_le (tsub_le_iff_right.mpr hle)
      have : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
      let μM : Measure M := μ_ab.comap Subtype.val
      have : IsFiniteMeasure μM :=
        ⟨by rw [Measure.comap_apply Subtype.val Subtype.val_injective
              (fun t ht ↦ hM_comp.measurableSet.subtype_image ht) μ_ab MeasurableSet.univ]
            exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ_ab Set.univ)⟩
      have hμM_reg : μM.InnerRegular := inferInstance
      have hs_pre_meas : MeasurableSet ((Subtype.val : M → StrongDual ℝ B) ⁻¹' (s ∩ M)) :=
        (hs.inter hM_comp.isClosed.measurableSet).preimage measurable_subtype_coe
      have hs_pre_gt : r₀ < μM ((Subtype.val : M → StrongDual ℝ B) ⁻¹' (s ∩ M)) := by
        rwa [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun t ht ↦ hM_comp.measurableSet.subtype_image ht) μ_ab hs_pre_meas,
          Set.image_preimage_eq_of_subset
            (Set.inter_subset_right.trans Subtype.range_coe.symm.subset)]
      obtain ⟨C₀, hC₀_sub, hC₀_comp, hC₀_gt⟩ := hμM_reg.innerRegular hs_pre_meas r₀ hs_pre_gt
      refine ⟨Subtype.val '' C₀, ?_, hC₀_comp.image continuous_subtype_val, ?_⟩
      · exact (Set.image_mono hC₀_sub).trans
          ((Set.image_preimage_subset _ _).trans Set.inter_subset_left)
      · rwa [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun t ht ↦ hM_comp.measurableSet.subtype_image ht) μ_ab hC₀_comp.measurableSet] at hC₀_gt
    have hμ_eq_𝒲 : μ_ab = 𝒲 := by
      refine ext_of_charFunDual_of_innerRegular hμ_reg h𝒲.innerRegular ?_
      ext x''
      rw [charFunDual_apply, Measure.integral_bind hK_meas.aemeasurable]
      · have h_in (u : StrongDual ℝ B) :
            (∫ w : StrongDual ℝ B, Complex.exp ((x'' w : ℝ) * Complex.I) ∂(K u)) =
              Complex.exp ((x'' (a • u) : ℝ) * Complex.I) * charFunDual 𝒲 (b • x'') := by
          dsimp only [K]
          rw [integral_map (hf_u_cont u).measurable.aemeasurable (by fun_prop)]
          have h_split : (fun v : StrongDual ℝ B ↦
              Complex.exp ((x'' (f_ab u v) : ℝ) * Complex.I)) =
              fun v ↦ Complex.exp ((x'' (a • u) : ℝ) * Complex.I) *
                Complex.exp (((b • x'') v : ℝ) * Complex.I) := by
            ext v
            dsimp only [f_ab]
            rw [map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
            congr 2
            simp [smul_apply, map_smul, smul_eq_mul]
          rw [h_split, integral_const_mul, charFunDual_apply]
        simp_rw [h_in, integral_mul_const]
        have h_out : (∫ u : StrongDual ℝ B, Complex.exp ((x'' (a • u) : ℝ) * Complex.I) ∂𝒲) =
            charFunDual 𝒲 (a • x'') := by
          rw [charFunDual_apply]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          simp [smul_apply, map_smul, smul_eq_mul]
        rw [h_out, h𝒲.charFunDual_eq (a • x''), h𝒲.charFunDual_eq (b • x''),
          h𝒲.charFunDual_eq x'', ← Complex.exp_add]
        congr 1
        simp only [smul_apply, map_smul, smul_eq_mul, Complex.ofReal_mul]
        have habC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast hab
        linear_combination -(((x'' (A x'') : ℝ) : ℂ) / 2) * habC
      · refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun w ↦ ?_)
        rw [Complex.norm_exp_ofReal_mul_I]
    let z : StrongDual ℝ B := a • x' + b • y'
    let U_z : Set (StrongDual ℝ B) := Metric.ball z r
    have hUz_open : IsOpen U_z := Metric.isOpen_ball
    let g_u : StrongDual ℝ B → ℝ := fun u ↦ (K u).real U_z
    have hg_nonneg : ∀ u, 0 ≤ g_u u := fun _ ↦ ENNReal.toReal_nonneg
    have hgx'_pos : 0 < g_u x' := by
      have : IsProbabilityMeasure (K x') := hK_prob x'
      dsimp only [g_u, K]
      rw [measureReal_def, Measure.map_apply (hf_u_cont x').measurable hUz_open.measurableSet]
      refine ENNReal.toReal_pos ?_ (measure_ne_top 𝒲 _)
      have hopen_pre : IsOpen ((f_ab x') ⁻¹' U_z) := (hf_u_cont x').isOpen_preimage U_z hUz_open
      have hy'_mem : y' ∈ (f_ab x') ⁻¹' U_z := by
        simp [U_z, z, f_ab, Metric.mem_ball, hr]
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hopen_pre y' hy'_mem
      exact ((hy' r₂ hr₂).trans_le (measure_mono hr₂_sub)).ne'
    have hg_lsc : LowerSemicontinuous g_u := by
      intro u₀ y₀ hy₀
      by_cases hy₀_neg : y₀ < 0
      · exact Eventually.of_forall fun u ↦ hy₀_neg.trans_le (hg_nonneg u)
      · push Not at hy₀_neg
        have hK_eq : (fun u ↦ K u U_z) = fun u ↦ 𝒲 ((f_ab u) ⁻¹' U_z) := by
          ext u; exact Measure.map_apply (hf_u_cont u).measurable hUz_open.measurableSet
        have hlsc := lowerSemicontinuous_measure_open_preimage 𝒲 hf_cont hUz_open
        rw [← hK_eq] at hlsc
        have hy₀_lt : ENNReal.ofReal y₀ < K u₀ U_z := by
          have : IsProbabilityMeasure (K u₀) := hK_prob u₀
          rw [← ENNReal.ofReal_toReal (measure_ne_top (K u₀) U_z)]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy₀_neg).mpr hy₀
        filter_upwards [hlsc u₀ (ENNReal.ofReal y₀) hy₀_lt] with u hu
        have : IsProbabilityMeasure (K u) := hK_prob u
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy₀_neg).mp
          (hu.trans_eq (ENNReal.ofReal_toReal (measure_ne_top (K u) U_z)).symm)
    let V_x' : Set (StrongDual ℝ B) := {u | g_u x' / 2 < g_u u}
    have hVx'_open : IsOpen V_x' := hg_lsc.isOpen_preimage (g_u x' / 2)
    have hx'_mem_V : x' ∈ V_x' := by dsimp only [V_x', Set.mem_ofPred_eq]; linarith
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hVx'_open x' hx'_mem_V
    have hWV_pos : 0 < 𝒲 V_x' := (hx' r₁ hr₁).trans_le (measure_mono hr₁_sub)
    have h_bind_real : μ_ab.real U_z = ∫ u, g_u u ∂𝒲 :=
      Measure.bind_apply_real hK_meas.aemeasurable hUz_open.measurableSet
        (ae_of_all _ fun u ↦ by
          have : IsProbabilityMeasure (K u) := hK_prob u
          exact measure_ne_top _ _)
    have hg_int : Integrable g_u 𝒲 := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun u ↦ ?_)
      · exact ((Measure.measurable_coe hUz_open.measurableSet).comp
          hK_meas).ennreal_toReal.aestronglyMeasurable
      · have : IsProbabilityMeasure (K u) := hK_prob u
        rw [Real.norm_of_nonneg (hg_nonneg u)]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := K u))
    have h_int_pos : 0 < ∫ u, g_u u ∂𝒲 := by
      have hpos_enn : 0 < ∫⁻ u, ENNReal.ofReal (g_u u) ∂𝒲 := by
        calc (0 : ℝ≥0∞)
          _ < ENNReal.ofReal (g_u x' / 2) * 𝒲 V_x' :=
              ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hgx'_pos)).ne' hWV_pos.ne'
          _ = ∫⁻ _ in V_x', ENNReal.ofReal (g_u x' / 2) ∂𝒲 := by simp
          _ ≤ ∫⁻ u in V_x', ENNReal.ofReal (g_u u) ∂𝒲 :=
              setLIntegral_mono' hVx'_open.measurableSet fun u hu ↦ ENNReal.ofReal_le_ofReal hu.le
          _ ≤ ∫⁻ u, ENNReal.ofReal (g_u u) ∂𝒲 := setLIntegral_le_lintegral _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
        ENNReal.ofReal_pos] at hpos_enn
      exact hpos_enn
    rw [← hμ_eq_𝒲, ← ENNReal.ofReal_toReal (measure_ne_top μ_ab U_z)]
    refine ENNReal.ofReal_pos.mpr ?_
    rw [← measureReal_def, h_bind_real]
    exact h_int_pos
  have hS_neg : ∀ x' ∈ S, -x' ∈ S := by
    intro x' hx'
    simpa using hS_rot (-1) 0 (by norm_num) x' hx' x' hx'
  have hS_zero : (0 : StrongDual ℝ B) ∈ S := by
    obtain ⟨x₀', hx₀'⟩ := hS_ne
    have h := hS_rot (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num) x₀' hx₀' (-x₀') (hS_neg x₀' hx₀')
    have heq : (1 / Real.sqrt 2) • x₀' + (1 / Real.sqrt 2) • (-x₀') = 0 := by
      rw [smul_neg, add_neg_cancel]
    rwa [heq] at h
  have hS_double : ∀ x' ∈ S, (2 : ℝ) • x' ∈ S := by
    intro x' hx'
    have h1 := hS_rot (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num) x' hx' x' hx'
    have h2 := hS_rot (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num) ((1 / Real.sqrt 2) • x' + (1 / Real.sqrt 2) • x') h1
      ((1 / Real.sqrt 2) • x' + (1 / Real.sqrt 2) • x') h1
    have heq : (1 / Real.sqrt 2) • ((1 / Real.sqrt 2) • x' + (1 / Real.sqrt 2) • x') +
        (1 / Real.sqrt 2) • ((1 / Real.sqrt 2) • x' + (1 / Real.sqrt 2) • x') = (2 : ℝ) • x' := by
      simp only [smul_add, smul_smul]
      have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hsq]
      module
    rwa [heq] at h2
  have hS_pow_two : ∀ (k : ℕ) (x' : StrongDual ℝ B), x' ∈ S → ((2 : ℝ) ^ k) • x' ∈ S := by
    intro k
    induction k with
    | zero => intro x' hx'; simpa using hx'
    | succ k ih =>
      intro x' hx'
      rw [pow_succ', ← smul_smul]
      exact hS_double _ (ih x' hx')
  have hS_smul : ∀ (a : ℝ) (x' : StrongDual ℝ B), x' ∈ S → a • x' ∈ S := by
    intro a x' hx'
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|a|) one_lt_two
    have ha_le : (a / (2 : ℝ) ^ k) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg a) hk.le 2
    let b : ℝ := Real.sqrt (1 - (a / (2 : ℝ) ^ k) ^ 2)
    have hab : (a / (2 : ℝ) ^ k) ^ 2 + b ^ 2 = 1 := by
      dsimp only [b]
      rw [Real.sq_sqrt (by linarith)]
      ring
    have hstep := hS_rot (a / (2 : ℝ) ^ k) b hab x' hx' 0 hS_zero
    simp only [smul_zero, add_zero] at hstep
    have hmul := hS_pow_two k _ hstep
    rw [smul_smul, mul_div_cancel₀ _ (by positivity)] at hmul
    exact hmul
  have hS_add : ∀ x' ∈ S, ∀ y' ∈ S, x' + y' ∈ S := by
    intro x' hx' y' hy'
    have h1 := hS_rot (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num) (Real.sqrt 2 • x') (hS_smul _ x' hx') (Real.sqrt 2 • y') (hS_smul _ y' hy')
    have hsq : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 :=
      one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))
    simpa only [smul_smul, hsq, one_smul] using h1
  let S_sub : Submodule ℝ (StrongDual ℝ B) :=
    { carrier := S
      zero_mem' := hS_zero
      add_mem' := fun hx hy ↦ hS_add _ hx _ hy
      smul_mem' := fun a _ hx ↦ hS_smul a _ hx }
  have hS_top : S_sub = ⊤ := by
    by_contra hne_top
    rw [Submodule.eq_top_iff'] at hne_top
    push Not at hne_top
    obtain ⟨x₀', hx₀'⟩ := hne_top
    obtain ⟨x'', u, hlt_S, hgt_x₀⟩ :=
      geometric_hahn_banach_closed_point S_sub.convex hS_closed hx₀'
    have hu_pos : 0 < u := by simpa using hlt_S 0 hS_zero
    have hx''_S : ∀ y' ∈ S, x'' y' = 0 := by
      intro y' hy'
      by_contra hne0
      have hmem : (u / x'' y') • y' ∈ S := hS_smul _ y' hy'
      have hcontra := hlt_S ((u / x'' y') • y') hmem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne0] at hcontra
      exact lt_irrefl u hcontra
    have hx''_ne : x'' ≠ 0 := by
      intro h0
      rw [h0] at hgt_x₀
      simp at hgt_x₀
      linarith
    have hchar1 : charFunDual 𝒲 x'' = 1 := by
      rw [charFunDual_apply]
      have hae : (fun y' : StrongDual ℝ B ↦ Complex.exp ((x'' y' : ℂ) * Complex.I)) =ᵐ[𝒲]
          fun _ ↦ (1 : ℂ) := by
        have hmem_ae : ∀ᵐ y' ∂𝒲, y' ∈ S := by
          rw [ae_iff]
          exact hSc_zero
        filter_upwards [hmem_ae] with y' hy'
        simp [hx''_S y' hy']
      rw [integral_congr_ae hae, integral_const]
      simp
    have hnorm1 : ‖charFunDual 𝒲 x''‖ = 1 := by simp [hchar1]
    rw [h𝒲.charFunDual_eq x'', Complex.norm_exp] at hnorm1
    have hre : (-((x'' (A x'') : ℝ) : ℂ) / 2).re = -(x'' (A x'')) / 2 := by simp
    rw [hre, Real.exp_eq_one_iff] at hnorm1
    have hpos := h𝒲.nondeg x'' hx''_ne
    linarith
  obtain ⟨x', hxU⟩ := hUne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x' hxU
  have hx'S : x' ∈ S := by
    change x' ∈ S_sub
    rw [hS_top]
    trivial
  exact (hx'S r hr).trans_le (measure_mono hrU)

/-- Gaussian-type covariance kernel $k_A(x, y) = \exp(-\langle A(x - y), x - y \rangle / 2)$ on a
Banach space $B$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def banachGaussianKernel
    (A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B) (x y : B) : ℝ :=
  Real.exp (-((A (NormedSpace.inclusionInDoubleDual ℝ B (x - y))) (x - y)) / 2)

/-- General $\Phi_\infty^+$ covariance kernel:
$k(x, y) = \varphi(\langle A(x - y), x - y \rangle)$ on a Banach space $B$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def banachCovarianceKernel
    (A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B) (φ : ℝ → ℝ) (x y : B) : ℝ :=
  φ ((A (NormedSpace.inclusionInDoubleDual ℝ B (x - y))) (x - y))

omit [MeasurableSpace B] [BorelSpace B] in
private lemma banach_quadForm_nonneg
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲) (z : B) :
    0 ≤ (A (NormedSpace.inclusionInDoubleDual ℝ B z)) z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hne : NormedSpace.inclusionInDoubleDual ℝ B z ≠ 0 := by
      intro h0
      obtain ⟨L, _, hLz⟩ := exists_dual_vector ℝ z (norm_ne_zero_iff.mpr hz)
      have h0L := congrArg (fun f : StrongDual ℝ (StrongDual ℝ B) ↦ f L) h0
      change L z = 0 at h0L
      rw [hLz] at h0L
      exact hz (norm_eq_zero.mp h0L)
    exact (h𝒲.nondeg _ hne).le

omit [MeasurableSpace B] [BorelSpace B] in
private lemma banachGaussianKernel_eq_integral_cos
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲) (x y : B) :
    banachGaussianKernel A x y =
      ∫ x' : StrongDual ℝ B, Real.cos (x' x - x' y) ∂𝒲 := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  have hchar := h𝒲.charFunDual_eq (NormedSpace.inclusionInDoubleDual ℝ B (x - y))
  have hre : (charFunDual 𝒲 (NormedSpace.inclusionInDoubleDual ℝ B (x - y))).re =
      banachGaussianKernel A x y := by
    rw [hchar, Complex.exp_re]
    unfold banachGaussianKernel
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
      Complex.div_ofNat_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_div,
      Real.cos_zero, mul_one]
    rfl
  rw [← hre, charFunDual_apply]
  have hint : Integrable (fun x' : StrongDual ℝ B ↦
      Complex.exp (((NormedSpace.inclusionInDoubleDual ℝ B (x - y) x' : ℝ) : ℂ) *
        Complex.I)) 𝒲 := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (by fun_prop : Continuous fun x' : StrongDual ℝ B ↦
        Complex.exp (((NormedSpace.inclusionInDoubleDual ℝ B (x - y) x' : ℝ) : ℂ) *
          Complex.I)).aestronglyMeasurable
    · refine ae_of_all _ fun x' ↦ ?_
      rw [Complex.norm_exp_ofReal_mul_I]
  have h_re_int :
      (∫ v : StrongDual ℝ B,
        Complex.exp (((NormedSpace.inclusionInDoubleDual ℝ B (x - y) v : ℝ) : ℂ) *
          Complex.I) ∂𝒲).re =
        ∫ v : StrongDual ℝ B,
          (Complex.exp (((NormedSpace.inclusionInDoubleDual ℝ B (x - y) v : ℝ) : ℂ) *
            Complex.I)).re ∂𝒲 := by
    simpa only [RCLike.re_to_complex] using (integral_re hint).symm
  refine h_re_int.trans (integral_congr_ae (ae_of_all _ fun x' ↦ ?_))
  change (Complex.exp ((x' (x - y) : ℝ) * Complex.I)).re = Real.cos (x' x - x' y)
  rw [Complex.exp_ofReal_mul_I_re, map_sub]

omit [MeasurableSpace B] [BorelSpace B] in
private lemma banach_integrable_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α)
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

omit [MeasurableSpace B] [BorelSpace B] in
private lemma banach_integral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α)
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (banach_integrable_finset_sum μ s f hf_s), ih hf_s]

omit [MeasurableSpace B] [BorelSpace B] in
private lemma banach_quadForm_isConditionallyNegDef
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲) :
    TauCeti.IsConditionallyNegDef
      (fun x y : B ↦ (A (NormedSpace.inclusionInDoubleDual ℝ B (x - y))) (x - y)) := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  refine TauCeti.isConditionallyNegDef_of_posSemidef_exp fun t ht ↦ ?_
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ x c ↦ ?_⟩
  · have hneg : x - y = -(y - x) := (neg_sub y x).symm
    simp only [hneg, map_neg, neg_apply, neg_neg, Complex.star_def, Complex.conj_ofReal]
  · let s : ℝ := Real.sqrt (2 * t)
    have hs2 : s ^ 2 / 2 = t := by
      dsimp only [s]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hterm : ∀ i j : ι,
        Real.exp (-(t * (A (NormedSpace.inclusionInDoubleDual ℝ B (x i - x j))) (x i - x j))) =
          ∫ x' : StrongDual ℝ B, Real.cos (x' (s • x i) - x' (s • x j)) ∂𝒲 := by
      intro i j
      have hquad : (A (NormedSpace.inclusionInDoubleDual ℝ B (s • x i - s • x j)))
          (s • x i - s • x j) =
          s ^ 2 * (A (NormedSpace.inclusionInDoubleDual ℝ B (x i - x j))) (x i - x j) := by
        simp only [← smul_sub, map_smul, smul_apply, smul_eq_mul]
        ring
      have hexp : Real.exp
          (-(t * (A (NormedSpace.inclusionInDoubleDual ℝ B (x i - x j))) (x i - x j))) =
          banachGaussianKernel A (s • x i) (s • x j) := by
        unfold banachGaussianKernel
        rw [hquad]
        congr 1
        calc -(t * (A (NormedSpace.inclusionInDoubleDual ℝ B (x i - x j))) (x i - x j))
          _ = -(s ^ 2 / 2 *
                (A (NormedSpace.inclusionInDoubleDual ℝ B (x i - x j))) (x i - x j)) := by
            rw [hs2]
          _ = -(s ^ 2 *
                (A (NormedSpace.inclusionInDoubleDual ℝ B (x i - x j))) (x i - x j)) / 2 := by
            ring
      rw [hexp, banachGaussianKernel_eq_integral_cos h𝒲]
    simp_rw [hterm]
    have hint_cos (i j : ι) :
        Integrable (fun x' : StrongDual ℝ B ↦ Real.cos (x' (s • x i) - x' (s • x j))) 𝒲 := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (by fun_prop : Continuous fun x' : StrongDual ℝ B ↦
          Real.cos (x' (s • x i) - x' (s • x j))).aestronglyMeasurable
      · exact ae_of_all _ fun x' ↦ Real.abs_cos_le_one _
    have hpt : ∀ x' : StrongDual ℝ B,
        (∑ i : ι, ∑ j : ι,
          star (c i) * ((Real.cos (x' (s • x i) - x' (s • x j)) : ℝ) : ℂ) * c j) =
          ((Complex.normSq (∑ i : ι, c i * ((Real.cos (x' (s • x i)) : ℝ) : ℂ)) +
            Complex.normSq (∑ i : ι, c i * ((Real.sin (x' (s • x i)) : ℝ) : ℂ)) : ℝ) : ℂ) := by
      intro x'
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal,
        Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul,
        mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;>
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    have hint_ij (i j : ι) : Integrable (fun x' : StrongDual ℝ B ↦
        star (c i) * ((Real.cos (x' (s • x i) - x' (s • x j)) : ℝ) : ℂ) * c j) 𝒲 :=
      ((hint_cos i j).ofReal.const_mul (star (c i))).mul_const (c j)
    have hsum_eq : (∑ i : ι, ∑ j : ι,
        star (c i) * ((∫ x' : StrongDual ℝ B, Real.cos (x' (s • x i) - x' (s • x j)) ∂𝒲 : ℝ) : ℂ) *
          c j) =
        ((∫ x' : StrongDual ℝ B,
          (Complex.normSq (∑ i : ι, c i * ((Real.cos (x' (s • x i)) : ℝ) : ℂ)) +
            Complex.normSq (∑ i : ι, c i * ((Real.sin (x' (s • x i)) : ℝ) : ℂ))) ∂𝒲 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp_rw [← hpt, ← integral_complex_ofReal]
      rw [banach_integral_finset_sum 𝒲 _ _ fun i _ ↦
        banach_integrable_finset_sum 𝒲 _ _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [banach_integral_finset_sum 𝒲 _ _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const]
    rw [hsum_eq]
    exact_mod_cast
      (integral_nonneg fun _ ↦ add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

omit [MeasurableSpace B] [BorelSpace B] in
/-- Positive semidefiniteness of $k(x, y) = \varphi(\langle A(x - y), x - y \rangle)$ for any
$\varphi \in \Phi_\infty$. -/
theorem banachCovarianceKernel_posSemidef
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲)
    {φ : ℝ → ℝ} (hφ : IsLaplaceKernelProfile φ) :
    Matrix.PosSemidef (banachCovarianceKernel A φ) := by
  obtain ⟨ν, hfin, heq⟩ := hφ
  let q : B → B → ℝ := fun x y ↦ (A (NormedSpace.inclusionInDoubleDual ℝ B (x - y))) (x - y)
  have hcnd := banach_quadForm_isConditionallyNegDef h𝒲
  refine TauCeti.posSemidef_iff_finite_sum.mpr ⟨fun x y ↦ ?_, fun {ι : Type} _ x c ↦ ?_⟩
  · simp only [star_trivial, banachCovarianceKernel]
    congr 1
    have hneg : x - y = -(y - x) := (neg_sub y x).symm
    simp only [hneg, map_neg, neg_apply, neg_neg]
  · simp only [star_trivial, banachCovarianceKernel]
    have hrew (i j : ι) :
        φ (q (x i) (x j)) = ∫ θ : ℝ≥0, Real.exp (-(q (x i) (x j) * (θ : ℝ))) ∂ν := by
      rw [heq (q (x i) (x j)) (banach_quadForm_nonneg h𝒲 (x i - x j)),
        TauCeti.laplaceTransform_apply]
    change ∑ i : ι, ∑ j : ι, c i * φ (q (x i) (x j)) * c j ≥ 0
    simp_rw [hrew]
    have hint (i j : ι) :
        Integrable (fun θ : ℝ≥0 ↦ c i * Real.exp (-(q (x i) (x j) * (θ : ℝ))) * c j) ν := by
      refine Integrable.of_bound (by fun_prop) (|c i| * |c j|) (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hexp1 : Real.exp (-(q (x i) (x j) * (θ : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [banach_quadForm_nonneg h𝒲 (x i - x j), θ.coe_nonneg])
      calc |c i| * Real.exp (-(q (x i) (x j) * (θ : ℝ))) * |c j|
        _ ≤ |c i| * 1 * |c j| := by gcongr
        _ = |c i| * |c j| := by ring
    have hsum_eq : (∑ i : ι, ∑ j : ι,
        c i * (∫ θ : ℝ≥0, Real.exp (-(q (x i) (x j) * (θ : ℝ))) ∂ν) * c j) =
        ∫ θ : ℝ≥0, ∑ i : ι, ∑ j : ι,
          c i * Real.exp (-(q (x i) (x j) * (θ : ℝ))) * c j ∂ν := by
      simp_rw [← integral_const_mul, ← integral_mul_const]
      rw [banach_integral_finset_sum ν _ _ fun i _ ↦
        banach_integrable_finset_sum ν _ _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [banach_integral_finset_sum ν _ _ fun j _ ↦ hint i j]
    rw [hsum_eq]
    refine integral_nonneg fun θ ↦ ?_
    have hpsd := (TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp hcnd)
      (θ : ℝ) θ.coe_nonneg
    have hquad := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x c
    dsimp only [q]
    simpa [star_trivial, mul_comm] using hquad

private lemma eq_zero_of_continuous_nonneg_integral_eq_zero {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} (hsupp : ∀ U : Set α, IsOpen U → U.Nonempty → 0 < μ U)
    {f : α → ℝ} (hf : Continuous f) (hnonneg : ∀ x, 0 ≤ f x)
    (hint : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0) (x₀ : α) :
    f x₀ = 0 := by
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hnonneg x₀) (Ne.symm hne)
  let U : Set α := {x | f x₀ / 2 < f x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf
  have hU_ne : U.Nonempty := ⟨x₀, by dsimp only [U, Set.mem_ofPred_eq]; linarith⟩
  have hμU : 0 < μ U := hsupp U hU_open hU_ne
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
      hzero, ENNReal.ofReal_zero]
  have hbound : ENNReal.ofReal (f x₀ / 2) * μ U ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    calc ENNReal.ofReal (f x₀ / 2) * μ U
      _ = ∫⁻ _ in U, ENNReal.ofReal (f x₀ / 2) ∂μ := by simp
      _ ≤ ∫⁻ x in U, ENNReal.ofReal (f x) ∂μ :=
        setLIntegral_mono' hU_open.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal hx.le
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := setLIntegral_le_lintegral _ _
  rw [hlint, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hbound
  rcases hbound with h1 | h2
  · linarith
  · exact hμU.ne' h2

omit [MeasurableSpace B] [BorelSpace B] in
private lemma continuous_uncurry_cos_eval :
    Continuous (Function.uncurry fun (x' : StrongDual ℝ B) (x : B) ↦ Real.cos (x' x)) :=
  Real.continuous_cos.comp isBoundedBilinearMap_apply.continuous

omit [MeasurableSpace B] [BorelSpace B] in
private lemma continuous_uncurry_sin_eval :
    Continuous (Function.uncurry fun (x' : StrongDual ℝ B) (x : B) ↦ Real.sin (x' x)) :=
  Real.continuous_sin.comp isBoundedBilinearMap_apply.continuous

private lemma banachGaussianKernel_doubleIntegral_eq
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲)
    {m₁ m₂ : Measure B} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (hm₁ : m₁.InnerRegular) (hm₂ : m₂.InnerRegular) :
    (∫ x : B, ∫ y : B, banachGaussianKernel A x y ∂m₂ ∂m₁) =
      ∫ x' : StrongDual ℝ B,
        (∫ x : B, Real.cos (x' x) ∂m₁) * (∫ y : B, Real.cos (x' y) ∂m₂) +
        (∫ x : B, Real.sin (x' x) ∂m₁) * (∫ y : B, Real.sin (x' y) ∂m₂) ∂𝒲 := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  have hcos_cont := continuous_uncurry_cos_eval (B := B)
  have hsin_cont := continuous_uncurry_sin_eval (B := B)
  simp_rw [banachGaussianKernel_eq_integral_cos h𝒲, Real.cos_sub]
  have hsplit : ∀ x y : B,
      (∫ x' : StrongDual ℝ B,
        Real.cos (x' x) * Real.cos (x' y) + Real.sin (x' x) * Real.sin (x' y) ∂𝒲) =
        (∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲) +
        (∫ x' : StrongDual ℝ B, Real.sin (x' x) * Real.sin (x' y) ∂𝒲) := by
    intro x y
    refine integral_add ?_ ?_
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (by fun_prop : Continuous fun x' : StrongDual ℝ B ↦
          Real.cos (x' x) * Real.cos (x' y)).aestronglyMeasurable
        (ae_of_all _ fun x' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [Real.abs_cos_le_one (x' x), Real.abs_cos_le_one (x' y),
        abs_nonneg (Real.cos (x' x)), abs_nonneg (Real.cos (x' y))]
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (by fun_prop : Continuous fun x' : StrongDual ℝ B ↦
          Real.sin (x' x) * Real.sin (x' y)).aestronglyMeasurable
        (ae_of_all _ fun x' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [Real.abs_sin_le_one (x' x), Real.abs_sin_le_one (x' y),
        abs_nonneg (Real.sin (x' x)), abs_nonneg (Real.sin (x' y))]
  simp_rw [hsplit]
  have hcos_xy_cont : Continuous (Function.uncurry fun (p : B × B) (x' : StrongDual ℝ B) ↦
      Real.cos (x' p.1) * Real.cos (x' p.2)) :=
    (hcos_cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
      (hcos_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hsin_xy_cont : Continuous (Function.uncurry fun (p : B × B) (x' : StrongDual ℝ B) ↦
      Real.sin (x' p.1) * Real.sin (x' p.2)) :=
    (hsin_cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
      (hsin_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hcos_int_cont : Continuous (fun p : B × B ↦
      ∫ x' : StrongDual ℝ B, Real.cos (x' p.1) * Real.cos (x' p.2) ∂𝒲) := by
    refine continuous_integral_of_bound hcos_xy_cont (C := 1) fun p x' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [Real.abs_cos_le_one (x' p.1), Real.abs_cos_le_one (x' p.2),
      abs_nonneg (Real.cos (x' p.1)), abs_nonneg (Real.cos (x' p.2))]
  have hsin_int_cont : Continuous (fun p : B × B ↦
      ∫ x' : StrongDual ℝ B, Real.sin (x' p.1) * Real.sin (x' p.2) ∂𝒲) := by
    refine continuous_integral_of_bound hsin_xy_cont (C := 1) fun p x' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [Real.abs_sin_le_one (x' p.1), Real.abs_sin_le_one (x' p.2),
      abs_nonneg (Real.sin (x' p.1)), abs_nonneg (Real.sin (x' p.2))]
  have h_inner (x : B) :
      (∫ y : B, (∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲) +
        (∫ x' : StrongDual ℝ B, Real.sin (x' x) * Real.sin (x' y) ∂𝒲) ∂m₂) =
        (∫ y : B, ∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲 ∂m₂) +
        (∫ y : B, ∫ x' : StrongDual ℝ B, Real.sin (x' x) * Real.sin (x' y) ∂𝒲 ∂m₂) := by
    refine integral_add ?_ ?_
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (hcos_int_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hb : ‖∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲‖ ≤ 1 :=
        (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x' : StrongDual ℝ B ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [Real.abs_cos_le_one (x' x), Real.abs_cos_le_one (x' y),
            abs_nonneg (Real.cos (x' x)), abs_nonneg (Real.cos (x' y))])).trans_eq (by simp)
      exact hb
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (hsin_int_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      have hb : ‖∫ x' : StrongDual ℝ B, Real.sin (x' x) * Real.sin (x' y) ∂𝒲‖ ≤ 1 :=
        (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x' : StrongDual ℝ B ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [Real.abs_sin_le_one (x' x), Real.abs_sin_le_one (x' y),
            abs_nonneg (Real.sin (x' x)), abs_nonneg (Real.sin (x' y))])).trans_eq (by simp)
      exact hb
  simp_rw [h_inner]
  have h_outer :
      (∫ x : B, (∫ y : B, ∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲 ∂m₂) +
        (∫ y : B, ∫ x' : StrongDual ℝ B, Real.sin (x' x) * Real.sin (x' y) ∂𝒲 ∂m₂) ∂m₁) =
        (∫ x : B, ∫ y : B, ∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲 ∂m₂ ∂m₁) +
        (∫ x : B, ∫ y : B, ∫ x' : StrongDual ℝ B,
          Real.sin (x' x) * Real.sin (x' y) ∂𝒲 ∂m₂ ∂m₁) := by
    refine integral_add ?_ ?_
    · refine Integrable.mono' (integrable_const (m₂.real Set.univ)) ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (continuous_integral_of_bound (α := B) (β := B) (m := m₂)
          (h := fun (x₁ y₁ : B) ↦ ∫ x' : StrongDual ℝ B, Real.cos (x' x₁) * Real.cos (x' y₁) ∂𝒲)
          hcos_int_cont (C := 1) fun x₁ y₁ ↦ by
            rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x' ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [Real.abs_cos_le_one (x' x₁), Real.abs_cos_le_one (x' y₁),
                abs_nonneg (Real.cos (x' x₁)), abs_nonneg (Real.cos (x' y₁))])).trans_eq
              (by simp : 1 * 𝒲.real Set.univ = 1)).aestronglyMeasurable
      · have hb : ‖∫ y : B, ∫ x' : StrongDual ℝ B, Real.cos (x' x) * Real.cos (x' y) ∂𝒲 ∂m₂‖ ≤
            m₂.real Set.univ :=
          (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y : B ↦
            (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x' : StrongDual ℝ B ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [Real.abs_cos_le_one (x' x), Real.abs_cos_le_one (x' y),
                abs_nonneg (Real.cos (x' x)), abs_nonneg (Real.cos (x' y))])).trans_eq
              (by simp : 1 * 𝒲.real Set.univ = 1))).trans_eq (one_mul (m₂.real Set.univ))
        exact hb
    · refine Integrable.mono' (integrable_const (m₂.real Set.univ)) ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (continuous_integral_of_bound (α := B) (β := B) (m := m₂)
          (h := fun (x₁ y₁ : B) ↦ ∫ x' : StrongDual ℝ B, Real.sin (x' x₁) * Real.sin (x' y₁) ∂𝒲)
          hsin_int_cont (C := 1) fun x₁ y₁ ↦ by
            rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x' ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [Real.abs_sin_le_one (x' x₁), Real.abs_sin_le_one (x' y₁),
                abs_nonneg (Real.sin (x' x₁)), abs_nonneg (Real.sin (x' y₁))])).trans_eq
              (by simp : 1 * 𝒲.real Set.univ = 1)).aestronglyMeasurable
      · have hb : ‖∫ y : B, ∫ x' : StrongDual ℝ B, Real.sin (x' x) * Real.sin (x' y) ∂𝒲 ∂m₂‖ ≤
            m₂.real Set.univ :=
          (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y : B ↦
            (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x' : StrongDual ℝ B ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              nlinarith [Real.abs_sin_le_one (x' x), Real.abs_sin_le_one (x' y),
                abs_nonneg (Real.sin (x' x)), abs_nonneg (Real.sin (x' y))])).trans_eq
              (by simp : 1 * 𝒲.real Set.univ = 1))).trans_eq (one_mul (m₂.real Set.univ))
        exact hb
  have hswap_trig (trig : ℝ → ℝ) (htrig_cont : Continuous trig) (htrig_bd : ∀ t, |trig t| ≤ 1) :
      (∫ x : B, ∫ y : B, ∫ x' : StrongDual ℝ B, trig (x' x) * trig (x' y) ∂𝒲 ∂m₂ ∂m₁) =
        ∫ x' : StrongDual ℝ B, (∫ x : B, trig (x' x) ∂m₁) * (∫ y : B, trig (x' y) ∂m₂) ∂𝒲 := by
    have htrig_pair :
        Continuous (Function.uncurry fun (x' : StrongDual ℝ B) (x : B) ↦ trig (x' x)) :=
      htrig_cont.comp isBoundedBilinearMap_apply.continuous
    have h1 : ∀ x : B, (∫ y : B, ∫ x' : StrongDual ℝ B, trig (x' x) * trig (x' y) ∂𝒲 ∂m₂) =
        ∫ x' : StrongDual ℝ B, trig (x' x) * (∫ y : B, trig (x' y) ∂m₂) ∂𝒲 := by
      intro x
      have hmul : ∀ y : B, ∀ x' : StrongDual ℝ B,
          trig (x' x) * trig (x' y) = trig (x' y) * trig (x' x) := fun _ _ ↦ mul_comm _ _
      simp_rw [hmul]
      rw [fubini_radon_product hm₂ h𝒲.innerRegular htrig_pair (fun _ _ ↦ htrig_bd _)
        (by fun_prop : Continuous fun x' : StrongDual ℝ B ↦ trig (x' x)) zero_le_one
        (fun _ ↦ htrig_bd _)]
      refine integral_congr_ae (ae_of_all _ fun x' ↦ mul_comm _ _)
    simp_rw [h1]
    exact fubini_radon_product (m := m₁) hm₁ h𝒲.innerRegular htrig_pair (fun _ _ ↦ htrig_bd _)
      (continuous_integral_of_bound (m := m₂) htrig_pair (C := 1)
        fun _ _ ↦ by rw [Real.norm_eq_abs]; exact htrig_bd _)
      ENNReal.toReal_nonneg fun x' ↦ by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact htrig_bd _)).trans_eq (one_mul _)
  have hint_W_trig (trig : ℝ → ℝ) (htrig_cont : Continuous trig) (htrig_bd : ∀ t, |trig t| ≤ 1) :
      Integrable (fun x' : StrongDual ℝ B ↦
        (∫ x : B, trig (x' x) ∂m₁) * (∫ y : B, trig (x' y) ∂m₂)) 𝒲 := by
    have htrig_pair :
        Continuous (Function.uncurry fun (x' : StrongDual ℝ B) (x : B) ↦ trig (x' x)) :=
      htrig_cont.comp isBoundedBilinearMap_apply.continuous
    refine Integrable.of_bound
      (((continuous_integral_of_bound htrig_pair (C := 1)
          fun _ _ ↦ by rw [Real.norm_eq_abs]; exact htrig_bd _).mul
        (continuous_integral_of_bound htrig_pair (C := 1)
          fun _ _ ↦ by rw [Real.norm_eq_abs]; exact htrig_bd _)).aestronglyMeasurable)
      (m₁.real Set.univ * m₂.real Set.univ) (ae_of_all _ fun x' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |∫ x : B, trig (x' x) ∂m₁| ≤ m₁.real Set.univ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := 1)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact htrig_bd _)).trans_eq (one_mul _)
    have h2 : |∫ y : B, trig (x' y) ∂m₂| ≤ m₂.real Set.univ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := 1)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact htrig_bd _)).trans_eq (one_mul _)
    nlinarith [abs_nonneg (∫ x : B, trig (x' x) ∂m₁), abs_nonneg (∫ y : B, trig (x' y) ∂m₂)]
  rw [h_outer, hswap_trig Real.cos Real.continuous_cos Real.abs_cos_le_one,
    hswap_trig Real.sin Real.continuous_sin Real.abs_sin_le_one]
  exact (integral_add (hint_W_trig Real.cos Real.continuous_cos Real.abs_cos_le_one)
    (hint_W_trig Real.sin Real.continuous_sin Real.abs_sin_le_one)).symm

private lemma banachGaussianKernel_signedDoubleIntegral_eq
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲)
    {μ : SignedMeasure B} (hμ_radon : IsRadonSignedMeasure μ) :
    signedDoubleIntegral μ (banachGaussianKernel A) =
      ∫ x' : StrongDual ℝ B,
        (((∫ x : B, Real.cos (x' x) ∂posPart μ) - ∫ x : B, Real.cos (x' x) ∂negPart μ) ^ 2 +
         ((∫ x : B, Real.sin (x' x) ∂posPart μ) - ∫ x : B, Real.sin (x' x) ∂negPart μ) ^ 2) ∂𝒲 := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  let P : Measure B := posPart μ
  let Q : Measure B := negPart μ
  have hcos_cont := continuous_uncurry_cos_eval (B := B)
  have hsin_cont := continuous_uncurry_sin_eval (B := B)
  have hk_cont : Continuous (Function.uncurry (banachGaussianKernel A)) := by
    unfold banachGaussianKernel Function.uncurry
    fun_prop
  have hk_bd (x y : B) : ‖banachGaussianKernel A x y‖ ≤ 1 := by
    dsimp only [banachGaussianKernel]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [banach_quadForm_nonneg h𝒲 (x - y)])
  have hint_inner (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun x : B ↦ ∫ y : B, banachGaussianKernel A x y ∂m₂) m₁ := by
    refine Integrable.of_bound ?_ (m₂.real Set.univ) (ae_of_all _ fun x ↦ ?_)
    · exact (continuous_integral_of_bound hk_cont (C := 1) hk_bd).aestronglyMeasurable
    · exact (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun y ↦ hk_bd x y)).trans_eq
        (one_mul _)
  let f_pair (m₁ m₂ : Measure B) : StrongDual ℝ B → ℝ := fun x' ↦
    (∫ x : B, Real.cos (x' x) ∂m₁) * (∫ y : B, Real.cos (x' y) ∂m₂) +
    (∫ x : B, Real.sin (x' x) ∂m₁) * (∫ y : B, Real.sin (x' y) ∂m₂)
  have hint_W_pair (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (f_pair m₁ m₂) 𝒲 := by
    refine Integrable.of_bound ?_ (2 * (m₁.real Set.univ * m₂.real Set.univ))
      (ae_of_all _ fun x' ↦ ?_)
    · have hc₁ := continuous_integral_of_bound (m := m₁) hcos_cont (C := 1)
        fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have hc₂ := continuous_integral_of_bound (m := m₂) hcos_cont (C := 1)
        fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have hs₁ := continuous_integral_of_bound (m := m₁) hsin_cont (C := 1)
        fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
      have hs₂ := continuous_integral_of_bound (m := m₂) hsin_cont (C := 1)
        fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
      exact ((hc₁.mul hc₂).add (hs₁.mul hs₂)).aestronglyMeasurable
    · dsimp only [f_pair]
      rw [Real.norm_eq_abs]
      have h1 : |∫ x : B, Real.cos (x' x) ∂m₁| ≤ m₁.real Set.univ := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans_eq
            (one_mul _)
      have h2 : |∫ y : B, Real.cos (x' y) ∂m₂| ≤ m₂.real Set.univ := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans_eq
            (one_mul _)
      have h3 : |∫ x : B, Real.sin (x' x) ∂m₁| ≤ m₁.real Set.univ := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).trans_eq
            (one_mul _)
      have h4 : |∫ y : B, Real.sin (x' y) ∂m₂| ≤ m₂.real Set.univ := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).trans_eq
            (one_mul _)
      calc |(∫ x : B, Real.cos (x' x) ∂m₁) * (∫ y : B, Real.cos (x' y) ∂m₂) +
            (∫ x : B, Real.sin (x' x) ∂m₁) * (∫ y : B, Real.sin (x' y) ∂m₂)|
        _ ≤ |(∫ x : B, Real.cos (x' x) ∂m₁) * (∫ y : B, Real.cos (x' y) ∂m₂)| +
            |(∫ x : B, Real.sin (x' x) ∂m₁) * (∫ y : B, Real.sin (x' y) ∂m₂)| := abs_add_le _ _
        _ = |∫ x : B, Real.cos (x' x) ∂m₁| * |∫ y : B, Real.cos (x' y) ∂m₂| +
            |∫ x : B, Real.sin (x' x) ∂m₁| * |∫ y : B, Real.sin (x' y) ∂m₂| := by
          rw [abs_mul, abs_mul]
        _ ≤ m₁.real Set.univ * m₂.real Set.univ + m₁.real Set.univ * m₂.real Set.univ := by
          gcongr
        _ = 2 * (m₁.real Set.univ * m₂.real Set.univ) := by ring
  simp_rw [signedDoubleIntegral_def, signedIntegral_def]
  change (∫ x : B, (∫ y : B, banachGaussianKernel A x y ∂P) -
    ∫ y : B, banachGaussianKernel A x y ∂Q ∂P) -
    (∫ x : B, (∫ y : B, banachGaussianKernel A x y ∂P) -
      ∫ y : B, banachGaussianKernel A x y ∂Q ∂Q) = _
  rw [integral_sub (hint_inner P P) (hint_inner P Q),
    integral_sub (hint_inner Q P) (hint_inner Q Q),
    banachGaussianKernel_doubleIntegral_eq h𝒲 hμ_radon.1 hμ_radon.1,
    banachGaussianKernel_doubleIntegral_eq h𝒲 hμ_radon.1 hμ_radon.2,
    banachGaussianKernel_doubleIntegral_eq h𝒲 hμ_radon.2 hμ_radon.1,
    banachGaussianKernel_doubleIntegral_eq h𝒲 hμ_radon.2 hμ_radon.2]
  rw [← integral_sub (hint_W_pair P P) (hint_W_pair P Q),
    ← integral_sub (hint_W_pair Q P) (hint_W_pair Q Q),
    ← integral_sub (f := fun x' ↦ f_pair P P x' - f_pair P Q x')
      (g := fun x' ↦ f_pair Q P x' - f_pair Q Q x')
      ((hint_W_pair P P).sub (hint_W_pair P Q))
      ((hint_W_pair Q P).sub (hint_W_pair Q Q))]
  refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
  dsimp only [f_pair, P, Q]
  ring

private lemma banachGaussianKernel_ispd_radon
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲)
    {μ : SignedMeasure B} (hμ_radon : IsRadonSignedMeasure μ)
    (hzero : signedDoubleIntegral μ (banachGaussianKernel A) = 0) :
    μ = 0 := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  let P : Measure B := posPart μ
  let Q : Measure B := negPart μ
  have hcos_cont := continuous_uncurry_cos_eval (B := B)
  have hsin_cont := continuous_uncurry_sin_eval (B := B)
  let g : StrongDual ℝ B → ℝ := fun x' ↦
    ((∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q) ^ 2 +
    ((∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q) ^ 2
  have hg_cont : Continuous g := by
    have hP_cos := continuous_integral_of_bound (m := P) hcos_cont (C := 1)
      fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hQ_cos := continuous_integral_of_bound (m := Q) hcos_cont (C := 1)
      fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hP_sin := continuous_integral_of_bound (m := P) hsin_cont (C := 1)
      fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    have hQ_sin := continuous_integral_of_bound (m := Q) hsin_cont (C := 1)
      fun _ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    exact ((hP_cos.sub hQ_cos).pow 2).add ((hP_sin.sub hQ_sin).pow 2)
  have hg_nonneg : ∀ x', 0 ≤ g x' := fun x' ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg_int : Integrable g 𝒲 := by
    let M : ℝ := P.real Set.univ + Q.real Set.univ
    refine Integrable.of_bound hg_cont.aestronglyMeasurable (2 * M ^ 2)
      (ae_of_all _ fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg x')]
    have h1 : |(∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q| ≤ M := by
      calc |(∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q|
        _ ≤ |∫ x : B, Real.cos (x' x) ∂P| + |∫ x : B, Real.cos (x' x) ∂Q| := abs_sub _ _
        _ ≤ P.real Set.univ + Q.real Set.univ := by
          gcongr
          · rw [← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans_eq
                (by simp)
          · rw [← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans_eq
                (by simp)
    have h2 : |(∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q| ≤ M := by
      calc |(∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q|
        _ ≤ |∫ x : B, Real.sin (x' x) ∂P| + |∫ x : B, Real.sin (x' x) ∂Q| := abs_sub _ _
        _ ≤ P.real Set.univ + Q.real Set.univ := by
          gcongr
          · rw [← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).trans_eq
                (by simp)
          · rw [← Real.norm_eq_abs]
            exact (norm_integral_le_of_norm_le_const (C := 1)
              (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).trans_eq
                (by simp)
    dsimp only [g]
    nlinarith [sq_abs ((∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q),
      sq_abs ((∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q),
      abs_nonneg ((∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q),
      abs_nonneg ((∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q)]
  have hg_int_zero : ∫ x' : StrongDual ℝ B, g x' ∂𝒲 = 0 := by
    rw [← banachGaussianKernel_signedDoubleIntegral_eq h𝒲 hμ_radon, hzero]
  have hg_all_zero : ∀ x' : StrongDual ℝ B, g x' = 0 :=
    eq_zero_of_continuous_nonneg_integral_eq_zero
      (fun U hU hUne ↦ h𝒲.fullSupport hU hUne) hg_cont hg_nonneg hg_int hg_int_zero
  have hchar_eq : charFunDual P = charFunDual Q := by
    ext x'
    have hx'0 := hg_all_zero x'
    dsimp only [g] at hx'0
    have hcos_eq : (∫ x : B, Real.cos (x' x) ∂P) = ∫ x : B, Real.cos (x' x) ∂Q := by
      nlinarith [sq_nonneg ((∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q),
        sq_nonneg ((∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q)]
    have hsin_eq : (∫ x : B, Real.sin (x' x) ∂P) = ∫ x : B, Real.sin (x' x) ∂Q := by
      nlinarith [sq_nonneg ((∫ x : B, Real.cos (x' x) ∂P) - ∫ x : B, Real.cos (x' x) ∂Q),
        sq_nonneg ((∫ x : B, Real.sin (x' x) ∂P) - ∫ x : B, Real.sin (x' x) ∂Q)]
    have hcf (m : Measure B) [IsFiniteMeasure m] :
        charFunDual m x' =
          ((∫ x : B, Real.cos (x' x) ∂m : ℝ) : ℂ) +
          ((∫ x : B, Real.sin (x' x) ∂m : ℝ) : ℂ) * Complex.I := by
      rw [charFunDual_apply]
      have hint_cos : Integrable (fun x : B ↦ Real.cos (x' x)) m := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (hcos_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hint_sin : Integrable (fun x : B ↦ Real.sin (x' x)) m := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (hsin_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      have heq : (fun x : B ↦ Complex.exp ((x' x : ℝ) * Complex.I)) =
          fun x : B ↦ ((Real.cos (x' x) : ℝ) : ℂ) + ((Real.sin (x' x) : ℝ) : ℂ) * Complex.I := by
        ext x
        rw [Complex.exp_ofReal_mul_I]
      rw [heq, integral_add (hint_cos.ofReal) (hint_sin.ofReal.mul_const _),
        integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    rw [hcf P, hcf Q, hcos_eq, hsin_eq]
  have hPQ : P = Q := ext_of_charFunDual_of_innerRegular hμ_radon.1 hμ_radon.2 hchar_eq
  exact (eq_zero_iff_posPart_eq_negPart μ).mpr hPQ

/-- **Theorem 4.1**: Let $B$ be a Banach space,
$A \in L(B'', B')$ an operator inducing a non-degenerate centered Radon Gaussian measure
$\mathcal{W}$ on $B'$ with covariance $A$, and $\varphi \in \Phi_\infty^+$. Then
$k(x, y) := \varphi(\langle A(x - y), x - y \rangle)$ is integrally strictly positive definite with
respect to the space $\mathcal{M}^*(B)$ of finite signed Radon measures on $B$. -/
theorem banachCovarianceKernel_isIntegrallyStrictlyPosDef
    [MeasurableSpace (StrongDual ℝ B)] [BorelSpace (StrongDual ℝ B)]
    {A : StrongDual ℝ (StrongDual ℝ B) →L[ℝ] StrongDual ℝ B}
    {𝒲 : Measure (StrongDual ℝ B)} (h𝒲 : IsNondegCenteredRadonGaussian A 𝒲)
    {φ : ℝ → ℝ} (hφ : IsStrictLaplaceKernelProfile φ) :
    IsIntegrallyStrictlyPosDef (banachCovarianceKernel A φ) {μ | IsRadonSignedMeasure μ} := by
  have : IsProbabilityMeasure 𝒲 := h𝒲.isProbability
  obtain ⟨ν, hfin, hne, heq⟩ := hφ
  have hpos_Ioi : 0 < ν (Set.Ioi 0) := pos_iff_ne_zero.mpr hne
  let q : B → B → ℝ := fun x y ↦ (A (NormedSpace.inclusionInDoubleDual ℝ B (x - y))) (x - y)
  let kθ : ℝ≥0 → B → B → ℝ := fun θ x y ↦ Real.exp (-(q x y * (θ : ℝ)))
  have hkθ_le_one (θ : ℝ≥0) (x y : B) : |kθ θ x y| ≤ 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [banach_quadForm_nonneg h𝒲 (x - y), θ.coe_nonneg])
  have hint_kθ_inner (θ : ℝ≥0) (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Integrable (fun x : B ↦ ∫ y : B, kθ θ x y ∂m₂) m₁ := by
    refine Integrable.of_bound ?_ (m₂.real Set.univ) (ae_of_all _ fun x ↦ ?_)
    · exact (continuous_integral_of_bound (m := m₂)
        (by fun_prop : Continuous fun p : B × B ↦ Real.exp (-(q p.1 p.2 * (θ : ℝ))))
        (C := 1) fun x y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one θ x y).aestronglyMeasurable
    · exact (norm_integral_le_of_norm_le_const (C := 1)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one θ x y)).trans_eq (by simp)
  have hcont_pair (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
      Continuous (fun θ : ℝ≥0 ↦ ∫ x : B, ∫ y : B, kθ θ x y ∂m₂ ∂m₁) := by
    have hcont_y (x : B) : Continuous (fun θ : ℝ≥0 ↦ ∫ y : B, kθ θ x y ∂m₂) :=
      continuous_integral_of_bound (α := ℝ≥0) (β := B) (m := m₂)
        (by fun_prop : Continuous fun p : ℝ≥0 × B ↦ Real.exp (-(q x p.2 * (p.1 : ℝ))))
        (C := 1) fun θ y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one θ x y
    refine continuous_iff_seqContinuous.mpr fun u θ hu ↦ ?_
    exact tendsto_integral_of_dominated_convergence (fun _ : B ↦ m₂.real Set.univ)
      (fun n ↦ (hint_kθ_inner (u n) m₁ m₂).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦
        (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one (u n) x y)).trans_eq
          (one_mul _))
      (ae_of_all _ fun x ↦ (hcont_y x).continuousAt.tendsto.comp hu)
  have h𝒲_θ (θ : ℝ≥0) (hθ : 0 < θ) :
      IsNondegCenteredRadonGaussian ((2 * (θ : ℝ)) • A)
        (𝒲.map (Real.sqrt (2 * (θ : ℝ)) • ContinuousLinearMap.id ℝ (StrongDual ℝ B))) := by
    let s : ℝ := Real.sqrt (2 * (θ : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 2 * (θ : ℝ) := Real.sq_sqrt (by positivity)
    let scale : StrongDual ℝ B →L[ℝ] StrongDual ℝ B :=
      s • ContinuousLinearMap.id ℝ (StrongDual ℝ B)
    have : 𝒲.InnerRegular := h𝒲.innerRegular
    exact
      { isProbability :=
          ⟨by rw [Measure.map_apply scale.measurable MeasurableSet.univ, Set.preimage_univ,
                measure_univ]⟩
        innerRegular := Measure.InnerRegular.map_of_continuous scale.continuous
        charFunDual_eq := fun x'' ↦ by
          rw [charFunDual_map scale x'']
          have hcomp : x''.comp scale = s • x'' := by
            ext u
            simp [scale, smul_eq_mul]
          rw [hcomp, h𝒲.charFunDual_eq (s • x'')]
          congr 1
          simp only [smul_apply, map_smul, smul_eq_mul, Complex.ofReal_mul]
          have hs_sqC : ((s : ℂ) ^ 2) = 2 * ((θ : ℝ) : ℂ) := by exact_mod_cast hs_sq
          calc -(((s : ℂ) * ((s : ℂ) * ((x'' (A x'') : ℝ) : ℂ)))) / 2
            _ = -((s : ℂ) ^ 2 * ((x'' (A x'') : ℝ) : ℂ) / 2) := by ring
            _ = -(2 * ((θ : ℝ) : ℂ) * ((x'' (A x'') : ℝ) : ℂ) / 2) := by rw [hs_sqC]
            _ = -(((2 * (θ : ℝ)) : ℂ) * ((x'' (A x'') : ℝ) : ℂ)) / 2 := by ring
        nondeg := fun x'' hx'' ↦ by
          simp only [smul_apply, map_smul, smul_eq_mul]
          exact mul_pos (by positivity) (h𝒲.nondeg x'' hx'') }
  have hkθ_eq (θ : ℝ≥0) : kθ θ = banachGaussianKernel ((2 * (θ : ℝ)) • A) := by
    ext x y
    unfold kθ banachGaussianKernel
    simp only [smul_apply]
    congr 1
    dsimp only [q]
    ring
  intro μ hμ_radon hμ_ne
  let P : Measure B := posPart μ
  let Q : Measure B := negPart μ
  have h_double_rew : signedDoubleIntegral μ (banachCovarianceKernel A φ) =
      ∫ θ : ℝ≥0, signedDoubleIntegral μ (kθ θ) ∂ν := by
    have hk_eq : ∀ x y : B, banachCovarianceKernel A φ x y = ∫ θ : ℝ≥0, kθ θ x y ∂ν := by
      intro x y
      dsimp only [banachCovarianceKernel, kθ]
      rw [heq (q x y) (banach_quadForm_nonneg h𝒲 (x - y)), TauCeti.laplaceTransform_apply]
    have h_inner_swap (m : Measure B) [IsFiniteMeasure m] (x : B) :
        (∫ y : B, ∫ θ : ℝ≥0, kθ θ x y ∂ν ∂m) = ∫ θ : ℝ≥0, ∫ y : B, kθ θ x y ∂m ∂ν := by
      have hint_prod :
          Integrable (Function.uncurry fun (y : B) (θ : ℝ≥0) ↦ kθ θ x y) (m.prod ν) := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p ↦ ?_)
        · exact (by fun_prop : Continuous fun p : B × ℝ≥0 ↦
            Real.exp (-(q x p.1 * (p.2 : ℝ)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs]; exact hkθ_le_one p.2 x p.1
      rw [integral_integral_swap hint_prod]
    have h_outer_swap (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        (∫ x : B, ∫ y : B, ∫ θ : ℝ≥0, kθ θ x y ∂ν ∂m₂ ∂m₁) =
          ∫ θ : ℝ≥0, ∫ x : B, ∫ y : B, kθ θ x y ∂m₂ ∂m₁ ∂ν := by
      simp_rw [h_inner_swap m₂]
      have hint_prod : Integrable
          (Function.uncurry fun (x : B) (θ : ℝ≥0) ↦ ∫ y : B, kθ θ x y ∂m₂) (m₁.prod ν) := by
        refine Integrable.of_bound ?_ (m₂.real Set.univ) (ae_of_all _ fun p ↦ ?_)
        · have hcont : Continuous (fun p : B × ℝ≥0 ↦ ∫ y : B, kθ p.2 p.1 y ∂m₂) :=
            continuous_integral_of_bound (α := B × ℝ≥0) (β := B) (m := m₂)
              (h := fun (p : B × ℝ≥0) (y : B) ↦ Real.exp (-(q p.1 y * (p.2 : ℝ))))
              (by fun_prop : Continuous fun q' : (B × ℝ≥0) × B ↦
                Real.exp (-(q q'.1.1 q'.2 * (q'.1.2 : ℝ))))
              (C := 1) fun p y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one p.2 p.1 y
          exact hcont.aestronglyMeasurable
        · exact (norm_integral_le_of_norm_le_const (C := 1)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one p.2 p.1 y)).trans_eq
            (one_mul _)
      rw [integral_integral_swap hint_prod]
    have hint_k_inner (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        Integrable (fun x : B ↦ ∫ y : B, banachCovarianceKernel A φ x y ∂m₂) m₁ := by
      refine Integrable.of_bound ?_ (m₂.real Set.univ * ν.real Set.univ) (ae_of_all _ fun x ↦ ?_)
      · have hcont : Continuous (fun x : B ↦ ∫ y : B, banachCovarianceKernel A φ x y ∂m₂) := by
          refine continuous_integral_of_bound (m := m₂) ?_ (C := ν.real Set.univ) fun x y ↦ ?_
          · unfold banachCovarianceKernel Function.uncurry
            exact (IsLaplaceKernelProfile.continuousOn ⟨ν, hfin, heq⟩).comp_continuous
              (isBoundedBilinearMap_apply.continuous.comp
                ((A.continuous.comp ((NormedSpace.inclusionInDoubleDual ℝ B).continuous.comp
                  (continuous_fst.sub continuous_snd))).prodMk (continuous_fst.sub continuous_snd)))
              fun p ↦ banach_quadForm_nonneg h𝒲 (p.1 - p.2)
          · have h := IsLaplaceKernelProfile.nonneg_and_le_zero ⟨ν, hfin, heq⟩
              (banach_quadForm_nonneg h𝒲 (x - y))
            dsimp only [banachCovarianceKernel]
            rw [Real.norm_of_nonneg h.1]
            have h0 : φ 0 = ν.real Set.univ := by
              rw [heq 0 le_rfl, TauCeti.laplaceTransform_zero]
            linarith
        exact hcont.aestronglyMeasurable
      · have hb : ∀ y : B, ‖banachCovarianceKernel A φ x y‖ ≤ ν.real Set.univ := fun y ↦ by
          have h := IsLaplaceKernelProfile.nonneg_and_le_zero ⟨ν, hfin, heq⟩
            (banach_quadForm_nonneg h𝒲 (x - y))
          dsimp only [banachCovarianceKernel]
          rw [Real.norm_of_nonneg h.1]
          have h0 : φ 0 = ν.real Set.univ := by
            rw [heq 0 le_rfl, TauCeti.laplaceTransform_zero]
          linarith
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans_eq (by ring)
    let g_θ (m₁ m₂ : Measure B) : ℝ≥0 → ℝ := fun θ ↦ ∫ x : B, ∫ y : B, kθ θ x y ∂m₂ ∂m₁
    have hint_θ_pair (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        Integrable (g_θ m₁ m₂) ν := by
      refine Integrable.of_bound ?_ (m₁.real Set.univ * m₂.real Set.univ) (ae_of_all _ fun θ ↦ ?_)
      · exact (hcont_pair m₁ m₂).aestronglyMeasurable
      · dsimp only [g_θ]
        exact (norm_integral_le_of_norm_le_const (C := m₂.real Set.univ) (ae_of_all _ fun x ↦
          (norm_integral_le_of_norm_le_const (C := 1)
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one θ x y)).trans_eq
            (one_mul _))).trans_eq (by ring)
    simp_rw [signedDoubleIntegral_def, signedIntegral_def]
    change (∫ x : B, (∫ y : B, banachCovarianceKernel A φ x y ∂P) -
      ∫ y : B, banachCovarianceKernel A φ x y ∂Q ∂P) -
      (∫ x : B, (∫ y : B, banachCovarianceKernel A φ x y ∂P) -
        ∫ y : B, banachCovarianceKernel A φ x y ∂Q ∂Q) =
      ∫ θ : ℝ≥0, ((∫ x : B, (∫ y : B, kθ θ x y ∂P) - ∫ y : B, kθ θ x y ∂Q ∂P) -
        (∫ x : B, (∫ y : B, kθ θ x y ∂P) - ∫ y : B, kθ θ x y ∂Q ∂Q)) ∂ν
    rw [integral_sub (hint_k_inner P P) (hint_k_inner P Q),
      integral_sub (hint_k_inner Q P) (hint_k_inner Q Q)]
    simp_rw [hk_eq, h_outer_swap]
    rw [← integral_sub (hint_θ_pair P P) (hint_θ_pair P Q),
      ← integral_sub (hint_θ_pair Q P) (hint_θ_pair Q Q),
      ← integral_sub (f := fun θ ↦ g_θ P P θ - g_θ P Q θ)
        (g := fun θ ↦ g_θ Q P θ - g_θ Q Q θ)
        ((hint_θ_pair P P).sub (hint_θ_pair P Q))
        ((hint_θ_pair Q P).sub (hint_θ_pair Q Q))]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [g_θ]
    rw [integral_sub (hint_kθ_inner θ P P) (hint_kθ_inner θ P Q),
      integral_sub (hint_kθ_inner θ Q P) (hint_kθ_inner θ Q Q)]
  rw [h_double_rew]
  have h_nonneg : ∀ θ : ℝ≥0, 0 ≤ signedDoubleIntegral μ (kθ θ) := by
    intro θ
    rcases eq_or_lt_of_le θ.coe_nonneg with h0 | hpos
    · have hθ0 : θ = 0 := Subtype.ext h0.symm
      subst hθ0
      have hk0 : kθ 0 = fun _ _ ↦ 1 := by ext x y; simp [kθ]
      simp_rw [hk0, signedDoubleIntegral_def, signedIntegral_def]
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real]
      have hsq : 0 ≤ ((posPart μ).real Set.univ - (negPart μ).real Set.univ) ^ 2 := sq_nonneg _
      unfold Measure.real at hsq
      linarith
    · rw [hkθ_eq θ, banachGaussianKernel_signedDoubleIntegral_eq (h𝒲_θ θ hpos) hμ_radon]
      exact integral_nonneg fun x' ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint_total : Integrable (fun θ : ℝ≥0 ↦ signedDoubleIntegral μ (kθ θ)) ν := by
    refine Integrable.of_bound ?_ (4 * (P.real Set.univ * P.real Set.univ +
      P.real Set.univ * Q.real Set.univ + Q.real Set.univ * P.real Set.univ +
      Q.real Set.univ * Q.real Set.univ)) (ae_of_all _ fun θ ↦ ?_)
    · have hrew_fn : (fun θ : ℝ≥0 ↦ signedDoubleIntegral μ (kθ θ)) = fun θ : ℝ≥0 ↦
          ((∫ x : B, ∫ y : B, kθ θ x y ∂P ∂P) - (∫ x : B, ∫ y : B, kθ θ x y ∂Q ∂P)) -
          ((∫ x : B, ∫ y : B, kθ θ x y ∂P ∂Q) - (∫ x : B, ∫ y : B, kθ θ x y ∂Q ∂Q)) := by
        ext θ
        simp_rw [signedDoubleIntegral_def, signedIntegral_def]
        change (∫ x : B, (∫ y : B, kθ θ x y ∂P) - ∫ y : B, kθ θ x y ∂Q ∂P) -
          (∫ x : B, (∫ y : B, kθ θ x y ∂P) - ∫ y : B, kθ θ x y ∂Q ∂Q) = _
        rw [integral_sub (hint_kθ_inner θ P P) (hint_kθ_inner θ P Q),
          integral_sub (hint_kθ_inner θ Q P) (hint_kθ_inner θ Q Q)]
      rw [hrew_fn]
      exact (((hcont_pair P P).sub (hcont_pair P Q)).sub
        ((hcont_pair Q P).sub (hcont_pair Q Q))).aestronglyMeasurable
    rw [Real.norm_of_nonneg (h_nonneg θ)]
    have hbd_pair (m₁ m₂ : Measure B) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] :
        |∫ x : B, ∫ y : B, kθ θ x y ∂m₂ ∂m₁| ≤ m₁.real Set.univ * m₂.real Set.univ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := m₂.real Set.univ) (ae_of_all _ fun x ↦
        (norm_integral_le_of_norm_le_const (C := 1)
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hkθ_le_one θ x y)).trans_eq
          (one_mul _))).trans_eq (by ring)
    simp_rw [signedDoubleIntegral_def, signedIntegral_def]
    change (∫ x : B, (∫ y : B, kθ θ x y ∂P) - ∫ y : B, kθ θ x y ∂Q ∂P) -
      (∫ x : B, (∫ y : B, kθ θ x y ∂P) - ∫ y : B, kθ θ x y ∂Q ∂Q) ≤ _
    rw [integral_sub (hint_kθ_inner θ P P) (hint_kθ_inner θ P Q),
      integral_sub (hint_kθ_inner θ Q P) (hint_kθ_inner θ Q Q)]
    have h1 := (le_abs_self _).trans (hbd_pair P P)
    have h2 := (neg_le_abs _).trans (hbd_pair P Q)
    have h3 := (neg_le_abs _).trans (hbd_pair Q P)
    have h4 := (le_abs_self _).trans (hbd_pair Q Q)
    have hnn1 : 0 ≤ P.real Set.univ * P.real Set.univ := by positivity
    have hnn2 : 0 ≤ P.real Set.univ * Q.real Set.univ := by positivity
    have hnn3 : 0 ≤ Q.real Set.univ * P.real Set.univ := by positivity
    have hnn4 : 0 ≤ Q.real Set.univ * Q.real Set.univ := by positivity
    linarith
  have h_le : (∫ θ in Set.Ioi (0 : ℝ≥0), signedDoubleIntegral μ (kθ θ) ∂ν) ≤
      ∫ θ : ℝ≥0, signedDoubleIntegral μ (kθ θ) ∂ν :=
    setIntegral_le_integral hint_total (ae_of_all _ h_nonneg)
  have h_set_pos : 0 < ∫ θ in Set.Ioi (0 : ℝ≥0), signedDoubleIntegral μ (kθ θ) ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ h_nonneg) hint_total.integrableOn]
    have hsub : Set.Ioi (0 : ℝ≥0) ⊆
        Function.support (fun θ : ℝ≥0 ↦ signedDoubleIntegral μ (kθ θ)) ∩ Set.Ioi 0 := by
      intro θ hθ
      refine ⟨ne_of_gt ?_, hθ⟩
      by_contra! hle0
      have h0 : signedDoubleIntegral μ (kθ θ) = 0 := le_antisymm hle0 (h_nonneg θ)
      rw [hkθ_eq θ] at h0
      exact hμ_ne (banachGaussianKernel_ispd_radon (h𝒲_θ θ hθ) hμ_radon h0)
    exact lt_of_lt_of_le hpos_Ioi (measure_mono hsub)
  exact lt_of_lt_of_le h_set_pos h_le

end BanachGaussian

end Papers.arxiv_2206_07588
