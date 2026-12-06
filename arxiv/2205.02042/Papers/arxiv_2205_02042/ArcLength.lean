module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.PredictorDirection
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Global Unit-Speed Arc-Length Parameterization on 1-Manifolds Embedded in `StateSpace ι × ℝ`

Constructs a global `C^∞` injective unit-speed integral curve `γ_M : I → M` (for an open
interval `I ⊆ ℝ` containing `0`) on any connected boundaryless `1`-manifold `M` homeomorphic to
`ℝ` and smoothly immersed into `StateSpace ι × ℝ`. Used in `PathClassification.lean` to realize
Remark 3.2 of `arXiv:2205.02042` as a true global Euclidean arc-length
parameterization covering all of `regularHomotopyComponent` and `homotopyCurve`.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

private def arcCoordX {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
      (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ))

private def arcCoordW {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ)))

private def arcCoordZ₁ {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
        ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
          (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ))))

private def arcCoordZ₂ {ι : Type*} (i : ι) : StateSpace ι × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).comp
        ((ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))).comp
          (ContinuousLinearMap.fst ℝ (StateSpace ι) ℝ))))

private def arcCoordMu {ι : Type*} : StateSpace ι × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (StateSpace ι) ℝ

private noncomputable def stateMuNormSq {ι : Type*} [Fintype ι]
    (u : StateSpace ι × ℝ) : ℝ :=
  ∑ z : (Fin 4 × ι) ⊕ Unit, (packStateMu u.1 u.2 z) ^ 2

private noncomputable def stateMuNorm {ι : Type*} [Fintype ι]
    (u : StateSpace ι × ℝ) : ℝ :=
  Real.sqrt (stateMuNormSq u)

private lemma stateMuNormSq_nonneg {ι : Type*} [Fintype ι] (u : StateSpace ι × ℝ) :
    0 ≤ stateMuNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma stateMuNormSq_pos {ι : Type*} [Fintype ι] {u : StateSpace ι × ℝ}
    (hu : u ≠ 0) : 0 < stateMuNormSq u := by
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ?_
  by_contra h
  push Not at h
  apply hu
  have hpack : packStateMu u.1 u.2 = 0 := funext fun z ↦
    sq_eq_zero_iff.mp (le_antisymm (h z (Finset.mem_univ z)) (sq_nonneg _))
  have hpack0 : packStateMu (0 : StateSpace ι) (0 : ℝ) = 0 := by
    ext z
    rcases z with ⟨a, i⟩ | ⟨⟩
    · rw [packStateMu_inl]; fin_cases a <;> rfl
    · rw [packStateMu_inr]; rfl
  have h0 := congrArg unpackStateMu (hpack.trans hpack0.symm)
  rw [unpackStateMu_packStateMu, unpackStateMu_packStateMu] at h0
  exact Prod.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0)

private lemma stateMuNorm_pos {ι : Type*} [Fintype ι] {u : StateSpace ι × ℝ}
    (hu : u ≠ 0) : 0 < stateMuNorm u :=
  Real.sqrt_pos.mpr (stateMuNormSq_pos hu)

private lemma stateMuNormSq_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : StateSpace ι × ℝ) :
    stateMuNormSq (c • u) = c ^ 2 * stateMuNormSq u := by
  dsimp [stateMuNormSq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases z with ⟨a, i⟩ | ⟨⟩
  · rw [packStateMu_inl, packStateMu_inl]
    fin_cases a <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> ring
  · rw [packStateMu_inr, packStateMu_inr]; ring

private lemma stateMuNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : StateSpace ι × ℝ) :
    stateMuNorm (c • u) = |c| * stateMuNorm u := by
  dsimp [stateMuNorm]
  rw [stateMuNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma stateMuNormSq_unit_div {ι : Type*} [Fintype ι] {s : ℝ} (hs : s ^ 2 = 1)
    {u : StateSpace ι × ℝ} (hu : u ≠ 0) :
    stateMuNormSq ((s / stateMuNorm u) • u) = 1 := by
  rw [stateMuNormSq_smul, div_pow, hs, one_div]
  have hsq : stateMuNorm u ^ 2 = stateMuNormSq u := Real.sq_sqrt (stateMuNormSq_nonneg u)
  rw [hsq, inv_mul_cancel₀ (stateMuNormSq_pos hu).ne']

private lemma contDiff_packStateMu_coord {ι : Type*} [Fintype ι]
    (z : (Fin 4 × ι) ⊕ Unit) :
    ContDiff ℝ ∞ (fun u : StateSpace ι × ℝ ↦ packStateMu u.1 u.2 z) := by
  rcases z with ⟨a, i⟩ | ⟨⟩
  · have h_eq : (fun u : StateSpace ι × ℝ ↦ packStateMu u.1 u.2 (Sum.inl (a, i))) =
        match a with
        | 0 => arcCoordX i
        | 1 => arcCoordW i
        | 2 => arcCoordZ₁ i
        | 3 => arcCoordZ₂ i := by
      ext u; rw [packStateMu_inl]; fin_cases a <;> rfl
    rw [h_eq]
    fin_cases a
    · exact (arcCoordX i).contDiff
    · exact (arcCoordW i).contDiff
    · exact (arcCoordZ₁ i).contDiff
    · exact (arcCoordZ₂ i).contDiff
  · have h_eq : (fun u : StateSpace ι × ℝ ↦ packStateMu u.1 u.2 (Sum.inr ())) = arcCoordMu := by
      ext u; rw [packStateMu_inr]; rfl
    rw [h_eq]
    exact contDiff_snd

private lemma contDiff_stateMuNormSq {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (stateMuNormSq (ι := ι)) :=
  ContDiff.sum fun z _ ↦ (contDiff_packStateMu_coord z).pow 2

private lemma fin1_eq_smul_one (w : Fin 1 → ℝ) :
    w = (w 0) • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  ext i
  simp [Fin.eq_zero i]

private lemma fin1_norm_unitOne : ‖(fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
  simp

private lemma strictMonoOn_of_locally_strictMonoOn {I : Set ℝ} (_hIo : IsOpen I)
    (hIc : I.OrdConnected) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hloc : ∀ s ∈ I, ∃ r > 0, Set.Ioo (s - r) (s + r) ⊆ I ∧
      StrictMonoOn f (Set.Ioo (s - r) (s + r))) :
    StrictMonoOn f I := by
  intro a ha b hb hab
  have hIcc : Set.Icc a b ⊆ I := hIc.out ha hb
  let S : Set ℝ := {x ∈ Set.Icc a b | StrictMonoOn f (Set.Icc a x)}
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, fun x hx y hy hxy ↦ by
    have : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
    exact absurd this hxy.ne⟩
  have hSbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  let c : ℝ := sSup S
  have hca : a ≤ c := le_csSup hSbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ hx ↦ hx.1.2
  have hcI : c ∈ I := hIcc ⟨hca, hcb⟩
  have hc_mono : StrictMonoOn f (Set.Icc a c) := by
    intro x hx y hy hxy
    rcases lt_or_eq_of_le hy.2 with hyc | rfl
    · obtain ⟨z, hzS, hyz⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hyc
      exact hzS.2 ⟨hx.1, hxy.le.trans hyz.le⟩ ⟨hy.1, hyz.le⟩ hxy
    · by_cases hcS : c ∈ S
      · exact hcS.2 hx hy hxy
      · rcases hloc c hcI with ⟨r, hr_pos, _, hr_mono⟩
        have hlt_c : max x (c - r / 2) < c := max_lt hxy (by linarith)
        obtain ⟨w₁, hw₁S, hlt_w₁⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hlt_c
        have hw₁_lt_c : w₁ < c :=
          lt_of_le_of_ne (le_csSup hSbdd hw₁S) (fun h ↦ hcS (h ▸ hw₁S))
        obtain ⟨w₂, hw₂S, hlt_w₂⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ hw₁_lt_c
        have hw₂_lt_c : w₂ < c :=
          lt_of_le_of_ne (le_csSup hSbdd hw₂S) (fun h ↦ hcS (h ▸ hw₂S))
        have hx_lt_w₁ : x < w₁ := lt_of_le_of_lt (le_max_left _ _) hlt_w₁
        have hfx_fw₁ : f x < f w₁ :=
          hw₁S.2 ⟨hx.1, hx_lt_w₁.le⟩ ⟨hw₁S.1.1, le_rfl⟩ hx_lt_w₁
        have hfw₁_fw₂ : f w₁ < f w₂ :=
          hw₂S.2 ⟨hw₁S.1.1, hlt_w₂.le⟩ ⟨hw₂S.1.1, le_rfl⟩ hlt_w₂
        have hw₂_mem_r : w₂ ∈ Set.Ioo (c - r) (c + r) :=
          ⟨by linarith [le_max_right x (c - r / 2), hlt_w₁, hlt_w₂], by linarith⟩
        have hfw₂_fc : f w₂ ≤ f c := by
          have hf_lim : Tendsto f (𝓝[Set.Ioo w₂ c] c) (𝓝 (f c)) :=
            (hf c hcI).tendsto.mono_left
              (nhdsWithin_mono c fun z hz ↦ hIcc ⟨hw₂S.1.1.trans hz.1.le, hz.2.le.trans hcb⟩)
          have hf_lim' : Tendsto f (𝓝[<] c) (𝓝 (f c)) :=
            hf_lim.mono_left
              (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hw₂_lt_c)))
          refine ge_of_tendsto hf_lim' ?_
          filter_upwards [Ioo_mem_nhdsLT hw₂_lt_c] with z hz
          have hz_r : z ∈ Set.Ioo (c - r) (c + r) :=
            ⟨by linarith [hw₂_mem_r.1, hz.1], by linarith [hz.2]⟩
          exact (hr_mono hw₂_mem_r hz_r hz.1).le
        exact lt_of_lt_of_le (hfx_fw₁.trans hfw₁_fw₂) hfw₂_fc
  by_contra hnot
  have hcb_lt : c < b := by
    rcases eq_or_lt_of_le hcb with hcb_eq | h
    · rw [hcb_eq] at hc_mono
      exact False.elim (hnot (hc_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab))
    · exact h
  rcases hloc c hcI with ⟨r, hr_pos, _, hr_mono⟩
  let c' : ℝ := min b (c + r / 2)
  have hcc' : c < c' := lt_min hcb_lt (by linarith)
  have hc'S : c' ∈ S := by
    refine ⟨⟨hca.trans hcc'.le, min_le_left _ _⟩, fun u hu v hv huv ↦ ?_⟩
    by_cases hvc : v ≤ c
    · exact hc_mono ⟨hu.1, huv.le.trans hvc⟩ ⟨hv.1, hvc⟩ huv
    · push Not at hvc
      have hv_r : v ∈ Set.Ioo (c - r) (c + r) :=
        ⟨by linarith, lt_of_le_of_lt (hv.2.trans (min_le_right _ _)) (by linarith)⟩
      have hc_r : c ∈ Set.Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
      by_cases huc : u ≤ c
      · rcases eq_or_lt_of_le huc with rfl | huc_lt
        · exact hr_mono hc_r hv_r hvc
        · exact (hc_mono ⟨hu.1, huc_lt.le⟩ ⟨hca, le_rfl⟩ huc_lt).trans (hr_mono hc_r hv_r hvc)
      · push Not at huc
        have hu_r : u ∈ Set.Ioo (c - r) (c + r) :=
          ⟨by linarith, lt_trans (lt_of_lt_of_le huv hv.2)
            (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
        exact hr_mono hu_r hv_r huv
  exact absurd (le_csSup hSbdd hc'S) (not_le_of_gt hcc')

/-- Global unit-speed `C^∞` arc-length parameterization of any connected `1`-manifold
homeomorphic to `ℝ` and smoothly immersed into `StateSpace ι × ℝ`. -/
theorem exists_unitSpeed_curve_of_homeomorph_real {ι : Type*} [Fintype ι]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin 1 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ M]
    (φ₀ : M ≃ₜ ℝ) (ι_emb : M → StateSpace ι × ℝ)
    (hι_cmd : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ∞ ι_emb)
    (hmf_inj : ∀ x : M,
      Function.Injective (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_emb x))
    (p₀ : M) :
    ∃ (I : Set ℝ) (γ_M : ℝ → M),
      IsOpen I ∧
      I.OrdConnected ∧
      (0 : ℝ) ∈ I ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ γ_M I ∧
      γ_M 0 = p₀ ∧
      γ_M '' I = Set.univ ∧
      Set.InjOn γ_M I ∧
      (∀ s ∈ I,
        deriv (ι_emb ∘ γ_M) s ∈
          (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, StateSpace ι × ℝ) ι_emb (γ_M s)).range) ∧
      (∀ s ∈ I, ∑ z : (Fin 4 × ι) ⊕ Unit,
        (packStateMu (deriv (ι_emb ∘ γ_M) s).1 (deriv (ι_emb ∘ γ_M) s).2 z) ^ 2 = 1) := by
  classical
  let I₁ := 𝓘(ℝ, Fin 1 → ℝ)
  let I_amb := 𝓘(ℝ, StateSpace ι × ℝ)
  let unitOne : Fin 1 → ℝ := fun _ ↦ 1
  have hunitOne_ne : unitOne ≠ 0 := fun h ↦ by
    have : (1 : ℝ) = 0 := congrFun h 0
    norm_num at this
  let lineCurve (x : M) (t : ℝ) : M :=
    (extChartAt I₁ x).symm (extChartAt I₁ x x + t • unitOne)
  let dirSign (x : M) : ℝ :=
    if ∃ r > 0, StrictMonoOn (fun t : ℝ ↦ φ₀ (lineCurve x t)) (Set.Ioo (-r) r) then 1 else -1
  have hdirSign_sq : ∀ x : M, (dirSign x) ^ 2 = 1 := fun x ↦ by
    dsimp [dirSign]; split_ifs <;> norm_num
  let unitVec (x : M) : TangentSpace I₁ x := unitOne
  let X₀ : (x : M) → TangentSpace I₁ x := fun x ↦
    (dirSign x / stateMuNorm (mfderiv I₁ I_amb ι_emb x (unitVec x))) • unitVec x
  have hX₀_ne_amb : ∀ x : M, mfderiv I₁ I_amb ι_emb x (unitVec x) ≠ 0 := fun x h ↦
    hunitOne_ne (hmf_inj x (h.trans (map_zero _).symm))
  have hX₀_smooth : ContMDiff I₁ I₁.tangent ∞
      (fun x : M ↦ (⟨x, X₀ x⟩ : TangentBundle I₁ M)) := by
    intro x₀
    let e₀ := chartAt (Fin 1 → ℝ) x₀
    let e_triv := trivializationAt (Fin 1 → ℝ) (TangentSpace I₁) x₀
    have hx₀_base : x₀ ∈ e_triv.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source (Fin 1 → ℝ) x₀
    rw [e_triv.contMDiffAt_section_iff hx₀_base]
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_extChartAt_target (I := I₁) x₀).mem_nhds (mem_extChartAt_target (I := I₁) x₀))
    let g₀ : ℝ → ℝ := fun t ↦ φ₀ (lineCurve x₀ t)
    have hg₀_cont : ContinuousOn g₀ (Set.Ioo (-R) R) := by
      refine φ₀.continuous.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
      refine (continuousOn_extChartAt_symm (I := I₁) x₀).comp ?_ (fun t ht ↦ hR_sub ?_)
      · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          fin1_norm_unitOne, mul_one]
        exact abs_lt.mpr ht
    have hg₀_inj : Set.InjOn g₀ (Set.Ioo (-R) R) := by
      intro t₁ ht₁ t₂ ht₂ hgt
      have ht₁_b : extChartAt I₁ x₀ x₀ + t₁ • unitOne ∈ (extChartAt I₁ x₀).target := hR_sub <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          fin1_norm_unitOne, mul_one]
        exact abs_lt.mpr ht₁
      have ht₂_b : extChartAt I₁ x₀ x₀ + t₂ • unitOne ∈ (extChartAt I₁ x₀).target := hR_sub <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          fin1_norm_unitOne, mul_one]
        exact abs_lt.mpr ht₂
      have h1 : lineCurve x₀ t₁ = lineCurve x₀ t₂ := φ₀.injective hgt
      have h2 := congrArg (extChartAt I₁ x₀) h1
      rw [(extChartAt I₁ x₀).right_inv ht₁_b, (extChartAt I₁ x₀).right_inv ht₂_b] at h2
      exact smul_left_injective ℝ hunitOne_ne (add_left_cancel h2)
    have hg₀_mono_or_anti : StrictMonoOn g₀ (Set.Ioo (-R) R) ∨
        StrictAntiOn g₀ (Set.Ioo (-R) R) :=
      hg₀_cont.strictMonoOn_of_injOn_Ioo (by linarith) hg₀_inj
    let σ₀ : ℝ := if StrictMonoOn g₀ (Set.Ioo (-R) R) then 1 else -1
    let F₀ : (Fin 1 → ℝ) → StateSpace ι × ℝ := ι_emb ∘ (extChartAt I₁ x₀).symm
    have hF₀_cdOn : ContDiffOn ℝ ∞ F₀ (extChartAt I₁ x₀).target :=
      contMDiffOn_iff_contDiffOn.mp
        (hι_cmd.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    have hF₀_cdAt : ContDiffAt ℝ ∞ F₀ (extChartAt I₁ x₀ x₀) :=
      hF₀_cdOn.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    let V₀ : M → StateSpace ι × ℝ := fun y ↦ fderiv ℝ F₀ (extChartAt I₁ x₀ y) unitOne
    let rhs : M → (Fin 1 → ℝ) := fun y ↦ (σ₀ / stateMuNorm (V₀ y)) • unitOne
    have hsymm_md : ∀ y : M, ∀ {z : Fin 1 → ℝ}, z ∈ (extChartAt I₁ y).target →
        MDifferentiableAt I₁ I₁ (extChartAt I₁ y).symm z := fun y _ hz ↦
      ((contMDiffOn_extChartAt_symm (n := ∞) y).mdifferentiableOn (by simp)).mdifferentiableAt
        ((isOpen_extChartAt_target y).mem_nhds hz)
    have hV₀_x₀_ne : V₀ x₀ ≠ 0 := by
      let u₀ : TangentSpace I₁ (extChartAt I₁ x₀ x₀) :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I₁ x₀ x₀)).symm unitOne
      let p₁ : M := (extChartAt I₁ x₀).symm (extChartAt I₁ x₀ x₀)
      have hmf_comp0 := mfderiv_comp (extChartAt I₁ x₀ x₀)
        (hι_cmd.mdifferentiable (by simp) p₁) (hsymm_md x₀ (mem_extChartAt_target x₀))
      have hmf : V₀ x₀ = mfderiv I₁ I_amb ι_emb p₁
          (mfderiv I₁ I₁ (extChartAt I₁ x₀).symm (extChartAt I₁ x₀ x₀) u₀) := by
        change fderiv ℝ F₀ (extChartAt I₁ x₀ x₀) u₀ = _
        rw [← TauCeti.mvfderiv_eq_fderiv_apply F₀ (extChartAt I₁ x₀ x₀) u₀,
          mvfderiv_apply_eq_mfderiv_apply F₀ (extChartAt I₁ x₀ x₀) u₀]
        exact congrArg (fun L : TangentSpace I₁ (extChartAt I₁ x₀ x₀) →L[ℝ]
            TangentSpace I_amb (F₀ (extChartAt I₁ x₀ x₀)) ↦ L u₀) hmf_comp0
      rw [hmf]
      intro h0
      have h0' := hmf_inj p₁ (h0.trans (map_zero _).symm)
      have hcomp := mfderiv_comp (extChartAt I₁ x₀ x₀)
        (by rw [(extChartAt I₁ x₀).left_inv (mem_extChartAt_source x₀)]
            exact mdifferentiableAt_extChartAt (mem_chart_source (Fin 1 → ℝ) x₀))
        (hsymm_md x₀ (mem_extChartAt_target x₀))
      have hid : (extChartAt I₁ x₀ ∘ (extChartAt I₁ x₀).symm) =ᶠ[𝓝 (extChartAt I₁ x₀ x₀)] id := by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)]
          with z hz
        exact (extChartAt I₁ x₀).right_inv hz
      have hcomp_ap :
          mvfderiv I₁ (extChartAt I₁ x₀ ∘ (extChartAt I₁ x₀).symm) (extChartAt I₁ x₀ x₀) u₀ =
          mfderiv I₁ I₁ (extChartAt I₁ x₀) p₁
            (mfderiv I₁ I₁ (extChartAt I₁ x₀).symm (extChartAt I₁ x₀ x₀) u₀) := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact congrArg (fun L : TangentSpace I₁ (extChartAt I₁ x₀ x₀) →L[ℝ]
            TangentSpace I₁ ((extChartAt I₁ x₀ ∘ (extChartAt I₁ x₀).symm)
              (extChartAt I₁ x₀ x₀)) ↦ L u₀) hcomp
      rw [h0', map_zero] at hcomp_ap
      have h_id :
          mvfderiv I₁ (extChartAt I₁ x₀ ∘ (extChartAt I₁ x₀).symm) (extChartAt I₁ x₀ x₀) u₀ =
          unitOne := by
        rw [hid.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, mfderiv_id]
        rfl
      exact hunitOne_ne (h_id.symm.trans hcomp_ap)
    have hV₀_cmd : ContMDiffAt I₁ I_amb ∞ V₀ x₀ := by
      have hfd_cd : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ F₀ z unitOne) (extChartAt I₁ x₀ x₀) :=
        (hF₀_cdAt.fderiv_right (le_refl ∞)).clm_apply contDiffAt_const
      exact hfd_cd.contMDiffAt.comp x₀ (contMDiffAt_extChartAt)
    have hrhs_cmd : ContMDiffAt I₁ I₁ ∞ rhs x₀ := by
      have h_eucl : ContDiffAt ℝ ∞
          (fun u : StateSpace ι × ℝ ↦ (σ₀ / Real.sqrt (stateMuNormSq u)) • unitOne) (V₀ x₀) :=
        (contDiffAt_const.div
          (contDiff_stateMuNormSq.contDiffAt.sqrt (stateMuNormSq_pos hV₀_x₀_ne).ne')
          (stateMuNorm_pos hV₀_x₀_ne).ne').smul contDiffAt_const
      exact h_eucl.contMDiffAt.comp x₀ hV₀_cmd
    refine hrhs_cmd.congr_of_eventuallyEq ?_
    let W₀ : Set M :=
      (extChartAt I₁ x₀).source ∩ extChartAt I₁ x₀ ⁻¹' Metric.ball (extChartAt I₁ x₀ x₀) R
    have hW₀_nhds : W₀ ∈ 𝓝 x₀ :=
      Filter.inter_mem (extChartAt_source_mem_nhds x₀)
        ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hR_pos))
    filter_upwards [hW₀_nhds] with y hy
    have hy_src : y ∈ e₀.source := by simpa only [extChartAt_source] using hy.1
    have htriv_eq : (e_triv ⟨y, X₀ y⟩).2 = mfderiv I₁ I₁ e₀ y (X₀ y) := by
      rw [← e_triv.continuousLinearMapAt_apply_of_mem (R := ℝ) (by
        rw [TangentBundle.trivializationAt_baseSet]; exact hy_src)]
      have hcore := TauCeti.Manifold.mfderiv_atlas_eq_continuousLinearMapAt (I := I₁)
        (achart (Fin 1 → ℝ) x₀) hy_src
      exact congrArg (fun f : TangentSpace I₁ y →L[ℝ] Fin 1 → ℝ ↦ f (X₀ y)) hcore.symm
    rw [htriv_eq]
    have hmf_e₀_eq : mfderiv I₁ I₁ e₀ y = mfderiv I₁ I₁ (extChartAt I₁ x₀) y := rfl
    rw [hmf_e₀_eq]
    let α : ℝ := (mfderiv I₁ I₁ (extChartAt I₁ x₀) y (unitVec y)) 0
    have hmf_α : mfderiv I₁ I₁ (extChartAt I₁ x₀) y (unitVec y) = α • unitOne :=
      fin1_eq_smul_one _
    have hVy : mfderiv I₁ I_amb ι_emb y (unitVec y) = α • V₀ y := by
      have hF₀_md : MDifferentiableAt I₁ I_amb F₀ (extChartAt I₁ x₀ y) :=
        (hF₀_cdOn.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
          (hR_sub hy.2))).contMDiffAt.mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp y hF₀_md
        (mdifferentiableAt_extChartAt (extChartAt_source I₁ x₀ ▸ hy.1))
      have hev : F₀ ∘ extChartAt I₁ x₀ =ᶠ[𝓝 y] ι_emb := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy.1] with w hw
        change ι_emb ((extChartAt I₁ x₀).symm (extChartAt I₁ x₀ w)) = ι_emb w
        rw [(extChartAt I₁ x₀).left_inv hw]
      let v_y : TangentSpace I₁ (extChartAt I₁ x₀ y) :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I₁ x₀ y)).symm (α • unitOne)
      change mfderiv I₁ I_amb ι_emb y (unitVec y) = α • V₀ y
      rw [← mvfderiv_apply_eq_mfderiv_apply ι_emb y (unitVec y), ← hev.mvfderiv_eq,
        mvfderiv_apply_eq_mfderiv_apply _ y (unitVec y), hcomp, ContinuousLinearMap.comp_apply,
        hmf_α]
      change mfderiv I₁ I_amb F₀ (extChartAt I₁ x₀ y) v_y = α • V₀ y
      rw [← mvfderiv_apply_eq_mfderiv_apply F₀ (extChartAt I₁ x₀ y) v_y,
        TauCeti.mvfderiv_eq_fderiv_apply]
      exact map_smul _ α unitOne
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hVy
      exact hX₀_ne_amb y hVy
    have hnorm_y :
        stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y)) = |α| * stateMuNorm (V₀ y) := by
      rw [hVy, stateMuNorm_smul]
    let z₀ := extChartAt I₁ x₀ y
    let t₀ : ℝ := (z₀ - extChartAt I₁ x₀ x₀) 0
    let e_y := extChartAt I₁ y
    let τ : ℝ → ℝ := fun t ↦ (extChartAt I₁ x₀ (e_y.symm (e_y y + t • unitOne))) 0 - z₀ 0
    have hτ_open : ∃ r₁ > 0,
        (∀ t ∈ Set.Ioo (-r₁) r₁, e_y y + t • unitOne ∈ e_y.target ∧
          e_y.symm (e_y y + t • unitOne) ∈ (extChartAt I₁ x₀).source ∧
          t₀ + τ t ∈ Set.Ioo (-R) R) ∧
        ContDiffOn ℝ ∞ τ (Set.Ioo (-r₁) r₁) := by
      let U_t : Set ℝ :=
        (fun t : ℝ ↦ e_y y + t • unitOne) ⁻¹'
          (e_y.target ∩ e_y.symm ⁻¹' ((extChartAt I₁ x₀).source ∩
            extChartAt I₁ x₀ ⁻¹' Metric.ball (extChartAt I₁ x₀ x₀) R))
      have hU_open : IsOpen U_t := by
        have h1 : IsOpen ((extChartAt I₁ x₀).source ∩
            extChartAt I₁ x₀ ⁻¹' Metric.ball (extChartAt I₁ x₀ x₀) R) :=
          (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
            Metric.isOpen_ball
        have hline_cont : Continuous (fun t : ℝ ↦ e_y y + t • unitOne) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact ((continuousOn_extChartAt_symm (I := I₁) y).isOpen_inter_preimage
          (isOpen_extChartAt_target (I := I₁) y) h1).preimage hline_cont
      have h0_mem : (0 : ℝ) ∈ U_t := by
        simp only [U_t, Set.mem_preimage, zero_smul, add_zero, Set.mem_inter_iff]
        refine ⟨mem_extChartAt_target y, ?_⟩
        rw [e_y.left_inv (mem_extChartAt_source y)]
        exact ⟨hy.1, hy.2⟩
      rcases Metric.mem_nhds_iff.mp (hU_open.mem_nhds h0_mem) with ⟨r₁, hr₁_pos, hr₁_sub⟩
      refine ⟨r₁, hr₁_pos, fun t ht ↦ ?_, ?_⟩
      · have htU : t ∈ U_t := hr₁_sub (by simpa [Real.norm_eq_abs, abs_lt] using ht)
        refine ⟨htU.1, htU.2.1, ?_⟩
        have hball := htU.2.2
        change extChartAt I₁ x₀ (e_y.symm (e_y y + t • unitOne)) ∈
          Metric.ball (extChartAt I₁ x₀ x₀) R at hball
        rw [Metric.mem_ball, dist_eq_norm] at hball
        have hdiff : extChartAt I₁ x₀ (e_y.symm (e_y y + t • unitOne)) - extChartAt I₁ x₀ x₀ =
            (t₀ + τ t) • unitOne := by
          ext i
          rw [Fin.eq_zero i]
          dsimp [τ, t₀, z₀]
          simp [unitOne]
        rw [hdiff, norm_smul, Real.norm_eq_abs, fin1_norm_unitOne, mul_one] at hball
        exact abs_lt.mp hball
      · have hcd_comp :
            ContDiffOn ℝ ∞ (fun t : ℝ ↦ extChartAt I₁ x₀ (e_y.symm (e_y y + t • unitOne)))
              (Set.Ioo (-r₁) r₁) := by
          have hline : ContDiff ℝ ∞ (fun t : ℝ ↦ e_y y + t • unitOne) :=
            contDiff_const.add (contDiff_id.smul contDiff_const)
          have h_map : ContDiffOn ℝ ∞ (extChartAt I₁ x₀ ∘ e_y.symm)
              (e_y.target ∩ e_y.symm ⁻¹' (extChartAt I₁ x₀).source) :=
            contMDiffOn_iff_contDiffOn.mp
              ((contMDiffOn_extChartAt (n := ∞) (x := x₀)).comp
                ((contMDiffOn_extChartAt_symm (n := ∞) y).mono Set.inter_subset_left)
                fun z hz ↦ extChartAt_source I₁ x₀ ▸ hz.2)
          exact h_map.comp hline.contDiffOn fun t ht ↦ by
            have htU : t ∈ U_t := hr₁_sub (by simpa [Real.norm_eq_abs, abs_lt] using ht)
            exact ⟨htU.1, htU.2.1⟩
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
          0).contDiff.contDiffOn.comp hcd_comp (fun _ _ ↦ mem_univ _)).sub contDiffOn_const
    rcases hτ_open with ⟨r₁, hr₁_pos, hr₁_prop, hτ_cd⟩
    have hτ_deriv0 : HasDerivAt τ α 0 := by
      have hsymm_at : ContMDiffAt I₁ I₁ ∞ e_y.symm (e_y y) :=
        (contMDiffOn_extChartAt_symm (n := ∞) y).contMDiffAt
          ((isOpen_extChartAt_target (I := I₁) y).mem_nhds (mem_extChartAt_target (I := I₁) y))
      have he_at : ContMDiffAt I₁ I₁ ∞ (extChartAt I₁ x₀) (e_y.symm (e_y y)) := by
        rw [e_y.left_inv (mem_extChartAt_source (I := I₁) y)]
        exact contMDiffAt_extChartAt' (extChartAt_source I₁ x₀ ▸ hy.1)
      have hcd_map : ContMDiffAt I₁ I₁ ∞ (extChartAt I₁ x₀ ∘ e_y.symm) (e_y y) :=
        he_at.comp (e_y y) hsymm_at
      have hfd_map : HasFDerivAt (extChartAt I₁ x₀ ∘ e_y.symm)
          (fderiv ℝ (extChartAt I₁ x₀ ∘ e_y.symm) (e_y y)) (e_y y) :=
        (hcd_map.mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt
      have hline0 : HasDerivAt (fun t : ℝ ↦ e_y y + t • unitOne) unitOne 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const unitOne).const_add (e_y y)
      have hfd_map' : HasFDerivAt (extChartAt I₁ x₀ ∘ e_y.symm)
          (fderiv ℝ (extChartAt I₁ x₀ ∘ e_y.symm) (e_y y)) (e_y y + (0 : ℝ) • unitOne) := by
        simpa only [zero_smul, add_zero] using hfd_map
      have hcomp0 := hfd_map'.comp_hasDerivAt 0 hline0
      have hproj := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt 0 hcomp0
      have hsub0 := hproj.sub_const (z₀ 0)
      have hmf_eq : fderiv ℝ (extChartAt I₁ x₀ ∘ e_y.symm) (e_y y) unitOne =
          mfderiv I₁ I₁ (extChartAt I₁ x₀) y unitOne := by
        let u_y : TangentSpace I₁ (e_y y) :=
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e_y y)).symm unitOne
        have h1 : fderiv ℝ (extChartAt I₁ x₀ ∘ e_y.symm) (e_y y) unitOne =
            mfderiv I₁ I₁ (extChartAt I₁ x₀ ∘ e_y.symm) (e_y y) u_y := by
          rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
          rfl
        rw [h1]
        have hc := mfderiv_comp (e_y y)
          (by rw [e_y.left_inv (mem_extChartAt_source y)]
              exact mdifferentiableAt_extChartAt (extChartAt_source I₁ x₀ ▸ hy.1))
          (hsymm_md y (mem_extChartAt_target y))
        rw [hc, ContinuousLinearMap.comp_apply, e_y.left_inv (mem_extChartAt_source y)]
        have h_symm_y : mfderiv I₁ I₁ e_y.symm (e_y y) =
            ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := by
          have h1' := mfderivWithin_range_extChartAt_symm (I := I₁) (x := y)
          rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1'
        rw [h_symm_y]
        rfl
      rw [hmf_eq] at hsub0
      exact hsub0
    have hdir_rel : dirSign y * (α / |α|) = σ₀ := by
      have hcomp_line : ∀ t ∈ Set.Ioo (-r₁) r₁,
          φ₀ (lineCurve y t) = g₀ (t₀ + τ t) := fun t ht ↦ by
        have hmem_src := (hr₁_prop t ht).2.1
        have hdiff : extChartAt I₁ x₀ (e_y.symm (e_y y + t • unitOne)) =
            extChartAt I₁ x₀ x₀ + (t₀ + τ t) • unitOne := by
          ext i
          rw [Fin.eq_zero i]
          dsimp [τ, t₀, z₀]
          simp [unitOne]
        change φ₀ (e_y.symm (e_y y + t • unitOne)) =
          φ₀ ((extChartAt I₁ x₀).symm (extChartAt I₁ x₀ x₀ + (t₀ + τ t) • unitOne))
        congr 1
        rw [← hdiff, (extChartAt I₁ x₀).left_inv hmem_src]
      have hderiv_cont : ContinuousAt (deriv τ) 0 :=
        (hτ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
          (Ioo_mem_nhds (by linarith) hr₁_pos)
      rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
      · have hev_neg : ∀ᶠ t in 𝓝 0, deriv τ t < 0 :=
          hderiv_cont.tendsto.eventually (by rw [hτ_deriv0.deriv]; exact Iio_mem_nhds hα_neg)
        rcases Metric.mem_nhds_iff.mp hev_neg with ⟨r₂, hr₂_pos, hr₂_sub⟩
        let r := min r₁ r₂
        have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
        have hτ_anti : StrictAntiOn τ (Set.Ioo (-r) r) := by
          refine strictAntiOn_of_deriv_neg (convex_Ioo (-r) r)
            (hτ_cd.continuousOn.mono (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
              (min_le_left _ _))) ?_
          intro t ht
          rw [interior_Ioo] at ht
          exact hr₂_sub (by simpa [Real.norm_eq_abs, abs_lt] using
            ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
              lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
        rcases hg₀_mono_or_anti with hg₀_mono | hg₀_anti
        · have hline_anti : StrictAntiOn (fun t ↦ φ₀ (lineCurve y t)) (Set.Ioo (-r) r) := by
            intro a ha b hb hab
            have ha1 : a ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ha.1,
                lt_of_lt_of_le ha.2 (min_le_left _ _)⟩
            have hb1 : b ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hb.1,
                lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
            change φ₀ (lineCurve y b) < φ₀ (lineCurve y a)
            rw [hcomp_line a ha1, hcomp_line b hb1]
            exact hg₀_mono (hr₁_prop b hb1).2.2 (hr₁_prop a ha1).2.2
              (by linarith [hτ_anti ha hb hab])
          have hds : dirSign y = -1 := by
            dsimp [dirSign]; split_ifs with h
            · rcases h with ⟨r', hr'_pos, hr'_mono⟩
              have hδ'_pos : 0 < min r r' / 2 := div_pos (lt_min hr_pos hr'_pos) two_pos
              have hδ'_lt_r : min r r' / 2 < r :=
                lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
                  (half_lt_self hr_pos)
              have hδ'_lt_r' : min r r' / 2 < r' :=
                lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
                  (half_lt_self hr'_pos)
              have hm1 : -(min r r' / 2) ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
              have hp1 : min r r' / 2 ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
              have hm2 : -(min r r' / 2) ∈ Set.Ioo (-r') r' := ⟨by linarith, by linarith⟩
              have hp2 : min r r' / 2 ∈ Set.Ioo (-r') r' := ⟨by linarith, by linarith⟩
              linarith [hline_anti hm1 hp1 (by linarith), hr'_mono hm2 hp2 (by linarith)]
            · rfl
          have hσ : σ₀ = 1 := by dsimp [σ₀]; split_ifs; rfl
          rw [hds, hσ, abs_of_neg hα_neg, div_neg_eq_neg_div, div_self hα_neg.ne]
          ring
        · have hline_mono : StrictMonoOn (fun t ↦ φ₀ (lineCurve y t)) (Set.Ioo (-r) r) := by
            intro a ha b hb hab
            have ha1 : a ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ha.1,
                lt_of_lt_of_le ha.2 (min_le_left _ _)⟩
            have hb1 : b ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hb.1,
                lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
            change φ₀ (lineCurve y a) < φ₀ (lineCurve y b)
            rw [hcomp_line a ha1, hcomp_line b hb1]
            exact hg₀_anti (hr₁_prop b hb1).2.2 (hr₁_prop a ha1).2.2
              (by linarith [hτ_anti ha hb hab])
          have hds : dirSign y = 1 := by
            dsimp [dirSign]; split_ifs with h
            · rfl
            · exact absurd ⟨r, hr_pos, hline_mono⟩ h
          have hσ : σ₀ = -1 := by
            dsimp [σ₀]; split_ifs with hm
            · have hm' : -(R / 2) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
              have hp' : R / 2 ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
              linarith [hm hm' hp' (by linarith), hg₀_anti hm' hp' (by linarith)]
            · rfl
          rw [hds, hσ, abs_of_neg hα_neg, div_neg_eq_neg_div, div_self hα_neg.ne]
          ring
      · have hev_pos : ∀ᶠ t in 𝓝 0, 0 < deriv τ t :=
          hderiv_cont.tendsto.eventually (by rw [hτ_deriv0.deriv]; exact Ioi_mem_nhds hα_pos)
        rcases Metric.mem_nhds_iff.mp hev_pos with ⟨r₂, hr₂_pos, hr₂_sub⟩
        let r := min r₁ r₂
        have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
        have hτ_mono : StrictMonoOn τ (Set.Ioo (-r) r) := by
          refine strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
            (hτ_cd.continuousOn.mono (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
              (min_le_left _ _))) ?_
          intro t ht
          rw [interior_Ioo] at ht
          exact hr₂_sub (by simpa [Real.norm_eq_abs, abs_lt] using
            ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
              lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
        rcases hg₀_mono_or_anti with hg₀_mono | hg₀_anti
        · have hline_mono : StrictMonoOn (fun t ↦ φ₀ (lineCurve y t)) (Set.Ioo (-r) r) := by
            intro a ha b hb hab
            have ha1 : a ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ha.1,
                lt_of_lt_of_le ha.2 (min_le_left _ _)⟩
            have hb1 : b ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hb.1,
                lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
            change φ₀ (lineCurve y a) < φ₀ (lineCurve y b)
            rw [hcomp_line a ha1, hcomp_line b hb1]
            exact hg₀_mono (hr₁_prop a ha1).2.2 (hr₁_prop b hb1).2.2
              (by linarith [hτ_mono ha hb hab])
          have hds : dirSign y = 1 := by
            dsimp [dirSign]; split_ifs with h
            · rfl
            · exact absurd ⟨r, hr_pos, hline_mono⟩ h
          have hσ : σ₀ = 1 := by dsimp [σ₀]; split_ifs; rfl
          rw [hds, hσ, abs_of_pos hα_pos, div_self hα_pos.ne']
          ring
        · have hline_anti : StrictAntiOn (fun t ↦ φ₀ (lineCurve y t)) (Set.Ioo (-r) r) := by
            intro a ha b hb hab
            have ha1 : a ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ha.1,
                lt_of_lt_of_le ha.2 (min_le_left _ _)⟩
            have hb1 : b ∈ Set.Ioo (-r₁) r₁ :=
              ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hb.1,
                lt_of_lt_of_le hb.2 (min_le_left _ _)⟩
            change φ₀ (lineCurve y b) < φ₀ (lineCurve y a)
            rw [hcomp_line a ha1, hcomp_line b hb1]
            exact hg₀_anti (hr₁_prop a ha1).2.2 (hr₁_prop b hb1).2.2
              (by linarith [hτ_mono ha hb hab])
          have hds : dirSign y = -1 := by
            dsimp [dirSign]; split_ifs with h
            · rcases h with ⟨r', hr'_pos, hr'_mono⟩
              have hδ'_pos : 0 < min r r' / 2 := div_pos (lt_min hr_pos hr'_pos) two_pos
              have hδ'_lt_r : min r r' / 2 < r :=
                lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
                  (half_lt_self hr_pos)
              have hδ'_lt_r' : min r r' / 2 < r' :=
                lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
                  (half_lt_self hr'_pos)
              have hm1 : -(min r r' / 2) ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
              have hp1 : min r r' / 2 ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
              have hm2 : -(min r r' / 2) ∈ Set.Ioo (-r') r' := ⟨by linarith, by linarith⟩
              have hp2 : min r r' / 2 ∈ Set.Ioo (-r') r' := ⟨by linarith, by linarith⟩
              linarith [hline_anti hm1 hp1 (by linarith), hr'_mono hm2 hp2 (by linarith)]
            · rfl
          have hσ : σ₀ = -1 := by
            dsimp [σ₀]; split_ifs with hm
            · have hm' : -(R / 2) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
              have hp' : R / 2 ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
              linarith [hm hm' hp' (by linarith), hg₀_anti hm' hp' (by linarith)]
            · rfl
          rw [hds, hσ, abs_of_pos hα_pos, div_self hα_pos.ne']
          ring
    change mfderiv I₁ I₁ (extChartAt I₁ x₀) y
        ((dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y))) • unitVec y) =
      (σ₀ / stateMuNorm (V₀ y)) • unitOne
    rw [map_smul, hmf_α, hnorm_y]
    change (dirSign y / (|α| * stateMuNorm (V₀ y))) • (α • unitOne) =
      (σ₀ / stateMuNorm (V₀ y)) • unitOne
    rw [smul_smul]
    congr 1
    have hmul : (dirSign y / (|α| * stateMuNorm (V₀ y))) * α =
        (dirSign y * (α / |α|)) / stateMuNorm (V₀ y) := by ring
    rw [hmul, hdir_rel]
  have hX₀_unit : ∀ x : M, stateMuNormSq (mfderiv I₁ I_amb ι_emb x (X₀ x)) = 1 := fun x ↦ by
    have hmul : mfderiv I₁ I_amb ι_emb x (X₀ x) =
        (dirSign x / stateMuNorm (mfderiv I₁ I_amb ι_emb x (unitVec x))) •
          mfderiv I₁ I_amb ι_emb x (unitVec x) := by
      dsimp [X₀]
      rw [map_smul]
    rw [hmul]
    exact stateMuNormSq_unit_div (hdirSign_sq x) (hX₀_ne_amb x)
  let I : Set ℝ := maximalIntegralCurveInterval X₀ p₀
  let γ_M : ℝ → M := fun s ↦ TauCeti.flowOf X₀ s p₀
  have hI_open : IsOpen I := isOpen_maximalIntegralCurveInterval
  have hI_ord : I.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0_mem_I : (0 : ℝ) ∈ I :=
    zero_mem_maximalIntegralCurveInterval ((hX₀_smooth p₀).of_le (by simp))
  have hγ_M_cmdOn : ContMDiffOn 𝓘(ℝ, ℝ) I₁ ∞ γ_M I := by
    have hflow := TauCeti.contMDiffOn_flowOf (by simp) hX₀_smooth
    have hmap : MapsTo (fun s : ℝ ↦ (s, p₀)) I (TauCeti.flowDomain X₀) := fun s hs ↦
      TauCeti.mem_flowDomain.mpr hs
    exact hflow.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn hmap
  have hγ_M_0 : γ_M 0 = p₀ := TauCeti.flowOf_zero X₀ p₀
  have hγ_deriv : ∀ s ∈ I,
      deriv (ι_emb ∘ γ_M) s = mfderiv I₁ I_amb ι_emb (γ_M s) (X₀ (γ_M s)) := by
    intro s hs
    have hs_dom : (s, p₀) ∈ TauCeti.flowDomain X₀ := TauCeti.mem_flowDomain.mpr hs
    have hd := TauCeti.hasDerivAt_comp_flowOf (hX₀_smooth.of_le (by simp)) hs_dom
      (hι_cmd.mdifferentiable (by simp) (γ_M s))
    exact hd.deriv
  have hflow_strictMono : ∀ x : M,
      StrictMonoOn (fun t : ℝ ↦ φ₀ (TauCeti.flowOf X₀ t x))
        (maximalIntegralCurveInterval X₀ x) := by
    intro x
    let J_x := maximalIntegralCurveInterval X₀ x
    have hJ_open : IsOpen J_x := isOpen_maximalIntegralCurveInterval
    have hJ_ord : J_x.OrdConnected := ordConnected_maximalIntegralCurveInterval
    have hf_cont : ContinuousOn (fun t : ℝ ↦ φ₀ (TauCeti.flowOf X₀ t x)) J_x := by
      refine φ₀.continuous.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
      have hflow := TauCeti.contMDiffOn_flowOf (by simp) hX₀_smooth
      exact (hflow.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun t ht ↦ TauCeti.mem_flowDomain.mpr ht)).continuousOn
    refine strictMonoOn_of_locally_strictMonoOn hJ_open hJ_ord hf_cont ?_
    intro s hs
    let y := TauCeti.flowOf X₀ s x
    let e_y := extChartAt I₁ y
    obtain ⟨r_e, hr_e_pos, hr_e_sub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_extChartAt_target (I := I₁) y).mem_nhds (mem_extChartAt_target (I := I₁) y))
    let U_s : Set ℝ := J_x ∩ (fun t : ℝ ↦ TauCeti.flowOf X₀ t x) ⁻¹' e_y.source
    have hU_s_nhds : U_s ∈ 𝓝 s := by
      refine Filter.inter_mem (hJ_open.mem_nhds hs) ?_
      have hs_dom : (s, x) ∈ TauCeti.flowDomain X₀ := TauCeti.mem_flowDomain.mpr hs
      have hcont : ContinuousAt (fun t ↦ TauCeti.flowOf X₀ t x) s :=
        (TauCeti.mdifferentiableAt_flowOf (hX₀_smooth.of_le (by simp)) hs_dom).continuousAt
      exact hcont.preimage_mem_nhds (extChartAt_source_mem_nhds y)
    let ψ_s : ℝ → ℝ := fun t ↦ (e_y (TauCeti.flowOf X₀ t x) - e_y y) 0
    have hψ_deriv_s : HasDerivAt ψ_s ((X₀ y) 0) s := by
      have hs_dom : (s, x) ∈ TauCeti.flowDomain X₀ := TauCeti.mem_flowDomain.mpr hs
      have he_md : MDifferentiableAt I₁ I₁ e_y y :=
        mdifferentiableAt_extChartAt (mem_chart_source (Fin 1 → ℝ) y)
      have hfd : HasDerivAt (fun t ↦ e_y (TauCeti.flowOf X₀ t x)) (X₀ y) s := by
        have hd := TauCeti.hasDerivAt_comp_flowOf (hX₀_smooth.of_le (by simp)) hs_dom he_md
        have hid_y : mvfderiv I₁ e_y y (X₀ y) = X₀ y := by
          change mfderiv I₁ I₁ e_y y (X₀ y) = X₀ y
          rw [mfderiv_extChartAt_self]
          rfl
        rwa [hid_y] at hd
      have hproj := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt s hfd
      exact hproj.sub_const ((e_y y) 0)
    have hψ_cdAt : ContDiffAt ℝ 1 ψ_s s := by
      have hflow_cmd : ContMDiffAt 𝓘(ℝ, ℝ) I₁ ∞ (fun t ↦ TauCeti.flowOf X₀ t x) s :=
        ((TauCeti.contMDiffOn_flowOf (by simp) hX₀_smooth).contMDiffAt
          ((TauCeti.isOpen_flowDomain (hX₀_smooth.of_le (by simp))).mem_nhds
            (TauCeti.mem_flowDomain.mpr hs))).comp s
          (contMDiffAt_id.prodMk contMDiffAt_const)
      have hcomp_cd : ContDiffAt ℝ ∞ (fun t ↦ e_y (TauCeti.flowOf X₀ t x)) s :=
        ((contMDiffAt_extChartAt (x := y)).comp s hflow_cmd).contDiffAt
      exact (((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.contDiffAt.comp s hcomp_cd).sub
        contDiffAt_const).of_le (by simp)
    have hXy_ne : (X₀ y) 0 ≠ 0 := by
      dsimp [X₀]
      have hds2 : dirSign y ≠ 0 := fun hd ↦ by
        have := hdirSign_sq y; rw [hd] at this; norm_num at this
      have hval : ((dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y))) •
          unitVec y) 0 =
          dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y)) := by
        change (dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y))) *
            unitVec y 0 = _
        have hu0 : unitVec y 0 = 1 := rfl
        rw [hu0, mul_one]
      rw [hval]
      exact div_ne_zero hds2 (stateMuNorm_pos (hX₀_ne_amb y)).ne'
    have hg_y_cont : ContinuousOn (fun t : ℝ ↦ φ₀ (lineCurve y t)) (Set.Ioo (-r_e) r_e) := by
      refine φ₀.continuous.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
      refine (continuousOn_extChartAt_symm (I := I₁) y).comp ?_ (fun t ht ↦ hr_e_sub ?_)
      · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          fin1_norm_unitOne, mul_one]
        exact abs_lt.mpr ht
    have hg_y_inj : Set.InjOn (fun t : ℝ ↦ φ₀ (lineCurve y t)) (Set.Ioo (-r_e) r_e) := by
      intro t₁ ht₁ t₂ ht₂ hgt
      have ht₁_b : e_y y + t₁ • unitOne ∈ e_y.target := hr_e_sub <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          fin1_norm_unitOne, mul_one]
        exact abs_lt.mpr ht₁
      have ht₂_b : e_y y + t₂ • unitOne ∈ e_y.target := hr_e_sub <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          fin1_norm_unitOne, mul_one]
        exact abs_lt.mpr ht₂
      have h1 : lineCurve y t₁ = lineCurve y t₂ := φ₀.injective hgt
      have h2 := congrArg e_y h1
      rw [e_y.right_inv ht₁_b, e_y.right_inv ht₂_b] at h2
      exact smul_left_injective ℝ hunitOne_ne (add_left_cancel h2)
    have hg_y_dich := hg_y_cont.strictMonoOn_of_injOn_Ioo (by linarith) hg_y_inj
    have hψ_deriv_cont : ContinuousAt (deriv ψ_s) s :=
      (hψ_cdAt.derivWithin (m := 0) (by simp)).continuousAt
    have hψ_ball : (fun t ↦ ψ_s t) ⁻¹' Set.Ioo (-r_e) r_e ∈ 𝓝 s := by
      refine hψ_cdAt.continuousAt.preimage_mem_nhds ?_
      rw [show ψ_s s = 0 by dsimp [ψ_s, y]; simp]
      exact Ioo_mem_nhds (by linarith) hr_e_pos
    have hsign_nhds : ∀ᶠ t in 𝓝 s, (0 < (X₀ y) 0 → 0 < deriv ψ_s t) ∧
        ((X₀ y) 0 < 0 → deriv ψ_s t < 0) := by
      rcases lt_or_gt_of_ne hXy_ne with hneg | hpos
      · have hev : ∀ᶠ t in 𝓝 s, deriv ψ_s t < 0 :=
          hψ_deriv_cont.tendsto.eventually (by rw [hψ_deriv_s.deriv]; exact Iio_mem_nhds hneg)
        filter_upwards [hev] with t ht
        exact ⟨fun h ↦ absurd h (not_lt_of_gt hneg), fun _ ↦ ht⟩
      · have hev : ∀ᶠ t in 𝓝 s, 0 < deriv ψ_s t :=
          hψ_deriv_cont.tendsto.eventually (by rw [hψ_deriv_s.deriv]; exact Ioi_mem_nhds hpos)
        filter_upwards [hev] with t ht
        exact ⟨fun _ ↦ ht, fun h ↦ absurd h (not_lt_of_gt hpos)⟩
    rcases Metric.mem_nhds_iff.mp
        (Filter.inter_mem hU_s_nhds (Filter.inter_mem hψ_ball hsign_nhds)) with
      ⟨r_s, hr_s_pos, hr_s_sub⟩
    have mem_ball_of_Ioo : ∀ {t : ℝ}, t ∈ Set.Ioo (s - r_s) (s + r_s) → t ∈ Metric.ball s r_s :=
      fun ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨r_s, hr_s_pos, fun t ht ↦ (hr_s_sub (mem_ball_of_Ioo ht)).1.1, ?_⟩
    have hline_eq : ∀ t ∈ Set.Ioo (s - r_s) (s + r_s),
        TauCeti.flowOf X₀ t x = lineCurve y (ψ_s t) := fun t ht ↦ by
      have hmem := (hr_s_sub (mem_ball_of_Ioo ht)).1.2
      change TauCeti.flowOf X₀ t x = e_y.symm (e_y y + ψ_s t • unitOne)
      have heq_coord : e_y (TauCeti.flowOf X₀ t x) = e_y y + ψ_s t • unitOne :=
        eq_add_of_sub_eq' (fin1_eq_smul_one (e_y (TauCeti.flowOf X₀ t x) - e_y y))
      rw [← heq_coord, e_y.left_inv hmem]
    have hψ_contOn : ContinuousOn ψ_s (Set.Ioo (s - r_s) (s + r_s)) := fun t ht ↦ by
      have htU := hr_s_sub (mem_ball_of_Ioo ht)
      have ht_dom : (t, x) ∈ TauCeti.flowDomain X₀ := TauCeti.mem_flowDomain.mpr htU.1.1
      have hmd := TauCeti.mdifferentiableAt_flowOf (hX₀_smooth.of_le (by simp)) ht_dom
      exact (((continuousAt_extChartAt' (extChartAt_source I₁ y ▸ htU.1.2)).comp
        hmd.continuousAt).sub continuousAt_const |>
        (continuous_apply 0).continuousAt.comp).continuousWithinAt
    intro a ha b hb hab
    dsimp only
    rw [hline_eq a ha, hline_eq b hb]
    have ha_mem := hr_s_sub (mem_ball_of_Ioo ha)
    have hb_mem := hr_s_sub (mem_ball_of_Ioo hb)
    have hψ_a : ψ_s a ∈ Set.Ioo (-r_e) r_e := ha_mem.2.1
    have hψ_b : ψ_s b ∈ Set.Ioo (-r_e) r_e := hb_mem.2.1
    rcases hg_y_dich with hg_mono | hg_anti
    · have hds : dirSign y = 1 := by
        dsimp [dirSign]; split_ifs with h
        · rfl
        · exact absurd ⟨r_e, hr_e_pos, hg_mono⟩ h
      have hXpos : 0 < (X₀ y) 0 := by
        have hval : (X₀ y) 0 =
            dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y)) := by
          change (dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y))) *
              unitVec y 0 = _
          have hu0 : unitVec y 0 = 1 := rfl
          rw [hu0, mul_one]
        rw [hval, hds, one_div]
        exact inv_pos.mpr (stateMuNorm_pos (hX₀_ne_amb y))
      have hψ_mono : StrictMonoOn ψ_s (Set.Ioo (s - r_s) (s + r_s)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hψ_contOn fun t ht ↦ ?_
        rw [interior_Ioo] at ht
        exact ((hr_s_sub (mem_ball_of_Ioo ht)).2.2).1 hXpos
      exact hg_mono hψ_a hψ_b (hψ_mono ha hb hab)
    · have hds : dirSign y = -1 := by
        dsimp [dirSign]; split_ifs with h
        · rcases h with ⟨r', hr'_pos, hr'_mono⟩
          have hδ'_pos : 0 < min r_e r' / 2 := div_pos (lt_min hr_e_pos hr'_pos) two_pos
          have hδ'_lt_re : min r_e r' / 2 < r_e :=
            lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
              (half_lt_self hr_e_pos)
          have hδ'_lt_r' : min r_e r' / 2 < r' :=
            lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
              (half_lt_self hr'_pos)
          have hm1 : -(min r_e r' / 2) ∈ Set.Ioo (-r_e) r_e := ⟨by linarith, by linarith⟩
          have hp1 : min r_e r' / 2 ∈ Set.Ioo (-r_e) r_e := ⟨by linarith, by linarith⟩
          have hm2 : -(min r_e r' / 2) ∈ Set.Ioo (-r') r' := ⟨by linarith, by linarith⟩
          have hp2 : min r_e r' / 2 ∈ Set.Ioo (-r') r' := ⟨by linarith, by linarith⟩
          linarith [hg_anti hm1 hp1 (by linarith), hr'_mono hm2 hp2 (by linarith)]
        · rfl
      have hXneg : (X₀ y) 0 < 0 := by
        have hval : (X₀ y) 0 =
            dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y)) := by
          change (dirSign y / stateMuNorm (mfderiv I₁ I_amb ι_emb y (unitVec y))) *
              unitVec y 0 = _
          have hu0 : unitVec y 0 = 1 := rfl
          rw [hu0, mul_one]
        rw [hval, hds]
        exact div_neg_of_neg_of_pos (by norm_num) (stateMuNorm_pos (hX₀_ne_amb y))
      have hψ_anti : StrictAntiOn ψ_s (Set.Ioo (s - r_s) (s + r_s)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hψ_contOn fun t ht ↦ ?_
        rw [interior_Ioo] at ht
        exact ((hr_s_sub (mem_ball_of_Ioo ht)).2.2).2 hXneg
      exact hg_anti hψ_b hψ_a (hψ_anti ha hb hab)
  have hγ_M_inj : Set.InjOn γ_M I := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (congrArg φ₀ heq) (hflow_strictMono p₀ hs₁ hs₂ hlt).ne
    · exact absurd (congrArg φ₀ heq).symm (hflow_strictMono p₀ hs₂ hs₁ hgt).ne
  have hγ_M_surj : γ_M '' I = Set.univ := by
    let J : Set ℝ := (fun s ↦ φ₀ (γ_M s)) '' I
    have hJ_ne : J.Nonempty := ⟨φ₀ (γ_M 0), 0, h0_mem_I, rfl⟩
    have hJ_open : IsOpen J := by
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨s, hs, rfl⟩
      rcases Metric.mem_nhds_iff.mp (hI_open.mem_nhds hs) with ⟨ε, hε_pos, hε_sub⟩
      have hs1 : s - ε / 2 ∈ I := hε_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (by linarith)]
        linarith)
      have hs2 : s + ε / 2 ∈ I := hε_sub (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith)
      have hIcc : Set.Icc (s - ε / 2) (s + ε / 2) ⊆ I := hI_ord.out hs1 hs2
      have hcont_seg : ContinuousOn (fun t ↦ φ₀ (γ_M t)) (Set.Icc (s - ε / 2) (s + ε / 2)) :=
        φ₀.continuous.continuousOn.comp
          (hγ_M_cmdOn.continuousOn.mono hIcc) (fun _ _ ↦ mem_univ _)
      refine ⟨Set.Ioo (φ₀ (γ_M (s - ε / 2))) (φ₀ (γ_M (s + ε / 2))), ?_, isOpen_Ioo, ?_⟩
      · rintro z hz
        obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith) hcont_seg
          ⟨hz.1.le, hz.2.le⟩
        exact ⟨t, hIcc ht_mem, ht_eq⟩
      · exact ⟨hflow_strictMono p₀ hs1 hs (by linarith),
          hflow_strictMono p₀ hs hs2 (by linarith)⟩
    have hJ_closed : IsClosed J := by
      rw [← closure_subset_iff_isClosed]
      intro b hb
      let x_star : M := φ₀.symm b
      let J_x := maximalIntegralCurveInterval X₀ x_star
      have h0_x : (0 : ℝ) ∈ J_x :=
        zero_mem_maximalIntegralCurveInterval ((hX₀_smooth x_star).of_le (by simp))
      rcases Metric.mem_nhds_iff.mp
        (isOpen_maximalIntegralCurveInterval.mem_nhds h0_x) with ⟨δ, hδ_pos, hδ_sub⟩
      have hm1 : (-δ / 2 : ℝ) ∈ J_x := hδ_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith)
      have hp1 : (δ / 2 : ℝ) ∈ J_x := hδ_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith)
      have hIcc_x : Set.Icc (-δ / 2) (δ / 2) ⊆ J_x :=
        ordConnected_maximalIntegralCurveInterval.out hm1 hp1
      have hmono_x := hflow_strictMono x_star
      have hb_eq : φ₀ (TauCeti.flowOf X₀ 0 x_star) = b := by
        rw [TauCeti.flowOf_zero]; exact φ₀.apply_symm_apply b
      have hlo_lt : φ₀ (TauCeti.flowOf X₀ (-δ / 2) x_star) < b := by
        rw [← hb_eq]; exact hmono_x hm1 h0_x (by linarith)
      have hlt_hi : b < φ₀ (TauCeti.flowOf X₀ (δ / 2) x_star) := by
        rw [← hb_eq]; exact hmono_x h0_x hp1 (by linarith)
      have hnbhd : Set.Ioo (φ₀ (TauCeti.flowOf X₀ (-δ / 2) x_star))
          (φ₀ (TauCeti.flowOf X₀ (δ / 2) x_star)) ∈ 𝓝 b :=
        Ioo_mem_nhds hlo_lt hlt_hi
      rcases mem_closure_iff_nhds.mp hb _ hnbhd with ⟨y, hy_Ioo, s, hsI, hy_eq⟩
      have hcont_x : ContinuousOn (fun t ↦ φ₀ (TauCeti.flowOf X₀ t x_star))
          (Set.Icc (-δ / 2) (δ / 2)) := by
        refine φ₀.continuous.continuousOn.comp ?_ (fun _ _ ↦ mem_univ _)
        have hflow := TauCeti.contMDiffOn_flowOf (by simp) hX₀_smooth
        exact (hflow.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
          (fun t ht ↦ TauCeti.mem_flowDomain.mpr (hIcc_x ht))).continuousOn
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by linarith) hcont_x
        ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
      have heq_pts : γ_M s = TauCeti.flowOf X₀ t x_star :=
        φ₀.injective (hy_eq.trans ht_eq.symm)
      have ht_dom : (t, x_star) ∈ TauCeti.flowDomain X₀ :=
        TauCeti.mem_flowDomain.mpr (hIcc_x ht_mem)
      have hneg_dom : (-t, TauCeti.flowOf X₀ t x_star) ∈ TauCeti.flowDomain X₀ :=
        TauCeti.neg_mem_flowDomain_flowOf (hX₀_smooth.of_le (by simp)) ht_dom
      rw [← heq_pts] at hneg_dom
      have hs_dom : (s, p₀) ∈ TauCeti.flowDomain X₀ := TauCeti.mem_flowDomain.mpr hsI
      have hadd := TauCeti.flowOf_add (hX₀_smooth.of_le (by simp)) hs_dom hneg_dom
      refine ⟨s + -t, TauCeti.mem_flowDomain.mp hadd.1, ?_⟩
      change φ₀ (TauCeti.flowOf X₀ (s + -t) p₀) = b
      rw [← hadd.2]
      change φ₀ (TauCeti.flowOf X₀ (-t) (γ_M s)) = b
      rw [heq_pts, TauCeti.flowOf_neg_flowOf (hX₀_smooth.of_le (by simp)) ht_dom,
        φ₀.apply_symm_apply b]
    have hJ_univ : J = Set.univ :=
      isClopen_iff.mp ⟨hJ_closed, hJ_open⟩ |>.resolve_left hJ_ne.ne_empty
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    have hxJ : φ₀ x ∈ J := hJ_univ ▸ Set.mem_univ (φ₀ x)
    rcases hxJ with ⟨s, hs, hs_eq⟩
    exact ⟨s, hs, φ₀.injective hs_eq⟩
  refine ⟨I, γ_M, hI_open, hI_ord, h0_mem_I, hγ_M_cmdOn, hγ_M_0, hγ_M_surj, hγ_M_inj, ?_, ?_⟩
  · intro s hs
    exact ⟨X₀ (γ_M s), (hγ_deriv s hs).symm⟩
  · intro s hs
    rw [hγ_deriv s hs]
    exact hX₀_unit (γ_M s)

end Papers.arxiv_2205_02042
