module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.FiniteSumExtension
import TauCeti.Order.Filter.ENNReal

/-!
# Finite-Sum Factored Functionals: Two-Endpoint Gap Avoidance (Section 6, Remark 6.1(3))

This module formalizes the finite-sum extension of Theorem 3.2 Claim 2 (`twoEndpointTraj`) from
Section 6, Remark 6.1(3) (`Lavrentiev_1DIM_CONVEX2.tex:1588`) of Carlo Mariconda, *Avoidance of
the Lavrentiev gap for one-dimensional non autonomous functionals with state constraints*
(`arXiv:2201.07222v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».multiNoLavrentievGapAt_twoEndpointTraj`:
  finite-sum extension of Theorem 3.2 Claim 2 (`twoEndpointTraj`) for
  `∑ i : Fin M, Λ_i(s, y(s), y'(s)) Ψ_i(s, y(s))`.

## Source correspondence

* Section 6 (Remark 6.1(3), `Lavrentiev_1DIM_CONVEX2.tex:1588`):
  common slowdown set construction and two-endpoint Lavrentiev gap avoidance for finite sums of
  factored Lagrangians.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Finite-Sum Extension of Theorem 3.2 Claim 2 (Section 6, Remark 6.1(3)) -/

section MultiTwoEndpoint

private lemma limsup_finset_sum_le {ι κ : Type*} {l : Filter ι} [l.NeBot]
    (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    Filter.limsup (fun i ↦ ∑ j ∈ s, f j i) l ≤ ∑ j ∈ s, Filter.limsup (f j) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (ENNReal.limsup_add_le' (f a) (fun i ↦ ∑ j ∈ s, f j i)).trans
      (add_le_add_right ih _)

private lemma measurable_finset_sup_ennreal {α κ : Type*} [MeasurableSpace α]
    (s : Finset κ) (f : κ → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcons : (fun x ↦ (insert a s).sup (fun i ↦ f i x)) =
        (f a) ⊔ (fun x ↦ s.sup (fun i ↦ f i x)) := by
      ext x; simp [Finset.sup_insert]
    rw [hcons]
    exact (hf a (Finset.mem_insert_self _ _)).sup (ih hf')

private lemma exists_common_twoEndpoint_slowdown_set {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : Fin M → (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y u_mk : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlt : t < T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hd : ∀ i : Fin M, IsDistanceLikeOn t T (d i))
    (hyW : MemW1pInterval p t T y)
    (hu_sm : StronglyMeasurable u_mk) (hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk)
    (hΛ_int : ∀ i : Fin M, (∫⁻ s in Icc t T, Λ i (s, y s, deriv y s)) < ⊤)
    (hB' : ∀ i : Fin M, ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T (Λ i) (d i) B → ∃ M_b : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M_b)
    (hDom : ∀ i : Fin M, (∀ s ∈ Icc t T, ∀ z v, Λ i (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T (Λ i) (d i) (Icc t T ×ˢ (y '' Icc t T))) :
    ∃ (lam₁ μ δ M_b : ℝ) (Ω : Set ℝ),
      0 < lam₁ ∧ (∀ i : Fin M, ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam₁) →
        IsWellInsideDom t T (Λ i) (d i) B → ∃ M' : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M') ∧
      0 < μ ∧ μ < 1 ∧ 0 < δ ∧ 0 ≤ M_b ∧
      MeasurableSet Ω ∧ Ω ⊆ Icc t T ∧ 0 < (volume Ω).toReal ∧
      ∀ τ ∈ Ω, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
        ∀ i : Fin M,
          Λ i (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) < ⊤ ∧
          (Λ i (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ))).toReal ≤ M_b ∧
          (Λ i (τ, y τ, μ⁻¹ • deriv y τ)).toReal ≤ M_b := by
  have htT : t ≤ T := hlt.le
  have hT_pos : 0 < T - t := sub_pos.mpr hlt
  have hy_cont := hyW.continuousOn htT
  have hy_int := hyW.integrableOn_deriv hp htT
  let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
  have hI_nn : 0 ≤ I_norm := integral_nonneg fun _ ↦ norm_nonneg _
  choose lam_of hlam_of_gt hB'_of using hB'
  let lam : ℝ := if hM : 0 < M then
    (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ lam_of
    else I_norm / (T - t) + 2
  have hlam_gt : I_norm / (T - t) < lam := by
    dsimp [lam]
    split_ifs with hM
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlam_of_gt i
    · linarith
  have hlam_le : ∀ i : Fin M, lam ≤ lam_of i := by
    intro i
    dsimp [lam]
    rw [dite_eq_left (Nat.pos_of_ne_zero (Fin.pos i).ne')]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  let lam₁ : ℝ := (I_norm / (T - t) + lam) / 2
  have hlam₁_gt_avg : I_norm / (T - t) < lam₁ := by dsimp [lam₁]; linarith
  have hlam₁_lt : lam₁ < lam := by dsimp [lam₁]; linarith
  have hlam₁_pos : 0 < lam₁ := (div_nonneg hI_nn hT_pos.le).trans_lt hlam₁_gt_avg
  have hB'_lam₁ : ∀ i : Fin M, ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam₁) →
      IsWellInsideDom t T (Λ i) (d i) B → ∃ M' : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M' := by
    intro i B hB_sub hB_well
    exact hB'_of i B (hB_sub.trans (prod_mono Subset.rfl
      (prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (hlam₁_lt.le.trans (hlam_le i))))))
      hB_well
  have hI_lt : I_norm < lam₁ * (T - t) := (div_lt_iff₀ hT_pos).mp hlam₁_gt_avg
  let μ₀ : ℝ := (I_norm / (lam₁ * (T - t)) + 1) / 2
  have hratio_lt_μ₀ : I_norm / (lam₁ * (T - t)) < μ₀ := by
    have h1 : I_norm / (lam₁ * (T - t)) < 1 := (div_lt_one (mul_pos hlam₁_pos hT_pos)).mpr hI_lt
    dsimp [μ₀]; linarith
  have hμ₀_pos : 0 < μ₀ := by
    have : 0 ≤ I_norm / (lam₁ * (T - t)) := div_nonneg hI_nn (mul_pos hlam₁_pos hT_pos).le
    dsimp [μ₀]; linarith
  have hμ₀_lt1 : μ₀ < 1 := by
    have h1 : I_norm / (lam₁ * (T - t)) < 1 := (div_lt_one (mul_pos hlam₁_pos hT_pos)).mpr hI_lt
    dsimp [μ₀]; linarith
  let θ : ℝ := I_norm / (μ₀ * lam₁ * (T - t))
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity : 0 < μ₀ * lam₁ * (T - t))]
    have h1 := (div_lt_iff₀ (mul_pos hlam₁_pos hT_pos)).mp hratio_lt_μ₀
    linarith
  have h1θ_pos : 0 < (1 - θ) * (T - t) := mul_pos (sub_pos.mpr hθ_lt1) hT_pos
  have hu_int : IntegrableOn (fun τ ↦ ‖u_mk τ‖) (Icc t T) volume :=
    hy_int.norm.congr (hu_ae.mono fun _ h ↦ by simp [h])
  have hu_eq_int : ∫ τ in Icc t T, ‖u_mk τ‖ = I_norm :=
    integral_congr_ae (hu_ae.mono fun _ h ↦ by simp [h])
  have hΩμ_vol : ∀ μ : ℝ, μ₀ ≤ μ →
      (1 - θ) * (T - t) ≤ (volume {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}).toReal := by
    intro μ hμ
    have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ
    let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
    let Ac := {τ ∈ Icc t T | μ * lam₁ ≤ ‖u_mk τ‖}
    have hAc_meas : MeasurableSet Ac :=
      measurableSet_Icc.inter (measurableSet_le measurable_const hu_sm.norm.measurable)
    have hAc_sub : Ac ⊆ Icc t T := fun _ h ↦ h.1
    have hAc_fin : volume Ac ≠ ⊤ := ((measure_mono hAc_sub).trans_lt measure_Icc_lt_top).ne
    have hA_fin : volume A ≠ ⊤ := ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt
      measure_Icc_lt_top).ne
    have hmarkov : μ * lam₁ * (volume Ac).toReal ≤ I_norm := by
      have h1 := setIntegral_mono_on (integrableOn_const (hs := hAc_fin))
        (hu_int.mono_set hAc_sub) hAc_meas fun _ h ↦ h.2
      have h2 := setIntegral_mono_set hu_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall hAc_sub)
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at h1
      exact h1.trans (h2.trans_eq hu_eq_int)
    have hAc_le : (volume Ac).toReal ≤ θ * (T - t) := by
      have h1 : (volume Ac).toReal ≤ I_norm / (μ * lam₁) :=
        (le_div_iff₀' (mul_pos hμ_pos hlam₁_pos)).mpr hmarkov
      have h2 : I_norm / (μ * lam₁) ≤ I_norm / (μ₀ * lam₁) :=
        div_le_div_of_nonneg_left hI_nn (mul_pos hμ₀_pos hlam₁_pos)
          (mul_le_mul_of_nonneg_right hμ hlam₁_pos.le)
      have h3 : I_norm / (μ₀ * lam₁) = θ * (T - t) := by
        dsimp [θ]; field_simp [hT_pos.ne', hμ₀_pos.ne', hlam₁_pos.ne']
      exact h1.trans (h2.trans_eq h3)
    have hunion : Icc t T = A ∪ Ac := by
      ext τ; simp only [A, Ac, mem_union, mem_ofPred_eq]
      exact ⟨fun hτ ↦ (lt_or_ge ‖u_mk τ‖ (μ * lam₁)).imp (fun h ↦ ⟨hτ, h⟩) (fun h ↦ ⟨hτ, h⟩),
        fun h ↦ h.elim (·.1) (·.1)⟩
    have hdisj : Disjoint A Ac := Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le h2.2).false
    have hvol_sum : (T - t) = (volume A).toReal + (volume Ac).toReal := by
      have hvol : volume (Icc t T) = volume A + volume Ac := by
        rw [hunion, measure_union hdisj hAc_meas]
      have hreal := congrArg ENNReal.toReal hvol
      rw [Real.volume_Icc, ENNReal.toReal_ofReal hT_pos.le, ENNReal.toReal_add hA_fin hAc_fin]
        at hreal
      exact hreal
    linarith
  have hhy_aem : AEMeasurable (fun τ ↦ y τ) (volume.restrict (Icc t T)) :=
    (hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hf_ex : ∀ i : Fin M, ∃ f_mk : ℝ → ℝ≥0∞,
      Measurable f_mk ∧ (fun τ ↦ Λ i (τ, y τ, deriv y τ)) =ᵐ[volume.restrict (Icc t T)] f_mk := by
    intro i
    have hΛ_meas := (isFactoredLagrangianOn_iff.mp (hBasic i)).1
    have hΛy_aem : AEMeasurable (fun τ ↦ Λ i (τ, y τ, deriv y τ)) (volume.restrict (Icc t T)) :=
      hΛ_meas.comp_aemeasurable
        (aemeasurable_id.prodMk (hhy_aem.prodMk hy_int.aestronglyMeasurable.aemeasurable))
    exact ⟨hΛy_aem.mk _, hΛy_aem.measurable_mk, hΛy_aem.ae_eq_mk⟩
  choose f_mk hf_meas hf_ae using hf_ex
  have hne_null : volume {τ ∈ Icc t T | deriv y τ ≠ u_mk τ} = 0 := by
    have h0 : (volume.restrict (Icc t T)) {τ | deriv y τ ≠ u_mk τ} = 0 := ae_iff.mp hu_ae
    rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
  have hf_ne_null : ∀ i : Fin M, volume {τ ∈ Icc t T | Λ i (τ, y τ, deriv y τ) ≠ f_mk i τ} = 0 := by
    intro i
    have h0 : (volume.restrict (Icc t T)) {τ | Λ i (τ, y τ, deriv y τ) ≠ f_mk i τ} = 0 :=
      ae_iff.mp (hf_ae i)
    rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at h0
  have hall_null : volume ({τ ∈ Icc t T | deriv y τ ≠ u_mk τ} ∪
      ⋃ i : Fin M, {τ ∈ Icc t T | Λ i (τ, y τ, deriv y τ) ≠ f_mk i τ}) = 0 :=
    measure_union_null hne_null (measure_iUnion_null hf_ne_null)
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hall_null
  have hpiece_ex : ∀ i : Fin M, ∃ (r ρ₀ : ℝ) (J Jc : Set ℝ),
      0 < r ∧ 0 < ρ₀ ∧ MeasurableSet J ∧ MeasurableSet Jc ∧ J ⊆ Icc t T ∧ Jc ⊆ Icc t T ∧
      (∀ τ ∈ Icc t T, τ ∈ J ∨ τ ∈ Jc) ∧
      (0 < M → (volume Jc).toReal < ((1 - θ) / (2 * (M : ℝ))) * (T - t)) ∧
      (∀ τ ∈ J, ∀ hτ_eq : Λ i (τ, y τ, deriv y τ) = f_mk i τ,
        ENNReal.ofReal ρ₀ ≤
          setDistLike velDistLike (τ, y τ, deriv y τ) (ambientDomCompl t T (Λ i)) ∧
          Λ i (τ, y τ, deriv y τ) < ⊤) := by
    intro i
    rcases hDom i with hReal | hL
    · refine ⟨1, 1, Icc t T, ∅, zero_lt_one, zero_lt_one, measurableSet_Icc, MeasurableSet.empty,
        Subset.rfl, empty_subset _, fun _ hτ ↦ Or.inl hτ, fun hM ↦ ?_, fun τ hτ _ ↦ ?_⟩
      · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        simp only [measure_empty, ENNReal.toReal_zero]
        positivity
      · have hemp : ambientDomCompl t T (Λ i) = ∅ := by
          ext ω; simp only [mem_ambientDomCompl_iff, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact (hReal ω.1 h1 ω.2.1 ω.2.2).ne h2
        rw [setDistLike_apply, hemp, image_empty, sInf_empty]
        exact ⟨le_top, hReal τ hτ _ _⟩
    · have hLu : TendstoTopAtDomBoundary t T (Λ i) velDistLike (Icc t T ×ˢ (y '' Icc t T)) :=
        hL.to_velDistLike (hd i)
      let L_val : ℝ := (∫⁻ s in Icc t T, Λ i (s, y s, deriv y s)).toReal
      let Mpos : ℝ := max (M : ℝ) 1
      let r : ℝ := (L_val + 1) / (((1 - θ) / (2 * Mpos)) * (T - t)) + 1
      have hr_pos : 0 < r := by
        have : 0 ≤ L_val := ENNReal.toReal_nonneg
        have : 0 < Mpos := zero_lt_one.trans_le (le_max_right _ _)
        dsimp [r]; positivity
      obtain ⟨ρ₀, hρ₀_pos, hρ₀_bound⟩ := tendstoTopAtDomBoundary_iff.mp hLu r hr_pos
      let J := {τ ∈ Icc t T | f_mk i τ < ENNReal.ofReal r}
      let Jc := {τ ∈ Icc t T | ENNReal.ofReal r ≤ f_mk i τ}
      have hJ_meas : MeasurableSet J :=
        measurableSet_Icc.inter (measurableSet_lt (hf_meas i) measurable_const)
      have hJc_meas : MeasurableSet Jc :=
        measurableSet_Icc.inter (measurableSet_le measurable_const (hf_meas i))
      refine ⟨r, ρ₀, J, Jc, hr_pos, hρ₀_pos, hJ_meas, hJc_meas, fun _ h ↦ h.1, fun _ h ↦ h.1,
        fun τ hτ ↦ ?_, fun hM ↦ ?_, fun τ hτ hτ_f ↦ ?_⟩
      · by_cases hf : f_mk i τ < ENNReal.ofReal r
        · exact Or.inl ⟨hτ, hf⟩
        · exact Or.inr ⟨hτ, not_lt.mp hf⟩
      · have hMpos_eq : Mpos = (M : ℝ) := max_eq_left (by exact_mod_cast Nat.succ_le_of_lt hM)
        have hhalf_pos : 0 < ((1 - θ) / (2 * (M : ℝ))) * (T - t) := by
          have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          positivity
        have hL_div_r : L_val / r < ((1 - θ) / (2 * (M : ℝ))) * (T - t) := by
          rw [div_lt_iff₀ hr_pos]
          have h1 : (L_val + 1) / (((1 - θ) / (2 * (M : ℝ))) * (T - t)) < r := by
            dsimp [r]; rw [hMpos_eq]; linarith
          have h2 := (div_lt_iff₀ hhalf_pos).mp h1
          linarith
        have hmark : ENNReal.ofReal r * volume Jc ≤ ∫⁻ s in Icc t T, Λ i (s, y s, deriv y s) := by
          calc ENNReal.ofReal r * volume Jc
              = ∫⁻ _ in Jc, ENNReal.ofReal r := by rw [setLIntegral_const]
            _ ≤ ∫⁻ τ in Jc, f_mk i τ := setLIntegral_mono' hJc_meas fun _ h ↦ h.2
            _ ≤ ∫⁻ τ in Icc t T, f_mk i τ := lintegral_mono_set fun _ h ↦ h.1
            _ = ∫⁻ τ in Icc t T, Λ i (τ, y τ, deriv y τ) := lintegral_congr_ae (hf_ae i).symm
        have hreal := ENNReal.toReal_mono (hΛ_int i).ne hmark
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le] at hreal
        exact ((le_div_iff₀' hr_pos).mpr hreal).trans_lt hL_div_r
      · have hΛ_lt_r : Λ i (τ, y τ, deriv y τ) < ENNReal.ofReal r := hτ_f.symm ▸ hτ.2
        have hdom_τ : (τ, y τ, deriv y τ) ∈ effectiveDom t T (Λ i) :=
          mem_effectiveDom_iff.mpr ⟨hτ.1, hΛ_lt_r.trans ENNReal.ofReal_lt_top⟩
        refine ⟨?_, hΛ_lt_r.trans ENNReal.ofReal_lt_top⟩
        by_contra! hlt_d
        have hge := hρ₀_bound τ (y τ) (deriv y τ) hdom_τ hlt_d.le ⟨hτ.1, τ, hτ.1, rfl⟩
        exact (hΛ_lt_r.trans_le hge).false
  choose r_of ρ₀_of J_of Jc_of hr_pos hρ₀_pos hJ_meas hJc_meas hJ_sub hJc_sub hJ_union hJc_vol
    hJ_dist using hpiece_ex
  let ρ : ℝ := if hM : 0 < M then
    ((Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ ρ₀_of) / 2 else 1
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    split_ifs with hM
    · exact half_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ₀_pos i)
    · exact zero_lt_one
  have hρ_le : ∀ i : Fin M, 2 * ρ ≤ ρ₀_of i := by
    intro i
    dsimp [ρ]
    rw [dite_eq_left (Nat.pos_of_ne_zero (Fin.pos i).ne')]
    have hinf := Finset.inf'_le (f := ρ₀_of) (Finset.mem_univ i)
    linarith
  let μ : ℝ := max μ₀ (lam₁ / (lam₁ + ρ / 2))
  have hμ_ge_μ₀ : μ₀ ≤ μ := le_max_left _ _
  have hμ_ge_frac : lam₁ / (lam₁ + ρ / 2) ≤ μ := le_max_right _ _
  have hμ_pos : 0 < μ := hμ₀_pos.trans_le hμ_ge_μ₀
  have hμ_lt1 : μ < 1 := max_lt hμ₀_lt1 ((div_lt_one (by positivity)).mpr (by linarith))
  have hμ_shift : (μ⁻¹ - 1) * lam₁ ≤ ρ / 2 := by
    have h1 : lam₁ ≤ μ * (lam₁ + ρ / 2) := (div_le_iff₀ (by positivity)).mp hμ_ge_frac
    have h2 : μ⁻¹ * lam₁ ≤ lam₁ + ρ / 2 := (inv_mul_le_iff₀ hμ_pos).mpr (by linarith)
    linarith
  let δ : ℝ := min ((lam - lam₁) / lam₁) (μ * ρ / (2 * lam₁))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos (sub_pos.mpr hlam₁_lt) hlam₁_pos)
      (div_pos (mul_pos hμ_pos hρ_pos) (by positivity))
  have hδ_rho : ((1 + δ) * μ⁻¹ - 1) * lam₁ ≤ ρ := by
    have h1 : δ ≤ μ * ρ / (2 * lam₁) := min_le_right _ _
    have h2 : δ * (2 * lam₁) ≤ μ * ρ := (le_div_iff₀ (by positivity)).mp h1
    have h3 : δ * μ⁻¹ * lam₁ ≤ ρ / 2 := by
      rw [mul_comm δ μ⁻¹, mul_assoc]
      exact (inv_mul_le_iff₀ hμ_pos).mpr (by linarith)
    linarith
  let A := {τ ∈ Icc t T | ‖u_mk τ‖ < μ * lam₁}
  let J_all := Icc t T ∩ ⋂ i : Fin M, J_of i
  let Jc_all := ⋃ i : Fin M, Jc_of i
  let Ω₀ := (A ∩ J_all) \ N
  have hA_meas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_lt hu_sm.norm.measurable measurable_const)
  have hJ_all_meas : MeasurableSet J_all :=
    measurableSet_Icc.inter (MeasurableSet.iInter hJ_meas)
  have hΩ₀_meas : MeasurableSet Ω₀ := (hA_meas.inter hJ_all_meas).diff hN_meas
  have hΩ₀_sub : Ω₀ ⊆ Icc t T := fun _ h ↦ h.1.1.1
  have hJc_all_vol : (volume Jc_all).toReal < ((1 - θ) / 2) * (T - t) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [Jc_all, iUnion_of_empty, measure_empty, ENNReal.toReal_zero]
      linarith
    · have hsum_enn : volume Jc_all ≤ ∑ i : Fin M, volume (Jc_of i) :=
        (measure_iUnion_le _).trans (by rw [tsum_fintype])
      have hfin_i : ∀ i : Fin M, volume (Jc_of i) ≠ ⊤ := fun i ↦
        ((measure_mono (hJc_sub i)).trans_lt measure_Icc_lt_top).ne
      have hsum_fin : ∑ i : Fin M, volume (Jc_of i) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun i _ ↦ (hfin_i i).lt_top).ne
      have hsum_real := ENNReal.toReal_mono hsum_fin hsum_enn
      rw [ENNReal.toReal_sum fun i _ ↦ hfin_i i] at hsum_real
      have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      have hlt_sum : ∑ i : Fin M, (volume (Jc_of i)).toReal <
          ∑ _i : Fin M, ((1 - θ) / (2 * (M : ℝ))) * (T - t) :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hJc_vol i hM
      have hconst_sum : ∑ _i : Fin M, ((1 - θ) / (2 * (M : ℝ))) * (T - t) =
          ((1 - θ) / 2) * (T - t) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
        field_simp [hM_ne]
      exact hsum_real.trans_lt (hlt_sum.trans_eq hconst_sum)
  have hΩ₀_vol_pos : 0 < (volume Ω₀).toReal := by
    have hvol_eq : volume Ω₀ = volume (A ∩ J_all) := measure_sdiff_null hN_vol
    have hA_sub : A ⊆ (A ∩ J_all) ∪ Jc_all := by
      intro τ hτ
      by_cases hJ : τ ∈ J_all
      · exact Or.inl ⟨hτ, hJ⟩
      · refine Or.inr ?_
        by_contra hnot
        have hall : τ ∈ ⋂ i : Fin M, J_of i := mem_iInter.mpr fun i ↦ by
          rcases hJ_union i τ hτ.1 with hi | hic
          · exact hi
          · exact (hnot (mem_iUnion.mpr ⟨i, hic⟩)).elim
        exact hJ ⟨hτ.1, hall⟩
    have hA_fin : volume A ≠ ⊤ := ((measure_mono (fun _ h ↦ h.1 : A ⊆ Icc t T)).trans_lt
      measure_Icc_lt_top).ne
    have hAJ_fin : volume (A ∩ J_all) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt
      hA_fin.lt_top).ne
    have hJc_all_sub : Jc_all ⊆ Icc t T := iUnion_subset hJc_sub
    have hJc_all_fin : volume Jc_all ≠ ⊤ := ((measure_mono hJc_all_sub).trans_lt
      measure_Icc_lt_top).ne
    have hle_enn : volume A ≤ volume (A ∩ J_all) + volume Jc_all :=
      (measure_mono hA_sub).trans (measure_union_le _ _)
    have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAJ_fin, hJc_all_fin⟩) hle_enn
    rw [ENNReal.toReal_add hAJ_fin hJc_all_fin, ← hvol_eq] at hle_real
    linarith [hΩμ_vol μ hμ_ge_μ₀]
  have hΩ₀_vel : ∀ τ ∈ Ω₀, deriv y τ = u_mk τ ∧ ‖u_mk τ‖ < μ * lam₁ ∧
      ∀ i : Fin M,
        (τ, y τ, μ⁻¹ • deriv y τ) ∈ effectiveDom t T (Λ i) ∧
        (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) ∈ effectiveDom t T (Λ i) := by
    intro τ hτ
    have hτI : τ ∈ Icc t T := hτ.1.1.1
    have hτ_eq : deriv y τ = u_mk τ := by
      by_contra hne; exact hτ.2 (hN_sub (Or.inl ⟨hτI, hne⟩))
    have hτ_norm : ‖u_mk τ‖ < μ * lam₁ := hτ.1.1.2
    refine ⟨hτ_eq, hτ_norm, fun i ↦ ?_⟩
    have hτ_f : Λ i (τ, y τ, deriv y τ) = f_mk i τ := by
      by_contra hne; exact hτ.2 (hN_sub (Or.inr (mem_iUnion.mpr ⟨i, hτI, hne⟩)))
    have hτJ : τ ∈ J_of i := (mem_iInter.mp hτ.1.2.2) i
    obtain ⟨hdist_ρ₀, hΛ_fin⟩ := hJ_dist i τ hτJ hτ_f
    have hdom_τ : (τ, y τ, deriv y τ) ∈ effectiveDom t T (Λ i) :=
      mem_effectiveDom_iff.mpr ⟨hτI, hΛ_fin⟩
    have hdist_2ρ : ENNReal.ofReal (2 * ρ) ≤
        setDistLike velDistLike (τ, y τ, deriv y τ) (ambientDomCompl t T (Λ i)) :=
      (ENNReal.ofReal_le_ofReal (hρ_le i)).trans hdist_ρ₀
    have hdy_le : ‖deriv y τ‖ ≤ lam₁ := by
      rw [hτ_eq]; exact hτ_norm.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le)
    have hshift1 : ‖μ⁻¹ • deriv y τ - deriv y τ‖ ≤ 2 * ρ / 2 := by
      have heq : μ⁻¹ • deriv y τ - deriv y τ = (μ⁻¹ - 1) • deriv y τ := by rw [sub_smul, one_smul]
      have h1pos : 0 ≤ μ⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hμ_pos).mpr hμ_lt1.le)
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1pos]
      calc (μ⁻¹ - 1) * ‖deriv y τ‖ ≤ (μ⁻¹ - 1) * lam₁ := mul_le_mul_of_nonneg_left hdy_le h1pos
        _ ≤ ρ / 2 := hμ_shift
        _ ≤ 2 * ρ / 2 := by linarith
    have hshift2 : ‖(1 + δ) • (μ⁻¹ • deriv y τ) - deriv y τ‖ ≤ 2 * ρ / 2 := by
      have heq : (1 + δ) • (μ⁻¹ • deriv y τ) - deriv y τ = ((1 + δ) * μ⁻¹ - 1) • deriv y τ := by
        rw [smul_smul, sub_smul, one_smul]
      have hpos : 0 ≤ (1 + δ) * μ⁻¹ - 1 := by
        have h1 : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ_pos).mpr hμ_lt1.le
        nlinarith [hδ_pos]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
      calc ((1 + δ) * μ⁻¹ - 1) * ‖deriv y τ‖ ≤ ((1 + δ) * μ⁻¹ - 1) * lam₁ :=
            mul_le_mul_of_nonneg_left hdy_le hpos
        _ ≤ ρ := hδ_rho
        _ = 2 * ρ / 2 := by ring
    obtain ⟨hdom1, -⟩ := wellInside_shift_mem_and_dist isDistanceLikeOn_velDistLike
      hasVelTriangleOn_velDistLike (by positivity : 0 < 2 * ρ) hτI hdist_2ρ hshift1
    obtain ⟨hdom2, -⟩ := wellInside_shift_mem_and_dist isDistanceLikeOn_velDistLike
      hasVelTriangleOn_velDistLike (by positivity : 0 < 2 * ρ) hτI hdist_2ρ hshift2
    exact ⟨hdom1, hdom2⟩
  let y_cut : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ y (max t (min T τ))
  have hy_cut_cont : Continuous y_cut :=
    hy_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun τ ↦ ⟨le_max_left _ _, max_le htT (min_le_left _ _)⟩
  have hy_cut_eq : ∀ τ ∈ Icc t T, y_cut τ = y τ := fun τ hτ ↦ by
    dsimp [y_cut]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let h_term : Fin M → ℝ → ℝ≥0∞ := fun i τ ↦
    max (Λ i (τ, y_cut τ, (1 + δ) • (μ⁻¹ • u_mk τ))) (Λ i (τ, y_cut τ, μ⁻¹ • u_mk τ))
  let h_fn : ℝ → ℝ≥0∞ := fun τ ↦ Finset.univ.sup (fun i ↦ h_term i τ)
  have hh_meas : Measurable h_fn := by
    refine measurable_finset_sup_ennreal Finset.univ h_term fun i _ ↦ ?_
    have hΛ_meas := (isFactoredLagrangianOn_iff.mp (hBasic i)).1
    exact (hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
      ((hu_sm.measurable.const_smul μ⁻¹).const_smul (1 + δ))))).max
      (hΛ_meas.comp (measurable_id.prodMk (hy_cut_cont.measurable.prodMk
        (hu_sm.measurable.const_smul μ⁻¹))))
  let E : ℕ → Set ℝ := fun k ↦ {τ ∈ Ω₀ | h_fn τ ≤ (k : ℝ≥0∞)}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    hΩ₀_meas.inter (measurableSet_le hh_meas measurable_const)
  have hΩ₀_cov : Ω₀ ⊆ ⋃ k : ℕ, E k := by
    intro τ hτ
    obtain ⟨hτ_eq, -, hdom_i⟩ := hΩ₀_vel τ hτ
    have hh_lt : h_fn τ < ⊤ := by
      dsimp [h_fn]
      rw [Finset.sup_lt_iff bot_lt_top]
      intro i _
      dsimp [h_term]
      rw [hy_cut_eq τ (hΩ₀_sub hτ), ← hτ_eq]
      exact max_lt (mem_effectiveDom_iff.mp (hdom_i i).2).2
        (mem_effectiveDom_iff.mp (hdom_i i).1).2
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hh_lt.ne
    exact mem_iUnion.mpr ⟨k, hτ, hk.le⟩
  have hΩ₀_ne0 : volume Ω₀ ≠ 0 := fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hΩ₀_vol_pos
    exact lt_irrefl 0 hΩ₀_vol_pos
  have hk_ex : ∃ k : ℕ, volume (E k) ≠ 0 := by
    by_contra! hall
    exact hΩ₀_ne0 (measure_mono_null hΩ₀_cov (measure_iUnion_null hall))
  obtain ⟨k, hk_ne0⟩ := hk_ex
  let Ω : Set ℝ := E k
  have hΩ_meas : MeasurableSet Ω := hE_meas k
  have hΩ_sub : Ω ⊆ Icc t T := fun _ h ↦ hΩ₀_sub h.1
  have hΩ_fin : volume Ω ≠ ⊤ := ((measure_mono hΩ_sub).trans_lt measure_Icc_lt_top).ne
  have hΩ_vol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hk_ne0 hΩ_fin
  refine ⟨lam₁, μ, δ, (k : ℝ), Ω, hlam₁_pos, hB'_lam₁, hμ_pos, hμ_lt1, hδ_pos, Nat.cast_nonneg k,
    hΩ_meas, hΩ_sub, hΩ_vol_pos, fun τ hτ ↦ ?_⟩
  obtain ⟨hτ_eq, hτ_norm, hdom_i⟩ := hΩ₀_vel τ hτ.1
  refine ⟨hτ_eq, hτ_norm, fun i ↦ ?_⟩
  have hterm_le : h_term i τ ≤ ENNReal.ofReal (k : ℝ) := by
    have hle := (Finset.le_sup (f := fun j ↦ h_term j τ) (Finset.mem_univ i)).trans hτ.2
    simpa only [ENNReal.ofReal_natCast] using hle
  have h1_le : Λ i (τ, y τ, (1 + δ) • (μ⁻¹ • deriv y τ)) ≤ ENNReal.ofReal (k : ℝ) := by
    have h1 := (le_max_left _ _).trans hterm_le
    rwa [hy_cut_eq τ (hΩ_sub hτ), ← hτ_eq] at h1
  have h2_le : Λ i (τ, y τ, μ⁻¹ • deriv y τ) ≤ ENNReal.ofReal (k : ℝ) := by
    have h2 := (le_max_right _ _).trans hterm_le
    rwa [hy_cut_eq τ (hΩ_sub hτ), ← hτ_eq] at h2
  exact ⟨(mem_effectiveDom_iff.mp (hdom_i i).2).2,
    ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) h1_le,
    ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k) h2_le⟩

/-- Finite-sum extension of Theorem 3.2 Claim 2 (`twoEndpointTraj`): non-occurrence of the
Lavrentiev gap at `y` for `∑ i, Λ_i Ψ_i`. -/
theorem multiNoLavrentievGapAt_twoEndpointTraj {p t T : ℝ} {n M : ℕ}
    {Λ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : Fin M → ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {d : Fin M → (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {X Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (htT : t ≤ T) (hp : 1 ≤ p)
    (hBasic : ∀ i : Fin M, IsFactoredLagrangianOn t T (Λ i) (Ψ i))
    (hS : ∀ i : Fin M, HasConditionSOn p t T (Λ i))
    (hStruct : ∀ i : Fin M, HasStructurePropsOn t T (Λ i))
    (hd : ∀ i : Fin M, IsDistanceLikeOn t T (d i))
    (hy : y ∈ twoEndpointTraj p t T X Y S)
    (hFy : multiFactoredEnergy t T Λ Ψ y < ⊤)
    (hBΨ : ∀ i : Fin M, ∃ MΨ : ℝ, 0 ≤ MΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, Ψ i (s, z) ≤ ENNReal.ofReal MΨ)
    (hCΨ : ∀ i : Fin M, ∀ z ∈ y '' Icc t T, ContinuousOn (fun s ↦ Ψ i (s, z)) (Icc t T))
    (hPΨ : ∀ i : Fin M, ∃ mΨ : ℝ, 0 < mΨ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ENNReal.ofReal mΨ ≤ Ψ i (s, z))
    (hBw : ∀ i : Fin M, ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ s ∈ Icc t T, ∀ z ∈ y '' Icc t T, ∀ v,
        ‖v‖ ≤ ν₀ → (s, z, v) ∈ effectiveDom t T (Λ i) → (Λ i (s, z, v)).toReal ≤ M₀)
    (hB' : ∀ i : Fin M, ∃ lam : ℝ, (∫ s in Icc t T, ‖deriv y s‖) / (T - t) < lam ∧
      ∀ B, B ⊆ Icc t T ×ˢ ((y '' Icc t T) ×ˢ Metric.closedBall 0 lam) →
        IsWellInsideDom t T (Λ i) (d i) B → ∃ M_b : ℝ, ∀ ω ∈ B, (Λ i ω).toReal ≤ M_b)
    (hDom : ∀ i : Fin M, (∀ s ∈ Icc t T, ∀ z v, Λ i (s, z, v) < ⊤) ∨
      TendstoTopAtDomBoundary t T (Λ i) (d i) (Icc t T ×ˢ (y '' Icc t T))) :
    MultiNoLavrentievGapAt p t T Λ Ψ (twoEndpointTraj p t T X Y S) y := by
  obtain ⟨hyW, hy_t, hy_T, hy_img⟩ := mem_twoEndpointTraj_iff.mp hy
  rcases htT.eq_or_lt with rfl | hlt
  · rw [multiNoLavrentievGapAt_iff]
    refine ⟨fun _ _ ↦ y t, fun _ ↦ ?_, ?_, ?_⟩
    · have hlip : IsLipschitzCurveOn t t (fun _ ↦ y t) :=
        isLipschitzCurveOn_iff.mpr ⟨0, (LipschitzWith.const (y t)).lipschitzOnWith⟩
      refine ⟨hlip, mem_twoEndpointTraj_iff.mpr ⟨hlip.memW1pInterval le_rfl, hy_t, hy_T, ?_⟩⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hy_img ⟨t, left_mem_Icc.mpr le_rfl, rfl⟩
    · simp [multiFactoredEnergy_apply]
    · rw [tendstoInW1pInterval_iff]
      exact ⟨by simp, by simp⟩
  · have hsum_eq := multiFactoredEnergy_eq_sum_factoredEnergy htT hp hBasic hyW
    have hΛ_int :=
      lintegral_lagrangian_lt_top_of_multiFactoredEnergy_lt_top htT hp hBasic hyW hFy hPΨ
    obtain ⟨hy_ac, -⟩ := memW1pInterval_iff.mp hyW
    have hy_int := hyW.integrableOn_deriv hp htT
    let u_mk := hy_int.aestronglyMeasurable.mk (deriv y)
    have hu_sm : StronglyMeasurable u_mk := hy_int.aestronglyMeasurable.stronglyMeasurable_mk
    have hu_ae : deriv y =ᵐ[volume.restrict (Icc t T)] u_mk := hy_int.aestronglyMeasurable.ae_eq_mk
    obtain ⟨lam₁, μ, δ, M_b, Ω, hlam₁_pos, _, hμ_pos, hμ_lt1, hδ_pos, hM_nn, hΩ_meas, hΩ_sub,
      hΩ_vol_pos, hΩ_prop⟩ :=
      exists_common_twoEndpoint_slowdown_set hlt hp hBasic hd hyW hu_sm hu_ae hΛ_int hB' hDom
    let I_norm : ℝ := ∫ s in Icc t T, ‖deriv y s‖
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1
    let N₀ : ℝ := max lam₁ (I_norm / ((1 - μ) * (volume Ω).toReal))
    let ν : ℕ → ℝ := fun h ↦ N₀ + (h : ℝ) + 1
    have hν_ge_lam : ∀ h, lam₁ ≤ ν h := fun h ↦ by
      have h1 : lam₁ ≤ N₀ := le_max_left _ _
      dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hν_pos : ∀ h, 0 < ν h := fun h ↦ hlam₁_pos.trans_le (hν_ge_lam h)
    have hν_top : Tendsto ν atTop atTop :=
      Filter.tendsto_atTop_mono (fun h ↦ by
        have hN0 : 0 ≤ N₀ := hlam₁_pos.le.trans (le_max_left _ _)
        dsimp [ν]; linarith) tendsto_natCast_atTop_atTop
    let Sh : ℕ → Set ℝ := fun h ↦ {τ ∈ Icc t T | ν h < ‖u_mk τ‖}
    let ε : ℕ → ℝ := fun h ↦ ∫ τ in Sh h, (‖u_mk τ‖ / ν h - 1)
    have hε_bounds : ∀ h, 0 ≤ ε h ∧ ε h ≤ I_norm / ν h := fun h ↦ by
      have hp0 := reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
        MeasurableSet.empty (empty_subset _) (disjoint_empty _) (fun _ hτ ↦ False.elim hτ)
      exact ⟨hp0.2.2.2.1, hp0.2.2.2.2.1⟩
    have hε_div_le : ∀ h, ε h / (1 - μ) ≤ (volume Ω).toReal := fun h ↦ by
      have h1 : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ ν h := by
        have hN : I_norm / ((1 - μ) * (volume Ω).toReal) ≤ N₀ := le_max_right _ _
        dsimp [ν]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      have h2 : I_norm / ν h ≤ (1 - μ) * (volume Ω).toReal :=
        (div_le_iff₀ (hν_pos h)).mpr ((div_le_iff₀ (mul_pos h1μ_pos hΩ_vol_pos)).mp h1 |>.trans_eq
          (mul_comm _ _))
      exact (div_le_iff₀ h1μ_pos).mpr ((hε_bounds h).2.trans (h2.trans_eq (mul_comm _ _)))
    have hSig_ex : ∀ h, ∃ Sig : Set ℝ, MeasurableSet Sig ∧ Sig ⊆ Ω ∧
        (volume Sig).toReal = ε h / (1 - μ) := fun h ↦
      exists_measurable_subset_volume_eq htT hΩ_meas hΩ_sub
        (div_nonneg (hε_bounds h).1 h1μ_pos.le) (hε_div_le h)
    choose Sig hSig_meas hSig_subΩ hSig_vol_eq using hSig_ex
    have hSig_sub : ∀ h, Sig h ⊆ Icc t T := fun h ↦ (hSig_subΩ h).trans hΩ_sub
    have hSig_disj : ∀ h, Disjoint (Sh h) (Sig h) := fun h ↦
      Set.disjoint_left.mpr fun τ hτS hτSig ↦ by
        have hlt_u : ‖u_mk τ‖ < μ * lam₁ := (hΩ_prop τ (hSig_subΩ h hτSig)).2.1
        have hle_ν : μ * lam₁ ≤ ν h := (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le).trans
          (hν_ge_lam h)
        linarith [hτS.2]
    have hSig_speed : ∀ h, ∀ τ ∈ Sig h, ‖u_mk τ‖ ≤ μ * ν h := fun h τ hτ ↦
      (hΩ_prop τ (hSig_subΩ h hτ)).2.1.le.trans (mul_le_mul_of_nonneg_left (hν_ge_lam h) hμ_pos.le)
    have hSig_vol : Tendsto (fun h ↦ volume (Sig h)) atTop (𝓝 0) := by
      have hreal_zero : Tendsto (fun h ↦ (volume (Sig h)).toReal) atTop (𝓝 0) := by
        have hI_div_zero : Tendsto (fun h ↦ I_norm / ν h / (1 - μ)) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := I_norm)).div_atTop hν_top).div_const (1 - μ)
        refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun h ↦ ?_) hI_div_zero
        rw [hSig_vol_eq h]
        exact div_le_div_of_nonneg_right (hε_bounds h).2 h1μ_pos.le
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
      simp only [ENNReal.ofReal_zero] at hof
      refine hof.congr fun h ↦ ?_
      have hfin : volume (Sig h) ≠ ⊤ := ((measure_mono (hSig_sub h)).trans_lt measure_Icc_lt_top).ne
      exact ENNReal.ofReal_toReal hfin
    let w : ℕ → ℝ → ℝ := fun h ↦ reparamSpeed u_mk (Sh h) (Sig h) μ (ν h)
    let φ : ℕ → ℝ → ℝ := fun h ↦ reparamFromLeft t (w h)
    have hprops := fun h ↦ reparamSpeed_props htT hy_int hu_sm hu_ae hμ_lt1.le (hν_pos h)
      (hSig_meas h) (hSig_sub h) (hSig_disj h) (hSig_speed h)
    have hw_int : ∀ h, IntegrableOn (w h) (Icc t T) volume := fun h ↦ (hprops h).2.2.1
    have hw_total : ∀ h, (∫ τ in Icc t T, w h τ) = T - t := fun h ↦ by
      rw [(hprops h).2.2.2.2.2.2.1, hSig_vol_eq h]
      field_simp [h1μ_pos.ne']; ring
    have hφ_ac : ∀ h, AbsolutelyContinuousOnInterval (φ h) t T :=
      fun h ↦ absolutelyContinuousOnInterval_reparamFromLeft htT (hw_int h)
    have hφ_deriv : ∀ h, deriv (φ h) =ᵐ[volume.restrict (Icc t T)] w h :=
      fun h ↦ ae_deriv_reparamFromLeft htT (hw_int h)
    have hφ_ge : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv (φ h) τ := fun h ↦
      (hφ_deriv h).mono fun τ hτ ↦ hτ.symm ▸ (hprops h).2.2.2.2.2.2.2.2.1 τ
    have hφ_pos : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ h) τ := fun h ↦
      (hφ_ge h).mono fun _ hμτ ↦ hμ_pos.trans_le hμτ
    have hy_speed : ∀ h, ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν h * deriv (φ h) τ :=
      fun h ↦ by
        filter_upwards [(hprops h).2.2.2.2.2.2.2.2.2, hφ_deriv h] with τ h1 h2 using h2.symm ▸ h1
    have hφ_t : ∀ h, φ h t = t := fun h ↦ reparamFromLeft_self t (w h)
    have hφ_T : ∀ h, φ h T = T := fun h ↦ by
      dsimp [φ]
      rw [reparamFromLeft_apply, intervalIntegral.integral_of_le htT,
        ← integral_Icc_eq_integral_Ioc, hw_total h]
      ring
    have hφ_surj : ∀ h, Icc t T ⊆ Icc (φ h t) (φ h T) := fun h ↦ by rw [hφ_t h, hφ_T h]
    let ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ y ∘ reparamInvOn (φ h) t T
    have hySeq_mem : ∀ h,
        IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ twoEndpointTraj p t T X Y S := by
      intro h
      have hW := memW1pInterval_comp_reparamInvOn (p := p) htT htT hy_ac (hφ_ac h) hμ_pos
        (hν_pos h).le (hφ_ge h) (hy_speed h) (hφ_surj h)
      obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT (hφ_ac h) (hφ_pos h)
      have hψt : reparamInvOn (φ h) t T t = t := by
        have h1 := hinv.1 (left_mem_Icc.mpr htT); rwa [hφ_t h] at h1
      have hψT : reparamInvOn (φ h) t T T = T := by
        have h1 := hinv.1 (right_mem_Icc.mpr htT); rwa [hφ_T h] at h1
      exact ⟨hW.1, mem_twoEndpointTraj_iff.mpr ⟨hW.2.1,
        show y (reparamInvOn (φ h) t T t) = X by rw [hψt, hy_t],
        show y (reparamInvOn (φ h) t T T) = Y by rw [hψT, hy_T], hW.2.2.2.trans hy_img⟩⟩
    rw [multiNoLavrentievGapAt_iff]
    refine ⟨ySeq, hySeq_mem, ?_, ?_⟩
    · have hcongr : (fun h ↦ multiFactoredEnergy t T Λ Ψ (ySeq h)) =
          fun h ↦ ∑ i : Fin M, factoredEnergy t T (Λ i) (Ψ i) (ySeq h) := by
        ext h
        exact multiFactoredEnergy_eq_sum_factoredEnergy htT hp hBasic
          (mem_twoEndpointTraj_iff.mp (hySeq_mem h).2).1
      rw [hcongr, hsum_eq]
      refine (limsup_finset_sum_le Finset.univ
        (fun i h ↦ factoredEnergy t T (Λ i) (Ψ i) (ySeq h))).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact factoredEnergy_reparam_bound htT hp (hBasic i) (hS i) (hStruct i) hyW hu_sm hu_ae
        (hΛ_int i) (hBΨ i) (hCΨ i) (hBw i) hμ_pos hμ_lt1.le hδ_pos hM_nn hlam₁_pos hν_ge_lam
        hν_top hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol (fun hμ1 ↦ (hμ_lt1.ne hμ1).elim)
        (fun h τ hτ ↦ ((hΩ_prop τ (hSig_subΩ h hτ)).2.2 i).1)
        (fun h τ hτ ↦ ((hΩ_prop τ (hSig_subΩ h hτ)).2.2 i).2.1)
        (fun h τ hτ ↦ ((hΩ_prop τ (hSig_subΩ h hτ)).2.2 i).2.2)
        (fun h τ hτ ↦ by
          have hpτ := hΩ_prop τ (hSig_subΩ h hτ)
          rw [hpτ.1]
          exact hpτ.2.1.le.trans (mul_le_of_le_one_left hlam₁_pos.le hμ_lt1.le))
        hφ_ac hφ_deriv hφ_surj (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)
    · exact tendstoInW1pInterval_reparam htT hp hyW hu_sm hu_ae hμ_pos hμ_lt1.le hν_pos hν_top
        hSig_meas hSig_sub hSig_disj hSig_speed hSig_vol hφ_ac hφ_deriv hφ_surj
        (fun h τ hτ ↦ abs_reparamFromLeft_sub_self_le (hw_int h) hτ)

end MultiTwoEndpoint

end Papers.arxiv_2201_07222
