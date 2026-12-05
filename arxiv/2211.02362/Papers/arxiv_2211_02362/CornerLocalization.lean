module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. B. Drissi, S. Lounis, E. H. Saidi,
   "Higher order topological matter and fractional chiral states", arXiv:2211.02362 (v1),
   https://arxiv.org/abs/2211.02362, DOI: https://doi.org/10.1140/epjp/s13360-022-02975-2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02362.CornerZeroModes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Corner Zero Mode Delta Localization Limit

Formalizes Section 4.2.2 (`L1192-1196`) of L. B. Drissi, S. Lounis, and E. H. Saidi, *Higher
order topological matter and fractional chiral states* (`arXiv:2211.02362v1`): as the inverse
decay lengths grow (`(n + 1 : ℝ) • m₀`, `m_i → ∞`), the `L²`-normalized density of
`normalizedCornerState` concentrates weakly at the corner `r₀` (`δ₃(r - r₀)`).

## Main declarations

- `tendsto_integral_normalizedCornerState_mul`: weak `δ₃(r - r₀)` localization theorem showing
  `∫_{O} ‖normalizedCornerState ((n + 1) • m₀) r₀ Ω r‖² φ r → (star Ω ⬝ᵥ Ω).re * φ r₀`.
- `exists_tendsto_integral_normalizedCornerState_mul_witness`: unconditional joint-hypothesis
  non-degenerate witness for `tendsto_integral_normalizedCornerState_mul`.

## Source correspondence

- `1Manuscript.tex`: Section 4.2.2, `L1192-1196`.

## Formalization notes

See `Papers/arxiv-2211.02362/README.md` (`## Formalization Notes`)
for the limit direction `m_i → ∞` vs. `m_i → 0` (`L1192-1196`).
-/

public section

namespace Papers.arxiv_2211_02362

open Matrix Complex MeasureTheory Set Filter
open scoped Topology

section CornerLocalization

private lemma tail_octant_integral_le {m r₀ : Fin 3 → ℝ} (hm : ∀ i : Fin 3, m i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) :
    (∫ r in spatialOctant (fun j ↦ Real.sign (m j)) r₀ ∩ {r | δ ≤ |r i - r₀ i|},
      (8 * |m 0 * m 1 * m 2|) * Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j))) ≤
      Real.exp (-2 * |m i| * δ) := by
  let O := spatialOctant (fun j ↦ Real.sign (m j)) r₀
  let S_i : Set ℝ := octantRay (Real.sign (m i)) (r₀ i) ∩ {x : ℝ | δ ≤ |x - r₀ i|}
  have hSi_meas : MeasurableSet S_i :=
    (measurableSet_octantRay _ _).inter (measurableSet_le measurable_const
      (measurable_id.sub measurable_const).norm)
  have hpos : ∀ j : Fin 3, 0 < Real.sign (m j) * m j := fun j ↦ by
    rcases lt_trichotomy (m j) 0 with h | h | h
    · rw [Real.sign_of_neg h]; nlinarith
    · exact absurd h (hm j)
    · rw [Real.sign_of_pos h]; nlinarith
  have hw_int : IntegrableOn
      (fun r : Fin 3 → ℝ ↦ (8 * |m 0 * m 1 * m 2|) *
        Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j))) O :=
    (integrableOn_exp_octant_of_pos hpos).const_mul _
  let B : Fin 3 → Set ℝ := fun j ↦ if j = i then S_i else octantRay (Real.sign (m j)) (r₀ j)
  have hB_meas : ∀ j : Fin 3, MeasurableSet (B j) := fun j ↦ by
    dsimp only [B]; split_ifs
    · exact hSi_meas
    · exact measurableSet_octantRay _ _
  have h_sub : O ∩ {r | δ ≤ |r i - r₀ i|} ⊆ Set.univ.pi B := fun r hr j _ ↦ by
    have hmem : ∀ k : Fin 3, r k ∈ octantRay (Real.sign (m k)) (r₀ k) := fun k ↦
      (mem_octantRay_iff _ _ _).mpr ((mem_spatialOctant_iff _ _ _).mp hr.1 k)
    dsimp only [B]; split_ifs with hji
    · rw [hji]; exact ⟨hmem i, hr.2⟩
    · exact hmem j
  have h_box_int : IntegrableOn
      (fun r : Fin 3 → ℝ ↦ (8 * |m 0 * m 1 * m 2|) *
        Real.exp (-2 * ∑ j : Fin 3, m j * (r j - r₀ j))) (Set.univ.pi B) :=
    hw_int.mono_set fun r hr ↦ (mem_spatialOctant_iff _ _ _).mpr fun j ↦ by
      have hrj := hr j (mem_univ j); dsimp only [B] at hrj; split_ifs at hrj with hji
      · subst hji; exact (mem_octantRay_iff _ _ _).mp hrj.1
      · exact (mem_octantRay_iff _ _ _).mp hrj
  refine (setIntegral_mono_set h_box_int
    (ae_of_all _ fun r ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    h_sub.eventuallySubset).trans_eq ?_
  rw [integral_const_mul, integral_pi_box_exp m r₀ B hB_meas]
  have hfactor : ∀ j : Fin 3,
      (∫ x : ℝ in B j, Real.exp (-2 * m j * (x - r₀ j))) =
      if j = i then Real.exp (-2 * |m i| * δ) / (2 * |m i|) else 1 / (2 * |m j|) := by
    intro j; dsimp only [B]; split_ifs with hji
    · subst hji
      rcases lt_trichotomy (m j) 0 with hm_neg | hm_zero | hm_pos
      · have hsign_neg : Real.sign (m j) = -1 := Real.sign_of_neg hm_neg
        have hSi_eq : S_i = Iic (r₀ j - δ) := by
          ext x
          simp only [S_i, hsign_neg, octantRay_eq_Iio (by norm_num : (-1 : ℝ) < 0),
            mem_inter_iff, mem_Iio, mem_Iic, mem_ofPred_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
          · rw [abs_of_neg (sub_neg.mpr h1), neg_sub, le_sub_iff_add_le, add_comm] at h2
            rw [le_sub_iff_add_le]; linarith
          · rw [le_sub_iff_add_le] at h
            have hlt : x < r₀ j := by linarith
            refine ⟨hlt, ?_⟩
            rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, le_sub_iff_add_le, add_comm]; linarith
        rw [hSi_eq, ← setIntegral_congr_set Iio_ae_eq_Iic,
          ← octantRay_eq_Iio (by norm_num : (-1 : ℝ) < 0)]
        have heq : (∫ x : ℝ in octantRay (-1) (r₀ j - δ), Real.exp (-2 * m j * (x - r₀ j))) =
            ∫ x : ℝ in octantRay (-1) (r₀ j - δ),
              Real.exp (-2 * |m j| * δ) * Real.exp (-2 * m j * (x - (r₀ j - δ))) :=
          setIntegral_congr_fun (measurableSet_octantRay _ _) fun x _ ↦ by
            rw [← Real.exp_add, abs_of_neg hm_neg]; congr 1; ring
        rw [heq, integral_const_mul,
          integral_exp_octantRay (by linarith : 0 < (-1 : ℝ) * m j), mul_one_div]
      · exact absurd hm_zero (hm j)
      · have hsign_pos : Real.sign (m j) = 1 := Real.sign_of_pos hm_pos
        have hSi_eq : S_i = Ici (r₀ j + δ) := by
          ext x
          simp only [S_i, hsign_pos, octantRay_eq_Ioi (by norm_num : (0 : ℝ) < 1),
            mem_inter_iff, mem_Ioi, mem_Ici, mem_ofPred_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
          · rw [abs_of_pos (sub_pos.mpr h1), le_sub_iff_add_le, add_comm] at h2; linarith
          · have hgt : r₀ j < x := by linarith
            refine ⟨hgt, ?_⟩
            rw [abs_of_pos (sub_pos.mpr hgt), le_sub_iff_add_le, add_comm]; linarith
        rw [hSi_eq, ← setIntegral_congr_set Ioi_ae_eq_Ici,
          ← octantRay_eq_Ioi (by norm_num : (0 : ℝ) < 1)]
        have heq : (∫ x : ℝ in octantRay 1 (r₀ j + δ), Real.exp (-2 * m j * (x - r₀ j))) =
            ∫ x : ℝ in octantRay 1 (r₀ j + δ),
              Real.exp (-2 * |m j| * δ) * Real.exp (-2 * m j * (x - (r₀ j + δ))) :=
          setIntegral_congr_fun (measurableSet_octantRay _ _) fun x _ ↦ by
            rw [← Real.exp_add, abs_of_pos hm_pos]; congr 1; ring
        rw [heq, integral_const_mul,
          integral_exp_octantRay (by linarith : 0 < (1 : ℝ) * m j), mul_one_div]
    · exact integral_exp_octantRay (hpos j)
  simp_rw [hfactor]
  have hm0 : m 0 ≠ 0 := hm 0
  have hm1 : m 1 ≠ 0 := hm 1
  have hm2 : m 2 ≠ 0 := hm 2
  fin_cases i <;> simp [Fin.prod_univ_three, abs_mul] <;> field_simp <;> ring

private theorem setIntegral_union_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfs : IntegrableOn f s μ) (hft : IntegrableOn f t μ) :
    (∫ x in s ∪ t, f x ∂μ) ≤ (∫ x in s, f x ∂μ) + (∫ x in t, f x ∂μ) := by
  rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (ht.diff hs)
    hfs (hft.mono_set sdiff_subset)]
  exact add_le_add_right
    (setIntegral_mono_set hft (ae_of_all _ hf_nonneg) sdiff_subset.eventuallySubset) _

/-- Weak `δ₃` localization limit: as the inverse decay lengths `(n + 1 : ℝ) • m₀` grow
(`n → ∞`), the `L²` density of `normalizedCornerState` concentrates weakly at the corner `r₀`
(`L1192-1196`). -/
theorem tendsto_integral_normalizedCornerState_mul {m₀ r₀ : Fin 3 → ℝ}
    (hm₀ : ∀ i : Fin 3, m₀ i ≠ 0) (Ω : SpinorVec) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ_cont : ContinuousAt φ r₀) (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ r, |φ r| ≤ M) :
    Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun i ↦ Real.sign (m₀ i)) r₀,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ) • m₀) r₀ Ω r) : SpinorSpace)‖ ^ 2 *
          φ r)
      atTop (nhds ((star Ω ⬝ᵥ Ω).re * φ r₀)) := by
  let O := spatialOctant (fun i ↦ Real.sign (m₀ i)) r₀
  have hO_meas : MeasurableSet O := measurableSet_spatialOctant _ _
  let w : ℕ → (Fin 3 → ℝ) → ℝ := fun n r ↦
    (8 * |((n + 1 : ℝ) * m₀ 0) * ((n + 1 : ℝ) * m₀ 1) * ((n + 1 : ℝ) * m₀ 2)|) *
      Real.exp (-2 * ∑ i : Fin 3, ((n + 1 : ℝ) * m₀ i) * (r i - r₀ i))
  have hw_nonneg : ∀ n r, 0 ≤ w n r := fun n r ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  have hsign : ∀ n : ℕ, (fun i : Fin 3 ↦ Real.sign (((n + 1 : ℝ) • m₀) i)) =
      (fun i : Fin 3 ↦ Real.sign (m₀ i)) := fun n ↦ funext fun i ↦ by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases lt_trichotomy (m₀ i) 0 with h | h | h
    · simp [Pi.smul_apply, smul_eq_mul, Real.sign_of_neg h,
        Real.sign_of_neg (mul_neg_of_pos_of_neg hn h)]
    · exact absurd h (hm₀ i)
    · simp [Pi.smul_apply, smul_eq_mul, Real.sign_of_pos h, Real.sign_of_pos (mul_pos hn h)]
  have hw_int : ∀ n : ℕ, IntegrableOn (w n) O := fun n ↦ by
    have hn : (0 : ℝ) < n + 1 := by positivity
    refine (integrableOn_exp_octant_of_pos fun i ↦ ?_).const_mul _
    rcases lt_trichotomy (m₀ i) 0 with h | h | h
    · rw [Real.sign_of_neg h]
      exact mul_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) (mul_neg_of_pos_of_neg hn h)
    · exact absurd h (hm₀ i)
    · rw [Real.sign_of_pos h]
      exact mul_pos (by norm_num : (0 : ℝ) < 1) (mul_pos hn h)
  have hunit_spinor : (star (fun _ : SpinorIdx ↦ (1 / Real.sqrt 8 : ℂ)) ⬝ᵥ
      (fun _ : SpinorIdx ↦ (1 / Real.sqrt 8 : ℂ))) = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, one_div, Complex.conj_ofReal,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Finset.sum_const, Finset.card_univ,
      card_spinorIdx, nsmul_eq_mul]
    norm_cast
    calc (8 : ℝ) * ((Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹)
        = 8 * (Real.sqrt 8 * Real.sqrt 8)⁻¹ := by ring
      _ = 8 * 8⁻¹ := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 1 := by norm_num
  have hw_one : ∀ n : ℕ, (∫ r in O, w n r) = 1 := fun n ↦ by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h0 := integral_normalizedCornerState_norm_sq (m := (n + 1 : ℝ) • m₀) (r₀ := r₀)
      (Ω := fun _ : SpinorIdx ↦ (1 / Real.sqrt 8 : ℂ))
      (by simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn.ne' (hm₀ 0))
            (mul_ne_zero hn.ne' (hm₀ 1))) (mul_ne_zero hn.ne' (hm₀ 2)))
      hunit_spinor
    rw [hsign n] at h0
    refine Eq.trans ?_ h0
    refine setIntegral_congr_fun hO_meas fun r _ ↦ ?_
    rw [norm_sq_normalizedCornerState, norm_sq_evanescentWave, hunit_spinor, Complex.one_re,
      mul_one]
    rfl
  have hrewrite : ∀ n : ℕ,
      (∫ r in O,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ) • m₀) r₀ Ω r) : SpinorSpace)‖ ^ 2 *
          φ r) = (star Ω ⬝ᵥ Ω).re * (∫ r in O, w n r * φ r) := fun n ↦ by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hO_meas fun r _ ↦ ?_
    rw [norm_sq_normalizedCornerState, norm_sq_evanescentWave]
    simp only [w, Pi.smul_apply, smul_eq_mul]
    ring
  rw [funext hrewrite]
  refine Tendsto.const_mul _ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  let B : Set (Fin 3 → ℝ) := Metric.ball r₀ δ
  have hM : 0 ≤ M := (abs_nonneg (φ r₀)).trans (hφ_bdd r₀)
  have htail : Tendsto (fun n : ℕ ↦
      (2 * M + 1) * ∑ i : Fin 3, Real.exp (-2 * ((n + 1 : ℝ) * |m₀ i|) * δ))
      atTop (nhds 0) := by
    have hterm : ∀ i : Fin 3,
        Tendsto (fun n : ℕ ↦ Real.exp (-2 * ((n + 1 : ℝ) * |m₀ i|) * δ)) atTop (nhds 0) :=
      fun i ↦ by
      have hm_abs : 0 < |m₀ i| := abs_pos.mpr (hm₀ i)
      have hrate : 0 < 2 * |m₀ i| * δ := by positivity
      have hlin : Tendsto (fun n : ℕ ↦ -(2 * |m₀ i| * δ) * (n + 1 : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      convert Real.tendsto_exp_atBot.comp hlin using 1
      ext n; dsimp; ring_nf
    have hsum : Tendsto (fun n : ℕ ↦
        ∑ i : Fin 3, Real.exp (-2 * ((n + 1 : ℝ) * |m₀ i|) * δ)) atTop (nhds 0) := by
      simp_rw [Fin.sum_univ_three]
      simpa using ((hterm 0).add (hterm 1)).add (hterm 2)
    simpa using hsum.const_mul (2 * M + 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have h_wφ_int : IntegrableOn (fun r ↦ w n r * φ r) O :=
    ((hw_int n).mul_const M).mono'
      ((hw_int n).aestronglyMeasurable.mul hφ_meas.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hO_meas fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg n r)]
        exact mul_le_mul_of_nonneg_left (hφ_bdd r) (hw_nonneg n r))
  have h_diff_eq : (∫ r in O, w n r * φ r) - φ r₀ = ∫ r in O, w n r * (φ r - φ r₀) := by
    have h_eq : (fun r ↦ w n r * (φ r - φ r₀)) = (fun r ↦ w n r * φ r - φ r₀ * w n r) :=
      funext fun r ↦ by ring
    rw [h_eq, integral_sub h_wφ_int ((hw_int n).const_mul (φ r₀)), integral_const_mul,
      hw_one n, mul_one]
  have h_abs_le : |(∫ r in O, w n r * φ r) - φ r₀| ≤ ∫ r in O, w n r * |φ r - φ r₀| := by
    rw [h_diff_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun hO_meas fun r _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg n r)]
  have h_abs_int : IntegrableOn (fun r ↦ w n r * |φ r - φ r₀|) O :=
    ((hw_int n).mul_const (2 * M)).mono'
      ((hw_int n).aestronglyMeasurable.mul
        (hφ_meas.sub measurable_const).norm.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hO_meas fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg n r), abs_abs]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg n r)
        calc |φ r - φ r₀| ≤ |φ r| + |φ r₀| := abs_sub _ _
          _ ≤ M + M := add_le_add (hφ_bdd r) (hφ_bdd r₀)
          _ = 2 * M := by ring)
  have h_split : (∫ r in O, w n r * |φ r - φ r₀|) =
      (∫ r in O ∩ B, w n r * |φ r - φ r₀|) + (∫ r in O \ B, w n r * |φ r - φ r₀|) := by
    rw [← setIntegral_union disjoint_inf_sdiff (hO_meas.diff measurableSet_ball)
      (h_abs_int.mono_set inter_subset_left) (h_abs_int.mono_set sdiff_subset),
      inter_union_sdiff]
  have h_in_ball : (∫ r in O ∩ B, w n r * |φ r - φ r₀|) ≤ ε / 2 := by
    have h1 : (∫ r in O ∩ B, w n r * |φ r - φ r₀|) ≤ ∫ r in O ∩ B, w n r * (ε / 2) :=
      setIntegral_mono_on (h_abs_int.mono_set inter_subset_left)
        (((hw_int n).mono_set inter_subset_left).mul_const (ε / 2))
        (hO_meas.inter measurableSet_ball) fun r hr ↦
        mul_le_mul_of_nonneg_left (hδ hr.2).le (hw_nonneg n r)
    have h2 : (∫ r in O ∩ B, w n r * (ε / 2)) ≤ ∫ r in O, w n r * (ε / 2) :=
      setIntegral_mono_set ((hw_int n).mul_const (ε / 2))
        (ae_of_all _ fun r ↦ mul_nonneg (hw_nonneg n r) (half_pos hε).le)
        inter_subset_left.eventuallySubset
    have h2' : (∫ r in O, w n r * (ε / 2)) = ε / 2 := by
      rw [integral_mul_const, hw_one n, one_mul]
    exact h1.trans (h2.trans_eq h2')
  have h_out_ball : (∫ r in O \ B, w n r * |φ r - φ r₀|) ≤
      (2 * M + 1) * ∑ i : Fin 3, Real.exp (-2 * ((n + 1 : ℝ) * |m₀ i|) * δ) := by
    have h1 : (∫ r in O \ B, w n r * |φ r - φ r₀|) ≤ ∫ r in O \ B, w n r * (2 * M + 1) := by
      refine setIntegral_mono_on (h_abs_int.mono_set sdiff_subset)
        (((hw_int n).mono_set sdiff_subset).mul_const (2 * M + 1))
        (hO_meas.diff measurableSet_ball) fun r _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg n r)
      calc |φ r - φ r₀| ≤ |φ r| + |φ r₀| := abs_sub _ _
        _ ≤ M + M := add_le_add (hφ_bdd r) (hφ_bdd r₀)
        _ ≤ 2 * M + 1 := by linarith
    rw [integral_mul_const, mul_comm _ (2 * M + 1)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    let E : Fin 3 → Set (Fin 3 → ℝ) := fun i ↦ O ∩ {r | δ ≤ |r i - r₀ i|}
    have hE_meas : ∀ i : Fin 3, MeasurableSet (E i) := fun i ↦
      hO_meas.inter (measurableSet_le measurable_const
        ((measurable_pi_apply i).sub measurable_const).norm)
    have hE_int : ∀ i : Fin 3, IntegrableOn (w n) (E i) := fun i ↦
      (hw_int n).mono_set inter_subset_left
    have h_cover : O \ B ⊆ E 0 ∪ (E 1 ∪ E 2) := by
      intro r hr; by_contra hall; apply hr.2
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i; rw [Real.dist_eq]; refine lt_of_not_ge fun hge ↦ hall ?_
      fin_cases i
      · exact Or.inl ⟨hr.1, hge⟩
      · exact Or.inr (Or.inl ⟨hr.1, hge⟩)
      · exact Or.inr (Or.inr ⟨hr.1, hge⟩)
    have h_tail_i : ∀ i : Fin 3,
        (∫ r in E i, w n r) ≤ Real.exp (-2 * ((n + 1 : ℝ) * |m₀ i|) * δ) := by
      intro i
      have hti := tail_octant_integral_le (m := (n + 1 : ℝ) • m₀) (r₀ := r₀)
        (fun j ↦ mul_ne_zero hn_pos.ne' (hm₀ j)) hδ_pos i
      rw [hsign n] at hti
      convert hti using 2
      simp [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hn_pos]
    calc (∫ r in O \ B, w n r)
        ≤ ∫ r in E 0 ∪ (E 1 ∪ E 2), w n r :=
          setIntegral_mono_set ((hE_int 0).union ((hE_int 1).union (hE_int 2)))
            (ae_of_all _ (hw_nonneg n)) h_cover.eventuallySubset
      _ ≤ (∫ r in E 0, w n r) + ∫ r in E 1 ∪ E 2, w n r :=
          setIntegral_union_le (hw_nonneg n) (hE_meas 0) ((hE_meas 1).union (hE_meas 2))
            (hE_int 0) ((hE_int 1).union (hE_int 2))
      _ ≤ (∫ r in E 0, w n r) + ((∫ r in E 1, w n r) + (∫ r in E 2, w n r)) :=
          add_le_add_right
            (setIntegral_union_le (hw_nonneg n) (hE_meas 1) (hE_meas 2) (hE_int 1) (hE_int 2)) _
      _ ≤ ∑ i : Fin 3, Real.exp (-2 * ((n + 1 : ℝ) * |m₀ i|) * δ) := by
          rw [Fin.sum_univ_three]
          linarith [h_tail_i 0, h_tail_i 1, h_tail_i 2]
  have hN_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le))] at hN_n
  calc dist (∫ r in O, w n r * φ r) (φ r₀)
      = |(∫ r in O, w n r * φ r) - φ r₀| := Real.dist_eq _ _
    _ ≤ ∫ r in O, w n r * |φ r - φ r₀| := h_abs_le
    _ = (∫ r in O ∩ B, w n r * |φ r - φ r₀|) + (∫ r in O \ B, w n r * |φ r - φ r₀|) := h_split
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h_in_ball (h_out_ball.trans_lt hN_n)
    _ = ε := add_halves ε

/-- Explicit unconditional joint-hypothesis non-degenerate witness for
`tendsto_integral_normalizedCornerState_mul`. -/
theorem exists_tendsto_integral_normalizedCornerState_mul_witness :
    let m₀ : Fin 3 → ℝ := ![1, 2, 3]
    let r₀ : Fin 3 → ℝ := ![1, -1, 0]
    let Ω : SpinorVec := chargeEigenSpinor (fun _ ↦ false)
    let φ : (Fin 3 → ℝ) → ℝ := fun r ↦ Real.exp (-∑ i : Fin 3, (r i) ^ 2)
    (∀ i : Fin 3, m₀ i ≠ 0) ∧ ContinuousAt φ r₀ ∧ Measurable φ ∧ (∀ r, |φ r| ≤ 1) ∧
      (star Ω ⬝ᵥ Ω).re * φ r₀ = Real.exp (-2) ∧
      Tendsto (fun n : ℕ ↦
        ∫ r in spatialOctant (fun i ↦ Real.sign (m₀ i)) r₀,
          ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ) • m₀) r₀ Ω r) : SpinorSpace)‖ ^ 2 *
            φ r)
        atTop (nhds ((star Ω ⬝ᵥ Ω).re * φ r₀)) := by
  intro m₀ r₀ Ω φ
  have hm₀ : ∀ i : Fin 3, m₀ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [m₀]
  have hφ_cont : Continuous φ := by
    have hg : Continuous fun r : Fin 3 → ℝ ↦ -∑ i : Fin 3, (r i) ^ 2 := by
      simp_rw [Fin.sum_univ_three]
      exact ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
        ((continuous_apply 2).pow 2)).neg
    exact Real.continuous_exp.comp hg
  have hφ_bdd : ∀ r : Fin 3 → ℝ, |φ r| ≤ 1 := fun r ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr ?_
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i))
  have hval : (star Ω ⬝ᵥ Ω).re * φ r₀ = Real.exp (-2) := by
    have hdot : (star Ω ⬝ᵥ Ω).re = 1 := by
      simp [Ω, dotProduct_star_chargeEigenSpinor]
    have hr₀ : ∑ i : Fin 3, (r₀ i) ^ 2 = 2 := by
      simp [r₀, Fin.sum_univ_three]
      norm_num
    rw [hdot, one_mul]
    simp [φ, hr₀]
  exact ⟨hm₀, hφ_cont.continuousAt, hφ_cont.measurable, hφ_bdd, hval,
    tendsto_integral_normalizedCornerState_mul hm₀ Ω hφ_cont.continuousAt hφ_cont.measurable hφ_bdd⟩

end CornerLocalization

end Papers.arxiv_2211_02362
