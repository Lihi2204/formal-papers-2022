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
decay lengths diverge independently (`|m_x|, |m_y|, |m_z| → ∞` within a fixed sign octant), the
`L²`-normalized density of `normalizedCornerState` concentrates weakly at the corner `r₀`
(`δ₃(r - r₀)`).

## Main declarations

- `tendsto_integral_normalizedCornerState_mul`: general weak `δ₃(r - r₀)` localization theorem
  along any filter `l` where `0 < s i * m a i` eventually and `|m a i| → ∞` independently for each
  `i : Fin 3`.
- `tendsto_integral_normalizedCornerState_mul_independent`: specialization to the product-like
  filter `⨅ i : Fin 3, Filter.comap (fun m : Fin 3 → ℝ ↦ s i * m i) atTop` on `Fin 3 → ℝ`.
- `tendsto_integral_normalizedCornerState_mul_ray`: uniform scaling ray `(n + 1 : ℝ) • m₀`.
- `exists_tendsto_integral_normalizedCornerState_mul_witness`: unconditional joint-hypothesis
  non-degenerate witness for `tendsto_integral_normalizedCornerState_mul_independent`.

## Source correspondence

- `1Manuscript.tex`: Section 4.2.2, `L1192-1196`.

## Formalization notes

See `README.md` (`## Formalization Notes`)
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

private lemma spatialOctant_sign_eq_of_mul_pos {s m r₀ : Fin 3 → ℝ}
    (hsm : ∀ i : Fin 3, 0 < s i * m i) :
    spatialOctant (fun i ↦ Real.sign (m i)) r₀ = spatialOctant s r₀ := by
  ext r
  simp only [mem_spatialOctant_iff]
  refine forall_congr' fun i ↦ ?_
  have hsi_ne : s i ≠ 0 := left_ne_zero_of_mul (hsm i).ne'
  rcases lt_trichotomy (s i) 0 with hs_neg | hs_zero | hs_pos
  · have hm_neg : m i < 0 := by nlinarith [hsm i]
    rw [Real.sign_of_neg hm_neg]
    constructor <;> intro h
    · exact mul_pos_of_neg_of_neg hs_neg (by nlinarith)
    · exact mul_pos_of_neg_of_neg (by norm_num) (by nlinarith)
  · exact absurd hs_zero hsi_ne
  · have hm_pos : 0 < m i := by nlinarith [hsm i]
    rw [Real.sign_of_pos hm_pos]
    constructor <;> intro h
    · exact mul_pos hs_pos (by nlinarith)
    · exact mul_pos (by norm_num) (by nlinarith)

private lemma mul_sign_pos_of_mul_pos {s m : Fin 3 → ℝ}
    (hsm : ∀ i : Fin 3, 0 < s i * m i) (i : Fin 3) :
    0 < s i * m i := hsm i

/-- Weak `δ₃` localization limit: whenever the inverse decay lengths `m a` eventually lie in the
octant `s` (`0 < s_i m_i`) and each `|m_i| → ∞` independently along filter `l`, the `L²` density
of `normalizedCornerState` concentrates weakly at the corner `r₀` (`L1192-1196`). -/
theorem tendsto_integral_normalizedCornerState_mul {α : Type*} {l : Filter α}
    {m : α → Fin 3 → ℝ} {s r₀ : Fin 3 → ℝ}
    (hm_pos : ∀ᶠ a in l, ∀ i : Fin 3, 0 < s i * m a i)
    (hm_tendsto : ∀ i : Fin 3, Tendsto (fun a ↦ |m a i|) l atTop)
    (Ω : SpinorVec) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ_cont : ContinuousAt φ r₀) (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ r, |φ r| ≤ M) :
    Tendsto (fun a ↦
      ∫ r in spatialOctant s r₀,
        ‖(WithLp.toLp 2 (normalizedCornerState (m a) r₀ Ω r) : SpinorSpace)‖ ^ 2 * φ r)
      l (nhds ((star Ω ⬝ᵥ Ω).re * φ r₀)) := by
  let O := spatialOctant s r₀
  have hO_meas : MeasurableSet O := measurableSet_spatialOctant _ _
  let w : α → (Fin 3 → ℝ) → ℝ := fun a r ↦
    (8 * |m a 0 * m a 1 * m a 2|) * Real.exp (-2 * ∑ i : Fin 3, m a i * (r i - r₀ i))
  have hw_nonneg : ∀ a r, 0 ≤ w a r := fun a r ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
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
  have hev_rewrite : ∀ᶠ a in l,
      (∫ r in O, ‖(WithLp.toLp 2 (normalizedCornerState (m a) r₀ Ω r) : SpinorSpace)‖ ^ 2 * φ r) =
        (star Ω ⬝ᵥ Ω).re * (∫ r in O, w a r * φ r) := by
    refine Eventually.of_forall fun a ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hO_meas fun r _ ↦ ?_
    rw [norm_sq_normalizedCornerState, norm_sq_evanescentWave]
    simp only [w]
    ring
  rw [tendsto_congr' hev_rewrite]
  refine Tendsto.const_mul _ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  let B : Set (Fin 3 → ℝ) := Metric.ball r₀ δ
  have hM : 0 ≤ M := (abs_nonneg (φ r₀)).trans (hφ_bdd r₀)
  have htail : Tendsto (fun a ↦
      (2 * M + 1) * ∑ i : Fin 3, Real.exp (-2 * |m a i| * δ))
      l (nhds 0) := by
    have hterm : ∀ i : Fin 3,
        Tendsto (fun a ↦ Real.exp (-2 * |m a i| * δ)) l (nhds 0) := fun i ↦ by
      have hlin : Tendsto (fun a ↦ -(2 * δ) * |m a i|) l atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) (hm_tendsto i)
      convert Real.tendsto_exp_atBot.comp hlin using 1
      ext a; dsimp; ring_nf
    have hsum : Tendsto (fun a ↦
        ∑ i : Fin 3, Real.exp (-2 * |m a i| * δ)) l (nhds 0) := by
      simp_rw [Fin.sum_univ_three]
      simpa using ((hterm 0).add (hterm 1)).add (hterm 2)
    simpa using hsum.const_mul (2 * M + 1)
  have hev_tail : ∀ᶠ a in l,
      (2 * M + 1) * ∑ i : Fin 3, Real.exp (-2 * |m a i| * δ) < ε / 2 := by
    have h0 := Metric.tendsto_nhds.mp htail (ε / 2) (half_pos hε)
    refine h0.mono fun a ha ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le))] at ha
    exact ha
  refine (hm_pos.and hev_tail).mono fun a ⟨hsm, hN_a⟩ ↦ ?_
  have hm_ne : ∀ i : Fin 3, m a i ≠ 0 := fun i ↦ right_ne_zero_of_mul (hsm i).ne'
  have hoct_eq : spatialOctant (fun i ↦ Real.sign (m a i)) r₀ = O :=
    spatialOctant_sign_eq_of_mul_pos hsm
  have hw_int : IntegrableOn (w a) O :=
    (integrableOn_exp_octant_of_pos hsm).const_mul _
  have hw_one : (∫ r in O, w a r) = 1 := by
    have h0 := integral_normalizedCornerState_norm_sq (m := m a) (r₀ := r₀)
      (Ω := fun _ : SpinorIdx ↦ (1 / Real.sqrt 8 : ℂ))
      (mul_ne_zero (mul_ne_zero (hm_ne 0) (hm_ne 1)) (hm_ne 2)) hunit_spinor
    rw [hoct_eq] at h0
    refine Eq.trans ?_ h0
    refine setIntegral_congr_fun hO_meas fun r _ ↦ ?_
    rw [norm_sq_normalizedCornerState, norm_sq_evanescentWave, hunit_spinor, Complex.one_re,
      mul_one]
  have h_wφ_int : IntegrableOn (fun r ↦ w a r * φ r) O :=
    (hw_int.mul_const M).mono'
      (hw_int.aestronglyMeasurable.mul hφ_meas.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hO_meas fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg a r)]
        exact mul_le_mul_of_nonneg_left (hφ_bdd r) (hw_nonneg a r))
  have h_diff_eq : (∫ r in O, w a r * φ r) - φ r₀ = ∫ r in O, w a r * (φ r - φ r₀) := by
    have h_eq : (fun r ↦ w a r * (φ r - φ r₀)) = (fun r ↦ w a r * φ r - φ r₀ * w a r) :=
      funext fun r ↦ by ring
    rw [h_eq, integral_sub h_wφ_int (hw_int.const_mul (φ r₀)), integral_const_mul,
      hw_one, mul_one]
  have h_abs_le : |(∫ r in O, w a r * φ r) - φ r₀| ≤ ∫ r in O, w a r * |φ r - φ r₀| := by
    rw [h_diff_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun hO_meas fun r _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg a r)]
  have h_abs_int : IntegrableOn (fun r ↦ w a r * |φ r - φ r₀|) O :=
    (hw_int.mul_const (2 * M)).mono'
      (hw_int.aestronglyMeasurable.mul
        (hφ_meas.sub measurable_const).norm.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hO_meas fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg a r), abs_abs]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg a r)
        calc |φ r - φ r₀| ≤ |φ r| + |φ r₀| := abs_sub _ _
          _ ≤ M + M := add_le_add (hφ_bdd r) (hφ_bdd r₀)
          _ = 2 * M := by ring)
  have h_split : (∫ r in O, w a r * |φ r - φ r₀|) =
      (∫ r in O ∩ B, w a r * |φ r - φ r₀|) + (∫ r in O \ B, w a r * |φ r - φ r₀|) := by
    rw [← setIntegral_union disjoint_inf_sdiff (hO_meas.diff measurableSet_ball)
      (h_abs_int.mono_set inter_subset_left) (h_abs_int.mono_set sdiff_subset),
      inter_union_sdiff]
  have h_in_ball : (∫ r in O ∩ B, w a r * |φ r - φ r₀|) ≤ ε / 2 := by
    have h1 : (∫ r in O ∩ B, w a r * |φ r - φ r₀|) ≤ ∫ r in O ∩ B, w a r * (ε / 2) :=
      setIntegral_mono_on (h_abs_int.mono_set inter_subset_left)
        ((hw_int.mono_set inter_subset_left).mul_const (ε / 2))
        (hO_meas.inter measurableSet_ball) fun r hr ↦
        mul_le_mul_of_nonneg_left (hδ hr.2).le (hw_nonneg a r)
    have h2 : (∫ r in O ∩ B, w a r * (ε / 2)) ≤ ∫ r in O, w a r * (ε / 2) :=
      setIntegral_mono_set (hw_int.mul_const (ε / 2))
        (ae_of_all _ fun r ↦ mul_nonneg (hw_nonneg a r) (half_pos hε).le)
        inter_subset_left.eventuallySubset
    have h2' : (∫ r in O, w a r * (ε / 2)) = ε / 2 := by
      rw [integral_mul_const, hw_one, one_mul]
    exact h1.trans (h2.trans_eq h2')
  have h_out_ball : (∫ r in O \ B, w a r * |φ r - φ r₀|) ≤
      (2 * M + 1) * ∑ i : Fin 3, Real.exp (-2 * |m a i| * δ) := by
    have h1 : (∫ r in O \ B, w a r * |φ r - φ r₀|) ≤ ∫ r in O \ B, w a r * (2 * M + 1) := by
      refine setIntegral_mono_on (h_abs_int.mono_set sdiff_subset)
        ((hw_int.mono_set sdiff_subset).mul_const (2 * M + 1))
        (hO_meas.diff measurableSet_ball) fun r _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg a r)
      calc |φ r - φ r₀| ≤ |φ r| + |φ r₀| := abs_sub _ _
        _ ≤ M + M := add_le_add (hφ_bdd r) (hφ_bdd r₀)
        _ ≤ 2 * M + 1 := by linarith
    rw [integral_mul_const, mul_comm _ (2 * M + 1)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    let E : Fin 3 → Set (Fin 3 → ℝ) := fun i ↦ O ∩ {r | δ ≤ |r i - r₀ i|}
    have hE_meas : ∀ i : Fin 3, MeasurableSet (E i) := fun i ↦
      hO_meas.inter (measurableSet_le measurable_const
        ((measurable_pi_apply i).sub measurable_const).norm)
    have hE_int : ∀ i : Fin 3, IntegrableOn (w a) (E i) := fun i ↦
      hw_int.mono_set inter_subset_left
    have h_cover : O \ B ⊆ E 0 ∪ (E 1 ∪ E 2) := by
      intro r hr; by_contra hall; apply hr.2
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i; rw [Real.dist_eq]; refine lt_of_not_ge fun hge ↦ hall ?_
      fin_cases i
      · exact Or.inl ⟨hr.1, hge⟩
      · exact Or.inr (Or.inl ⟨hr.1, hge⟩)
      · exact Or.inr (Or.inr ⟨hr.1, hge⟩)
    have h_tail_i : ∀ i : Fin 3,
        (∫ r in E i, w a r) ≤ Real.exp (-2 * |m a i| * δ) := fun i ↦ by
      have hti := tail_octant_integral_le (m := m a) (r₀ := r₀) hm_ne hδ_pos i
      rw [hoct_eq] at hti
      exact hti
    calc (∫ r in O \ B, w a r)
        ≤ ∫ r in E 0 ∪ (E 1 ∪ E 2), w a r :=
          setIntegral_mono_set ((hE_int 0).union ((hE_int 1).union (hE_int 2)))
            (ae_of_all _ (hw_nonneg a)) h_cover.eventuallySubset
      _ ≤ (∫ r in E 0, w a r) + ∫ r in E 1 ∪ E 2, w a r :=
          setIntegral_union_le (hw_nonneg a) (hE_meas 0) ((hE_meas 1).union (hE_meas 2))
            (hE_int 0) ((hE_int 1).union (hE_int 2))
      _ ≤ (∫ r in E 0, w a r) + ((∫ r in E 1, w a r) + (∫ r in E 2, w a r)) :=
          add_le_add_right
            (setIntegral_union_le (hw_nonneg a) (hE_meas 1) (hE_meas 2) (hE_int 1) (hE_int 2)) _
      _ ≤ ∑ i : Fin 3, Real.exp (-2 * |m a i| * δ) := by
          rw [Fin.sum_univ_three]
          linarith [h_tail_i 0, h_tail_i 1, h_tail_i 2]
  calc dist (∫ r in O, w a r * φ r) (φ r₀)
      = |(∫ r in O, w a r * φ r) - φ r₀| := Real.dist_eq _ _
    _ ≤ ∫ r in O, w a r * |φ r - φ r₀| := h_abs_le
    _ = (∫ r in O ∩ B, w a r * |φ r - φ r₀|) + (∫ r in O \ B, w a r * |φ r - φ r₀|) := h_split
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h_in_ball (h_out_ball.trans_lt hN_a)
    _ = ε := add_halves ε

/-- Independent `|m_x|, |m_y|, |m_z| → ∞` specialization of the weak `δ₃` localization limit on
`m : Fin 3 → ℝ` along the product-like filter `⨅ i : Fin 3, comap (fun m ↦ s i * m i) atTop`
(`L1192-1196`). -/
theorem tendsto_integral_normalizedCornerState_mul_independent {s r₀ : Fin 3 → ℝ}
    (hs : ∀ i : Fin 3, s i ≠ 0) (Ω : SpinorVec) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ_cont : ContinuousAt φ r₀) (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ r, |φ r| ≤ M) :
    Tendsto (fun m : Fin 3 → ℝ ↦
      ∫ r in spatialOctant s r₀,
        ‖(WithLp.toLp 2 (normalizedCornerState m r₀ Ω r) : SpinorSpace)‖ ^ 2 * φ r)
      (⨅ i : Fin 3, Filter.comap (fun m : Fin 3 → ℝ ↦ s i * m i) atTop)
      (nhds ((star Ω ⬝ᵥ Ω).re * φ r₀)) := by
  let l : Filter (Fin 3 → ℝ) :=
    ⨅ i : Fin 3, Filter.comap (fun m : Fin 3 → ℝ ↦ s i * m i) atTop
  have hcoord : ∀ i : Fin 3, Tendsto (fun m : Fin 3 → ℝ ↦ s i * m i) l atTop := fun i ↦
    tendsto_iInf' i tendsto_comap
  have hm_pos : ∀ᶠ m in l, ∀ i : Fin 3, 0 < s i * m i :=
    eventually_all.mpr fun i ↦ (hcoord i).eventually (eventually_gt_atTop 0)
  have hm_tendsto : ∀ i : Fin 3, Tendsto (fun m : Fin 3 → ℝ ↦ |m i|) l atTop := fun i ↦ by
    have h_eq : ∀ᶠ m in l, (|s i|⁻¹ * (s i * m i)) = |m i| := by
      filter_upwards [(hcoord i).eventually (eventually_gt_atTop 0)] with m hm
      have hpos : 0 < |s i| := abs_pos.mpr (hs i)
      rw [← abs_of_pos hm, abs_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    refine Tendsto.congr' h_eq ?_
    exact (hcoord i).const_mul_atTop (inv_pos.mpr (abs_pos.mpr (hs i)))
  exact tendsto_integral_normalizedCornerState_mul hm_pos hm_tendsto Ω hφ_cont hφ_meas hφ_bdd

/-- Uniform scaling ray `(n + 1 : ℝ) • m₀` specialization of
`tendsto_integral_normalizedCornerState_mul` (`L1192-1196`). -/
theorem tendsto_integral_normalizedCornerState_mul_ray {m₀ r₀ : Fin 3 → ℝ}
    (hm₀ : ∀ i : Fin 3, m₀ i ≠ 0) (Ω : SpinorVec) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ_cont : ContinuousAt φ r₀) (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ r, |φ r| ≤ M) :
    Tendsto (fun n : ℕ ↦
      ∫ r in spatialOctant (fun i ↦ Real.sign (m₀ i)) r₀,
        ‖(WithLp.toLp 2 (normalizedCornerState ((n + 1 : ℝ) • m₀) r₀ Ω r) : SpinorSpace)‖ ^ 2 *
          φ r)
      atTop (nhds ((star Ω ⬝ᵥ Ω).re * φ r₀)) := by
  refine tendsto_integral_normalizedCornerState_mul ?_ ?_ Ω hφ_cont hφ_meas hφ_bdd
  · refine Eventually.of_forall fun n i ↦ ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    rcases lt_trichotomy (m₀ i) 0 with h | h | h
    · rw [Real.sign_of_neg h, Pi.smul_apply, smul_eq_mul]
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hn h)
    · exact absurd h (hm₀ i)
    · rw [Real.sign_of_pos h, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (by norm_num) (mul_pos hn h)
  · intro i
    have hm_abs : 0 < |m₀ i| := abs_pos.mpr (hm₀ i)
    have ht : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * |m₀ i|) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hm_abs
    refine ht.congr fun n ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]

/-- Explicit unconditional joint-hypothesis non-degenerate witness for
`tendsto_integral_normalizedCornerState_mul_independent`. -/
theorem exists_tendsto_integral_normalizedCornerState_mul_witness :
    let s : Fin 3 → ℝ := ![1, -1, 1]
    let r₀ : Fin 3 → ℝ := ![1, -1, 0]
    let Ω : SpinorVec := chargeEigenSpinor (fun _ ↦ false)
    let φ : (Fin 3 → ℝ) → ℝ := fun r ↦ Real.exp (-∑ i : Fin 3, (r i) ^ 2)
    (∀ i : Fin 3, s i ≠ 0) ∧ ContinuousAt φ r₀ ∧ Measurable φ ∧ (∀ r, |φ r| ≤ 1) ∧
      (star Ω ⬝ᵥ Ω).re * φ r₀ = Real.exp (-2) ∧
      Tendsto (fun m : Fin 3 → ℝ ↦
        ∫ r in spatialOctant s r₀,
          ‖(WithLp.toLp 2 (normalizedCornerState m r₀ Ω r) : SpinorSpace)‖ ^ 2 * φ r)
        (⨅ i : Fin 3, Filter.comap (fun m : Fin 3 → ℝ ↦ s i * m i) atTop)
        (nhds ((star Ω ⬝ᵥ Ω).re * φ r₀)) := by
  intro s r₀ Ω φ
  have hs : ∀ i : Fin 3, s i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [s]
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
  exact ⟨hs, hφ_cont.continuousAt, hφ_cont.measurable, hφ_bdd, hval,
    tendsto_integral_normalizedCornerState_mul_independent hs Ω hφ_cont.continuousAt
      hφ_cont.measurable hφ_bdd⟩

end CornerLocalization

end Papers.arxiv_2211_02362
