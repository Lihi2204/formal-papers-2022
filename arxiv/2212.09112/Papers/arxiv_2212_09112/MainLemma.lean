module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v1),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09112.Defs

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Papers.arxiv_2212_09112.Jacobians

/-!
# Neretin's Complex Dirichlet Integral and Main Selberg Lemma

Formalizes Section 2.1–2.2 of Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg
integral and its extensions* (`arXiv:2212.09112v1`):

1. **Complex-field Dirichlet integral (`\label{eq:dirichlet0}`,
   Proposition 2.1)**: realized in
   `PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Dirichlet` by `Complex.dirichletC`,
   `Complex.integrable_dirichletCIntegrand_iff`, and `Complex.dirichletC_eq` (together with the
   extended Beta identity `\label{eq:beta-extended}` via `Complex.integral_fieldPow_mul_sub_eq`).
2. **Main Lemma**:
   - Generic-point full-measure property (`ae_injective_ne_zero_ne_one`): Lebesgue-almost every
     tuple `z : Fin m → ℂ` has pairwise distinct entries avoiding `0` and `1`.
   - Sharp integrability criterion (`integrable_neretinMainLemmaIntegrand`,
     `integrable_neretinMainLemmaIntegrand_iff`,
     `integrable_neretinMainLemmaIntegrand_iff_of_generic`,
     `not_integrable_neretinMainLemmaIntegrand_of_degenerate`): `neretinMainLemmaIntegrand` on
     `Fin (m + 1) → ℂ` (`n = m + 1 ≥ 1`) is Lebesgue integrable if and only if
     `IsNeretinMainLemmaConv σ τ θ` holds and `z` is injective and avoids `0` and `1`.
   - Exact `ENNReal` norm integral and closed-form evaluation
     (`lintegral_norm_neretinMainLemmaIntegrand_eq`,
     `lintegral_norm_neretinMainLemmaIntegrand_eq_rhs`,
     `neretinMainLemmaRHS_ofComplex_real_pos`, `neretinMainLemmaIntegral_eq`).
3. **Remark on off-diagonal factors**: exact rewriting of
   `\prod_{\alpha \ne \beta} (z_\beta - z_\alpha)^{\theta_\alpha - 1/2}` into ordered products
   `\prod_{\alpha < \beta} (z_\beta - z_\alpha)^{\theta_\alpha + \theta_\beta - 1}` with explicit
   sign `(-1) ^ (∑ α, ∑ β ∈ Ioi α, (θ β).diff)`
   (`prod_erase_fieldPow_sub_half_eq_mul_Ioi_neg_unit`,
   `prod_erase_fieldPow_sub_half_eq_sign_Ioi`,
   `exists_sign_prod_erase_fieldPow_mul_Ioi_neg_unit`).
4. **Non-vacuity and sharpness witnesses**: concrete nonzero-spin evaluations and divergence
   witnesses for degenerate points and boundary exponents.

## Main declarations

- `Papers.arxiv_2212_09112.ae_injective_ne_zero_ne_one`
- `Papers.arxiv_2212_09112.integrable_neretinMainLemmaIntegrand`,
  `Papers.arxiv_2212_09112.integrable_neretinMainLemmaIntegrand_iff`,
  `Papers.arxiv_2212_09112.integrable_neretinMainLemmaIntegrand_iff_of_generic`,
  `Papers.arxiv_2212_09112.not_integrable_neretinMainLemmaIntegrand_of_degenerate`
- `Papers.arxiv_2212_09112.lintegral_norm_neretinMainLemmaIntegrand_eq`,
  `Papers.arxiv_2212_09112.lintegral_norm_neretinMainLemmaIntegrand_eq_rhs`,
  `Papers.arxiv_2212_09112.neretinMainLemmaRHS_ofComplex_real_pos`,
  `Papers.arxiv_2212_09112.neretinMainLemmaIntegral_eq`
- `Papers.arxiv_2212_09112.prod_erase_fieldPow_sub_half_eq_mul_Ioi_neg_unit`,
  `Papers.arxiv_2212_09112.prod_erase_fieldPow_sub_half_eq_sign_Ioi`,
  `Papers.arxiv_2212_09112.exists_sign_prod_erase_fieldPow_mul_Ioi_neg_unit`
- `Papers.arxiv_2212_09112.neretinMainLemmaIntegral_one_spin_witness`,
  `Papers.arxiv_2212_09112.neretinMainLemma_two_conv_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinMainLemmaIntegrand_zero_point_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinMainLemmaIntegrand_one_point_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinMainLemmaIntegrand_collision_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinMainLemmaIntegrand_sum_boundary_witness`

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: Proposition 2.1, Lemma 2.2, and the Remark following Lemma 2.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private helpers -/

private lemma floor_sum {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    (∑ j ∈ s, α j).floor = ∑ j ∈ s, (α j).floor := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ih]

private lemma step5Dirichlet_eq_dirichletCIntegrand {m : ℕ} (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (v : Fin (m + 1) → ℂ) :
    fieldPow (v (Fin.last m)) (σ - FieldExponent.unit) *
      (∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit)) *
      fieldPow (1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc) (τ - FieldExponent.unit) =
      dirichletCIntegrand (Fin.snoc (Fin.snoc θ σ) τ) v := by
  rw [dirichletCIntegrand_def, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [show 1 - (∑ j : Fin m, v j.castSucc + v (Fin.last m)) =
    1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc by ring]
  ring

private lemma min_rpow_le {a b x e : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (a ^ e) (b ^ e) ≤ x ^ e := by
  rcases le_or_gt 0 e with he | he
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hax he)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hax) hxb he.le)

private lemma min_rpow_pos {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < min (a ^ e) (b ^ e) :=
  lt_min (Real.rpow_pos_of_pos ha e) (Real.rpow_pos_of_pos hb e)

private lemma integrableOn_rpow_add_one_of_polar {f : ℂ → ℂ}
    {S : Set ℂ} (hS : MeasurableSet S) {T : Set ℝ} (hT : MeasurableSet T)
    (hT_pos : T ⊆ Ioi (0 : ℝ))
    (hmap : ∀ p ∈ T ×ˢ Ioo (-π) π, Complex.polarCoord.symm p ∈ S)
    {c₀ p : ℝ} (hc₀ : 0 < c₀)
    (hpt : ∀ z ∈ S, z ≠ 0 → c₀ * ‖z‖ ^ p ≤ ‖f z‖) (hf_int : IntegrableOn f S volume) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p + 1)) T volume := by
  have hM_lt : ∫⁻ z in S, ENNReal.ofReal ‖f z‖ < ⊤ := by
    have hfin := hf_int.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_norm] at hfin
  have hsub : T ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := fun q hq ↦ ⟨hT_pos hq.1, hq.2⟩
  have hprod_meas : MeasurableSet (T ×ˢ Ioo (-π) π) := hT.prod measurableSet_Ioo
  have hpol_le :
      ∫⁻ q in T ×ˢ Ioo (-π) π, ENNReal.ofReal c₀ * ENNReal.ofReal (q.1 ^ (p + 1)) ≤
        ∫⁻ z in S, ENNReal.ofReal ‖f z‖ := by
    rw [← lintegral_indicator hS,
      ← Complex.lintegral_comp_polarCoord_symm (S.indicator fun z : ℂ ↦ ENNReal.ofReal ‖f z‖)]
    refine le_trans (setLIntegral_mono_ae' hprod_meas (Eventually.of_forall fun q hq ↦ ?_))
      (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hq0 : 0 < q.1 := hT_pos hq.1
    have hzS : Complex.polarCoord.symm q ∈ S := hmap q hq
    have hz_norm : ‖Complex.polarCoord.symm q‖ = q.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hq0]
    have hz0 : Complex.polarCoord.symm q ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ hq0.ne')
    have hle := hpt (Complex.polarCoord.symm q) hzS hz0
    rw [hz_norm] at hle
    simp only [smul_eq_mul, indicator_of_mem hzS]
    calc ENNReal.ofReal c₀ * ENNReal.ofReal (q.1 ^ (p + 1))
        = ENNReal.ofReal (c₀ * q.1 ^ (p + 1)) := (ENNReal.ofReal_mul hc₀.le).symm
      _ = ENNReal.ofReal (q.1 * (c₀ * q.1 ^ p)) := by
          rw [Real.rpow_add_one hq0.ne']; ring_nf
      _ = ENNReal.ofReal q.1 * ENNReal.ofReal (c₀ * q.1 ^ p) := ENNReal.ofReal_mul hq0.le
      _ ≤ ENNReal.ofReal q.1 * ENNReal.ofReal ‖f (Complex.polarCoord.symm q)‖ := by
          gcongr
  have hrad_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (p + 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hfac :
      ∫⁻ q in T ×ˢ Ioo (-π) π, ENNReal.ofReal c₀ * ENNReal.ofReal (q.1 ^ (p + 1)) =
        ENNReal.ofReal c₀ * ((∫⁻ r in T, ENNReal.ofReal (r ^ (p + 1))) *
          volume (Ioo (-π) π)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have hmul := lintegral_prod_mul (μ := volume.restrict T) (ν := volume.restrict (Ioo (-π) π))
      (f := fun r : ℝ ↦ ENNReal.ofReal c₀ * ENNReal.ofReal (r ^ (p + 1)))
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
      (aemeasurable_const.mul hrad_meas.aemeasurable) aemeasurable_const
    simp_rw [mul_one] at hmul
    rw [hmul, lintegral_const_mul _ hrad_meas, setLIntegral_const, one_mul, mul_assoc]
  have hc_pos : ENNReal.ofReal c₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₀).ne'
  have hV_pos : volume (Ioo (-π) π) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hL_lt : ∫⁻ r in T, ENNReal.ofReal (r ^ (p + 1)) < ⊤ := by
    by_contra htop
    have htop' : ∫⁻ r in T, ENNReal.ofReal (r ^ (p + 1)) = ⊤ := top_le_iff.mp (not_lt.mp htop)
    have hprod_top : ENNReal.ofReal c₀ * ((∫⁻ r in T, ENNReal.ofReal (r ^ (p + 1))) *
        volume (Ioo (-π) π)) = ⊤ := by
      rw [htop', ENNReal.top_mul hV_pos, ENNReal.mul_top hc_pos]
    rw [← hfac] at hprod_top
    exact (hprod_top ▸ hpol_le.trans_lt hM_lt).false
  refine ⟨(measurable_id.pow_const (p + 1)).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (le_of_eq ?_) hL_lt
  exact setLIntegral_congr_fun hT fun r hr ↦
    by rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt (hT_pos hr)) _)]

/-! ### 1. Generic external points -/

/-- Lebesgue-almost every tuple `z : Fin m → ℂ` has pairwise distinct coordinates avoiding `0`
and `1`. -/
theorem ae_injective_ne_zero_ne_one (m : ℕ) :
    ∀ᵐ z : Fin m → ℂ, Function.Injective z ∧ (∀ α : Fin m, z α ≠ 0) ∧ (∀ α : Fin m, z α ≠ 1) := by
  have h0 : ∀ᵐ z : Fin m → ℂ, ∀ α : Fin m, z α ≠ 0 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun α ↦ Measure.ae_eval_ne (fun _ : Fin m ↦ (volume : Measure ℂ)) α 0
  have h1 : ∀ᵐ z : Fin m → ℂ, ∀ α : Fin m, z α ≠ 1 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun α ↦ Measure.ae_eval_ne (fun _ : Fin m ↦ (volume : Measure ℂ)) α 1
  have hinj_pair : ∀ p : { p : Fin m × Fin m // p.1 ≠ p.2 },
      ∀ᵐ z : Fin m → ℂ, z p.1.1 ≠ z p.1.2 := fun p ↦ by
    let L : (Fin m → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun z ↦ z p.1.1 - z p.1.2
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c u ↦ by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub] }
    have hker_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
      have hmem : Pi.single p.1.1 (1 : ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have hval : L (Pi.single p.1.1 (1 : ℂ)) = 1 := by simp [L, Ne.symm p.2]
      exact one_ne_zero (hval ▸ hmem)
    have hvol : volume {z : Fin m → ℂ | ¬ (z p.1.1 ≠ z p.1.2)} = 0 := by
      have hset :
          {z : Fin m → ℂ | ¬ (z p.1.1 ≠ z p.1.2)} = (LinearMap.ker L : Set (Fin m → ℂ)) := by
        ext z; simp [L, LinearMap.mem_ker, sub_eq_zero]
      rw [hset]; exact Measure.addHaar_submodule volume L.ker hker_ne
    exact ae_iff.mpr hvol
  have hinj : ∀ᵐ z : Fin m → ℂ, Function.Injective z := by
    filter_upwards [ae_all_iff.mpr hinj_pair] with z hz α β hab
    by_contra hne
    exact hz ⟨(α, β), hne⟩ hab
  exact hinj.and (h0.and h1)

/-! ### 2. Sharp integrability criterion for `neretinMainLemmaIntegrand` -/

/-- Sufficiency of generic external points and `IsNeretinMainLemmaConv` for Lebesgue
integrability of `neretinMainLemmaIntegrand`. -/
theorem integrable_neretinMainLemmaIntegrand {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α : Fin m, z α ≠ 0) (hz1 : ∀ α : Fin m, z α ≠ 1) {σ τ : FieldExponent}
    {θ : Fin m → FieldExponent} (hconv : IsNeretinMainLemmaConv σ τ θ) :
    Integrable (neretinMainLemmaIntegrand z σ τ θ) volume := by
  obtain ⟨hσ, hτ, hθ, hsum⟩ := hconv
  rw [show neretinMainLemmaIntegrand z σ τ θ = _ from
    funext (neretinMainLemmaIntegrand_def z σ τ θ),
    integrable_neretinPrimary_step5_iff hz hz0 hz1 σ τ θ,
    show (fun v : Fin (m + 1) → ℂ ↦
      fieldPow (v (Fin.last m)) (σ - FieldExponent.unit) *
        (∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit)) *
        fieldPow (1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc) (τ - FieldExponent.unit)) =
      dirichletCIntegrand (Fin.snoc (Fin.snoc θ σ) τ) from
      funext (step5Dirichlet_eq_dirichletCIntegrand σ τ θ)]
  let α : Fin (m + 2) → FieldExponent := Fin.snoc (Fin.snoc θ σ) τ
  have hpos : ∀ j : Fin (m + 2), 0 < (α j).floor :=
    Fin.lastCases (by simpa [α] using hτ)
      (Fin.lastCases (by simpa [α] using hσ) fun i ↦ by simpa [α] using hθ i)
  have hsum' : (∑ j : Fin (m + 2), α j).floor < 1 := by
    have heq : ∑ j : Fin (m + 2), α j = σ + τ + ∑ i : Fin m, θ i := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [α, Fin.snoc_last, Fin.snoc_castSucc]; abel
    rwa [heq]
  exact integrable_dirichletCIntegrand hpos hsum'

private noncomputable def sliceIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (u' : Fin m → ℂ) (u₀ : ℂ) : ℂ :=
  fieldPow u₀ (σ - FieldExponent.unit) * fieldPow (1 - u₀) (τ - FieldExponent.unit) *
    (∏ α : Fin m, fieldPow (u₀ - z α) (θ α - FieldExponent.unit)) *
    (∏ i : Fin m, fieldPow (u₀ - u' i) FieldExponent.unit)

private lemma measurable_sliceIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (u' : Fin m → ℂ) :
    Measurable (sliceIntegrand z σ τ θ u') := by
  rw [show sliceIntegrand z σ τ θ u' = fun u₀ : ℂ ↦
      fieldPow u₀ (σ - FieldExponent.unit) * fieldPow (1 - u₀) (τ - FieldExponent.unit) *
        (∏ α : Fin m, fieldPow (u₀ - z α) (θ α - FieldExponent.unit)) *
        (∏ i : Fin m, fieldPow (u₀ - u' i) FieldExponent.unit) from rfl]
  refine ((((measurable_fieldPow _).mul
    ((measurable_fieldPow _).comp (measurable_const.sub measurable_id))).mul
    (Finset.measurable_prod Finset.univ fun α _ ↦
      (measurable_fieldPow _).comp (measurable_id.sub measurable_const))).mul
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_fieldPow _).comp (measurable_id.sub measurable_const)))

private lemma norm_sliceIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (u' : Fin m → ℂ) {u₀ : ℂ} (hu0 : u₀ ≠ 0) (hu1 : u₀ ≠ 1)
    (huz : ∀ α : Fin m, u₀ ≠ z α) (huu : ∀ i : Fin m, u₀ ≠ u' i) :
    ‖sliceIntegrand z σ τ θ u' u₀‖ =
      ‖u₀‖ ^ (2 * σ.floor - 2) * ‖1 - u₀‖ ^ (2 * τ.floor - 2) *
        (∏ α : Fin m, ‖u₀ - z α‖ ^ (2 * (θ α).floor - 2)) *
        (∏ i : Fin m, ‖u₀ - u' i‖ ^ (2 : ℝ)) := by
  rw [sliceIntegrand, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod,
    norm_fieldPow hu0, norm_fieldPow (sub_ne_zero.mpr hu1.symm), FieldExponent.floor_sub,
    FieldExponent.floor_sub, FieldExponent.floor_unit]
  congr 1
  · congr 1
    · congr 1 <;> ring_nf
    · refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [norm_fieldPow (sub_ne_zero.mpr (huz α)), FieldExponent.floor_sub,
        FieldExponent.floor_unit]; ring_nf
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_fieldPow (sub_ne_zero.mpr (huu i)), FieldExponent.floor_unit]; norm_num

private lemma neretinMainLemmaIntegrand_insertNth_zero {m : ℕ} (z : Fin m → ℂ)
    (σ τ : FieldExponent) (θ : Fin m → FieldExponent) (u₀ : ℂ) (u' : Fin m → ℂ) :
    neretinMainLemmaIntegrand z σ τ θ (Fin.insertNth 0 u₀ u') =
      ((∏ i : Fin m, fieldPow (u' i) (σ - FieldExponent.unit) *
          fieldPow (1 - u' i) (τ - FieldExponent.unit)) *
        (∏ α : Fin m, ∏ i : Fin m, fieldPow (u' i - z α) (θ α - FieldExponent.unit)) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, fieldPow (u' i - u' j) FieldExponent.unit)) *
        sliceIntegrand z σ τ θ u' u₀ := by
  let u : Fin (m + 1) → ℂ := Fin.insertNth 0 u₀ u'
  have hu0 : u 0 = u₀ := by simp [u]
  have hus : ∀ i : Fin m, u i.succ = u' i := fun i ↦ by simp [u]
  change neretinMainLemmaIntegrand z σ τ θ u = _
  rw [neretinMainLemmaIntegrand_def, sliceIntegrand, Fin.prod_univ_succ]
  simp_rw [hu0, hus]
  have h2 : (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) =
      (∏ α : Fin m, fieldPow (u₀ - z α) (θ α - FieldExponent.unit)) *
        ∏ α : Fin m, ∏ i : Fin m, fieldPow (u' i - z α) (θ α - FieldExponent.unit) := by
    simp_rw [Fin.prod_univ_succ, hu0, hus, Finset.prod_mul_distrib]
  have h3 : (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p,
      fieldPow (u p - u q) FieldExponent.unit) =
      (∏ i : Fin m, fieldPow (u₀ - u' i) FieldExponent.unit) *
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, fieldPow (u' i - u' j) FieldExponent.unit := by
    rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, hu0, hus, Fin.prod_Ioi_succ]
  rw [h2, h3]; ring

private lemma exists_integrable_slice_of_integrable {m : ℕ} {z : Fin m → ℂ}
    {σ τ : FieldExponent} {θ : Fin m → FieldExponent}
    (hint : Integrable (neretinMainLemmaIntegrand z σ τ θ) volume) :
    let R : ℝ := 2 + ∑ α : Fin m, ‖z α‖
    ∃ u' : Fin m → ℂ, (∀ i : Fin m, R + 3 / 4 < ‖u' i‖ ∧ ‖u' i‖ < R + m + 5 / 4) ∧
      Integrable (sliceIntegrand z σ τ θ u') volume := by
  intro R
  let v : Fin m → ℂ := fun i ↦ ((R + (i : ℝ) + 1 : ℝ) : ℂ)
  let B : Set (Fin m → ℂ) := Set.pi Set.univ fun i : Fin m ↦ Metric.ball (v i) (1 / 4)
  have hR_ge : 2 ≤ R := le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hB_open : IsOpen B := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hv_mem : v ∈ B := fun i _ ↦ Metric.mem_ball_self (by norm_num)
  have hB_pos : volume B ≠ 0 := (hB_open.measure_pos volume ⟨v, hv_mem⟩).ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
  have hint_p : Integrable (fun p : ℂ × (Fin m → ℂ) ↦
      neretinMainLemmaIntegrand z σ τ θ (e.symm p))
      ((volume : Measure ℂ).prod (volume : Measure (Fin m → ℂ))) := by
    rw [← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  have hae : ∀ᵐ u' : Fin m → ℂ,
      Integrable (fun u₀ : ℂ ↦ neretinMainLemmaIntegrand z σ τ θ (e.symm (u₀, u'))) volume :=
    hint_p.prod_left_ae
  obtain ⟨u', hu'B, hu'_int⟩ : ∃ u' ∈ B,
      Integrable (fun u₀ : ℂ ↦ neretinMainLemmaIntegrand z σ τ θ (e.symm (u₀, u'))) volume := by
    by_contra hnone
    push Not at hnone
    exact hB_pos (measure_mono_null (fun u' hu' ↦ hnone u' hu') (ae_iff.mp hae))
  have hu'_bounds : ∀ i : Fin m, R + 3 / 4 < ‖u' i‖ ∧ ‖u' i‖ < R + m + 5 / 4 := fun i ↦ by
    have hball : ‖u' i - v i‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu'B i (mem_univ i)
    have hv_norm : ‖v i‖ = R + (i : ℝ) + 1 := by
      dsimp only [v]
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_sub_norm_le (v i) (u' i)
    have h2 := norm_sub_norm_le (u' i) (v i)
    rw [norm_sub_rev] at h1
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
    have hi_le : (i : ℝ) ≤ m := by exact_mod_cast i.isLt.le
    refine ⟨by linarith, by linarith⟩
  have hu'_ne0 : ∀ i : Fin m, u' i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by have := (hu'_bounds i).1; linarith)
  have hu'_ne1 : ∀ i : Fin m, u' i ≠ 1 := fun i h ↦ by
    have := (hu'_bounds i).1; rw [h, norm_one] at this; linarith
  have hu'_nez : ∀ α i : Fin m, u' i ≠ z α := fun α i h ↦ by
    have hsum_le : ‖z α‖ ≤ R - 2 := by
      simpa [R] using Finset.single_le_sum (fun β _ ↦ norm_nonneg (z β)) (Finset.mem_univ α)
    have := (hu'_bounds i).1; rw [h] at this; linarith
  have hu'_inj : ∀ i j : Fin m, i < j → u' i ≠ u' j := fun i j hij heq ↦ by
    have hi_ball : ‖u' i - v i‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu'B i (mem_univ i)
    have hj_ball : ‖u' j - v j‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu'B j (mem_univ j)
    have hv_diff : (1 : ℝ) ≤ ‖v j - v i‖ := by
      have hcast : ((i : ℝ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      have hsub : v j - v i = (((j : ℝ) - (i : ℝ) : ℝ) : ℂ) := by
        dsimp only [v]; push_cast; ring
      rw [hsub, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have htri := norm_sub_le (v j - u' j) (v i - u' i)
    have hnorm : ‖v j - u' j‖ < 1 / 4 := by rw [norm_sub_rev]; exact hj_ball
    have hnorm2 : ‖v i - u' i‖ < 1 / 4 := by rw [norm_sub_rev]; exact hi_ball
    have heq' : v j - v i = (v j - u' j) - (v i - u' i) := by rw [heq]; ring
    linarith [heq' ▸ hv_diff]
  let C : ℂ :=
    (∏ i : Fin m, fieldPow (u' i) (σ - FieldExponent.unit) *
        fieldPow (1 - u' i) (τ - FieldExponent.unit)) *
      (∏ α : Fin m, ∏ i : Fin m, fieldPow (u' i - z α) (θ α - FieldExponent.unit)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, fieldPow (u' i - u' j) FieldExponent.unit)
  have hC_ne : C ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    · exact mul_ne_zero (fieldPow_ne_zero (hu'_ne0 i) _)
        (fieldPow_ne_zero (sub_ne_zero.mpr (hu'_ne1 i).symm) _)
    · exact fieldPow_ne_zero (sub_ne_zero.mpr (hu'_nez α i)) _
    · exact fieldPow_ne_zero (sub_ne_zero.mpr (hu'_inj i j (Finset.mem_Ioi.mp hj))) _
  have hslice_eq : (fun u₀ : ℂ ↦ neretinMainLemmaIntegrand z σ τ θ (e.symm (u₀, u'))) =
      fun u₀ : ℂ ↦ C * sliceIntegrand z σ τ θ u' u₀ := funext fun u₀ ↦ by
    have he_eq : e.symm (u₀, u') = Fin.insertNth 0 u₀ u' := rfl
    rw [he_eq, neretinMainLemmaIntegrand_insertNth_zero]
  rw [hslice_eq, integrable_const_mul_iff hC_ne.isUnit] at hu'_int
  exact ⟨u', hu'_bounds, hu'_int⟩

private lemma sliceIntegrand_sum_lt_one {m : ℕ} {z : Fin m → ℂ} {σ τ : FieldExponent}
    {θ : Fin m → FieldExponent} {u' : Fin m → ℂ}
    (hu' : ∀ i : Fin m, (2 + ∑ α : Fin m, ‖z α‖) + 3 / 4 < ‖u' i‖ ∧
      ‖u' i‖ < (2 + ∑ α : Fin m, ‖z α‖) + m + 5 / 4)
    (hf_int : Integrable (sliceIntegrand z σ τ θ u') volume) :
    (σ + τ + ∑ α : Fin m, θ α).floor < 1 := by
  let R : ℝ := 2 + ∑ α : Fin m, ‖z α‖
  let R_inf : ℝ := 2 * (R + m + 2)
  have hR_ge : 2 ≤ R := le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hRinf_pos : 0 < R_inf := by dsimp only [R_inf]; positivity
  let S : ℝ := σ.floor + τ.floor + ∑ α : Fin m, (θ α).floor
  let c_inf : ℝ :=
    min ((1 / 2 : ℝ) ^ (2 * τ.floor - 2)) ((3 / 2 : ℝ) ^ (2 * τ.floor - 2)) *
      (∏ α : Fin m, min ((1 / 2 : ℝ) ^ (2 * (θ α).floor - 2))
        ((3 / 2 : ℝ) ^ (2 * (θ α).floor - 2))) *
      ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m
  have hc_pos : 0 < c_inf :=
    mul_pos (mul_pos (min_rpow_pos (by positivity) (by positivity))
      (Finset.prod_pos fun α _ ↦ min_rpow_pos (by positivity) (by positivity)))
      (pow_pos (Real.rpow_pos_of_pos (by positivity) _) m)
  have hbound : ∀ u₀ ∈ (Metric.closedBall (0 : ℂ) R_inf)ᶜ, u₀ ≠ 0 →
      c_inf * ‖u₀‖ ^ (2 * S - 4) ≤ ‖sliceIntegrand z σ τ θ u' u₀‖ := by
    intro u₀ hu₀ _
    have hRinf_lt : R_inf < ‖u₀‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hu₀
    have hu₀_pos : 0 < ‖u₀‖ := hRinf_pos.trans hRinf_lt
    have hshift : ∀ q : ℂ, ‖q‖ ≤ R + m + 2 →
        1 / 2 ≤ ‖u₀ - q‖ / ‖u₀‖ ∧ ‖u₀ - q‖ / ‖u₀‖ ≤ 3 / 2 := fun q hq ↦ by
      have hq_le : ‖q‖ ≤ 1 / 2 * ‖u₀‖ := by dsimp only [R_inf] at hRinf_lt; linarith
      have htri1 := norm_sub_norm_le u₀ q
      have htri2 := norm_sub_le u₀ q
      rw [le_div_iff₀ hu₀_pos, div_le_iff₀ hu₀_pos]
      exact ⟨by linarith, by linarith⟩
    have h1_bounds := hshift 1 (by rw [norm_one]; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hz_bounds : ∀ α : Fin m, 1 / 2 ≤ ‖u₀ - z α‖ / ‖u₀‖ ∧ ‖u₀ - z α‖ / ‖u₀‖ ≤ 3 / 2 :=
      fun α ↦ hshift (z α) (by
        have hle : ‖z α‖ ≤ ∑ β : Fin m, ‖z β‖ :=
          Finset.single_le_sum (fun β _ ↦ norm_nonneg (z β)) (Finset.mem_univ α)
        linarith [Nat.cast_nonneg (α := ℝ) m])
    have hu'_bounds : ∀ i : Fin m, 1 / 2 ≤ ‖u₀ - u' i‖ / ‖u₀‖ ∧ ‖u₀ - u' i‖ / ‖u₀‖ ≤ 3 / 2 :=
      fun i ↦ hshift (u' i) (by linarith [(hu' i).2])
    have hu0 : u₀ ≠ 0 := norm_ne_zero_iff.mp hu₀_pos.ne'
    have hu1 : u₀ ≠ 1 := fun h ↦ by
      have hdiv : ‖u₀ - 1‖ / ‖u₀‖ = 0 := by rw [h, sub_self, norm_zero, zero_div]
      linarith [h1_bounds.1]
    have huz : ∀ α : Fin m, u₀ ≠ z α := fun α h ↦ by
      have hdiv : ‖u₀ - z α‖ / ‖u₀‖ = 0 := by rw [h, sub_self, norm_zero, zero_div]
      linarith [(hz_bounds α).1]
    have huu : ∀ i : Fin m, u₀ ≠ u' i := fun i h ↦ by
      have hdiv : ‖u₀ - u' i‖ / ‖u₀‖ = 0 := by rw [h, sub_self, norm_zero, zero_div]
      linarith [(hu'_bounds i).1]
    have hpow_sum :
        ‖u₀‖ ^ (2 * σ.floor - 2) * ‖u₀‖ ^ (2 * τ.floor - 2) *
            (∏ α : Fin m, ‖u₀‖ ^ (2 * (θ α).floor - 2)) * (∏ _i : Fin m, ‖u₀‖ ^ (2 : ℝ)) =
          ‖u₀‖ ^ (2 * S - 4) := by
      have hprod1 : (∏ α : Fin m, ‖u₀‖ ^ (2 * (θ α).floor - 2)) =
          ‖u₀‖ ^ ∑ α : Fin m, (2 * (θ α).floor - 2) := by
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hu₀_pos]
      have hprod2 : (∏ _i : Fin m, ‖u₀‖ ^ (2 : ℝ)) = ‖u₀‖ ^ ((2 : ℝ) * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul hu₀_pos.le, mul_comm]
      rw [hprod1, hprod2, ← Real.rpow_add hu₀_pos, ← Real.rpow_add hu₀_pos,
        ← Real.rpow_add hu₀_pos]
      congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, S]
      ring
    have hfactor : ∀ (w : ℂ) (e : ℝ),
        ‖w‖ ^ e = ‖u₀‖ ^ e * (‖w‖ / ‖u₀‖) ^ e := fun w e ↦ by
      rw [← Real.mul_rpow hu₀_pos.le (div_nonneg (norm_nonneg w) hu₀_pos.le),
        mul_div_cancel₀ _ hu₀_pos.ne']
    have hlow1 : min ((1 / 2 : ℝ) ^ (2 * τ.floor - 2)) ((3 / 2 : ℝ) ^ (2 * τ.floor - 2)) ≤
        (‖1 - u₀‖ / ‖u₀‖) ^ (2 * τ.floor - 2) := by
      rw [norm_sub_rev]
      exact min_rpow_le (by positivity) h1_bounds.1 h1_bounds.2
    have hlowz : (∏ α : Fin m, min ((1 / 2 : ℝ) ^ (2 * (θ α).floor - 2))
          ((3 / 2 : ℝ) ^ (2 * (θ α).floor - 2))) ≤
        ∏ α : Fin m, (‖u₀ - z α‖ / ‖u₀‖) ^ (2 * (θ α).floor - 2) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (min_rpow_pos (by positivity) (by positivity)).le)
        fun α _ ↦ min_rpow_le (by positivity) (hz_bounds α).1 (hz_bounds α).2
    have hlowu : ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m ≤ ∏ i : Fin m, (‖u₀ - u' i‖ / ‖u₀‖) ^ (2 : ℝ) := by
      have hlhs : ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m = ∏ _i : Fin m, (1 / 2 : ℝ) ^ (2 : ℝ) := by simp
      rw [hlhs]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦
        Real.rpow_le_rpow (by positivity) (hu'_bounds i).1 (by norm_num)
    have hc_le : c_inf ≤ (‖1 - u₀‖ / ‖u₀‖) ^ (2 * τ.floor - 2) *
        (∏ α : Fin m, (‖u₀ - z α‖ / ‖u₀‖) ^ (2 * (θ α).floor - 2)) *
        ∏ i : Fin m, (‖u₀ - u' i‖ / ‖u₀‖) ^ (2 : ℝ) :=
      mul_le_mul (mul_le_mul hlow1 hlowz
          (Finset.prod_nonneg fun _ _ ↦ (min_rpow_pos (by positivity) (by positivity)).le)
          (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hu₀_pos.le) _))
        hlowu (pow_nonneg (Real.rpow_nonneg (by positivity) _) m)
        (mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hu₀_pos.le) _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (div_nonneg (norm_nonneg _) hu₀_pos.le) _))
    rw [norm_sliceIntegrand z σ τ θ u' hu0 hu1 huz huu]
    rw [hfactor (1 - u₀) (2 * τ.floor - 2)]
    simp_rw [hfactor (u₀ - z _) _, hfactor (u₀ - u' _) _]
    simp only [Finset.prod_mul_distrib]
    calc c_inf * ‖u₀‖ ^ (2 * S - 4)
        = ‖u₀‖ ^ (2 * S - 4) * c_inf := by ring
      _ ≤ ‖u₀‖ ^ (2 * S - 4) * ((‖1 - u₀‖ / ‖u₀‖) ^ (2 * τ.floor - 2) *
            (∏ α : Fin m, (‖u₀ - z α‖ / ‖u₀‖) ^ (2 * (θ α).floor - 2)) *
            ∏ i : Fin m, (‖u₀ - u' i‖ / ‖u₀‖) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hc_le (Real.rpow_nonneg hu₀_pos.le _)
      _ = ‖u₀‖ ^ (2 * σ.floor - 2) * (‖u₀‖ ^ (2 * τ.floor - 2) *
              (‖1 - u₀‖ / ‖u₀‖) ^ (2 * τ.floor - 2)) *
            ((∏ α : Fin m, ‖u₀‖ ^ (2 * (θ α).floor - 2)) *
              ∏ α : Fin m, (‖u₀ - z α‖ / ‖u₀‖) ^ (2 * (θ α).floor - 2)) *
            ((∏ _i : Fin m, ‖u₀‖ ^ (2 : ℝ)) *
              ∏ i : Fin m, (‖u₀ - u' i‖ / ‖u₀‖) ^ (2 : ℝ)) := by
          rw [← hpow_sum]; ring
  have hrad := integrableOn_rpow_add_one_of_polar
    measurableSet_closedBall.compl measurableSet_Ioi (Ioi_subset_Ioi hRinf_pos.le)
    (fun q hq ↦ by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
        Complex.norm_polarCoord_symm, abs_of_pos (hRinf_pos.trans hq.1)]
      exact hq.1)
    hc_pos hbound hf_int.integrableOn
  rw [integrableOn_Ioi_rpow_iff hRinf_pos] at hrad
  rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum]
  linarith

private lemma sliceIntegrand_local_lt {m : ℕ} {z : Fin m → ℂ} {σ τ : FieldExponent}
    {θ : Fin m → FieldExponent} {u' : Fin m → ℂ}
    (hu' : ∀ i : Fin m, (2 + ∑ α : Fin m, ‖z α‖) + 3 / 4 < ‖u' i‖ ∧
      ‖u' i‖ < (2 + ∑ α : Fin m, ‖z α‖) + m + 5 / 4)
    (hf_int : Integrable (sliceIntegrand z σ τ θ u') volume)
    {w : ℂ} (hw : w ∈ insert (0 : ℂ) (insert (1 : ℂ) (Finset.image z Finset.univ))) :
    let Sw : Finset (Fin m) := Finset.univ.filter fun α ↦ z α = w
    let kw : ℕ := (if w = 0 then 1 else 0) + (if w = 1 then 1 else 0) + Sw.card
    let aw : ℝ := (if w = 0 then σ.floor else 0) + (if w = 1 then τ.floor else 0) +
      ∑ α ∈ Sw, (θ α).floor
    (kw : ℝ) - 1 < aw := by
  intro Sw kw aw
  let R : ℝ := 2 + ∑ α : Fin m, ‖z α‖
  let P_bad : Finset ℂ := insert (0 : ℂ) (insert (1 : ℂ) (Finset.image z Finset.univ))
  let Q : Finset ℂ := P_bad.erase w
  let δ₀ : ℝ := if hQ : Q.Nonempty then Q.inf' hQ (fun q ↦ ‖w - q‖) else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    split_ifs with hQ
    · exact (Finset.lt_inf'_iff hQ).mpr fun q hq ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)
    · exact zero_lt_one
  let δ : ℝ := min (1 / 4) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hδ₀_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_sep : ∀ q ∈ P_bad, q ≠ w → 2 * δ ≤ ‖w - q‖ := fun q hq hqw ↦ by
    have hqQ : q ∈ Q := Finset.mem_erase.mpr ⟨hqw, hq⟩
    have hQ : Q.Nonempty := ⟨q, hqQ⟩
    have hinf : δ₀ ≤ ‖w - q‖ := by
      dsimp only [δ₀]; rw [dite_eq_left hQ]; exact Finset.inf'_le (fun r ↦ ‖w - r‖) hqQ
    have hδ_le : δ ≤ δ₀ / 2 := min_le_right _ _
    linarith
  have hw_le_R : ‖w‖ ≤ R := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | rfl | ⟨α, rfl⟩
    · rw [norm_zero]; dsimp only [R]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun β _ ↦ norm_nonneg (z β)]
    · rw [norm_one]; dsimp only [R]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun β _ ↦ norm_nonneg (z β)]
    · have hle : ‖z α‖ ≤ ∑ β : Fin m, ‖z β‖ :=
        Finset.single_le_sum (fun β _ ↦ norm_nonneg (z β)) (Finset.mem_univ α)
      dsimp only [R]; linarith
  let cσ : ℝ := if w = 0 then 1 else min (δ ^ (2 * σ.floor - 2)) ((‖w‖ + δ) ^ (2 * σ.floor - 2))
  let cτ : ℝ := if w = 1 then 1 else
    min (δ ^ (2 * τ.floor - 2)) ((‖1 - w‖ + δ) ^ (2 * τ.floor - 2))
  let cθ : Fin m → ℝ := fun α ↦ if z α = w then 1 else
    min (δ ^ (2 * (θ α).floor - 2)) ((‖w - z α‖ + δ) ^ (2 * (θ α).floor - 2))
  have hcσ_pos : 0 < cσ := by
    dsimp only [cσ]; split_ifs
    · exact zero_lt_one
    · exact min_rpow_pos hδ_pos (by linarith [norm_nonneg w])
  have hcτ_pos : 0 < cτ := by
    dsimp only [cτ]; split_ifs
    · exact zero_lt_one
    · exact min_rpow_pos hδ_pos (by linarith [norm_nonneg (1 - w)])
  have hcθ_pos : ∀ α : Fin m, 0 < cθ α := fun α ↦ by
    dsimp only [cθ]; split_ifs
    · exact zero_lt_one
    · exact min_rpow_pos hδ_pos (by linarith [norm_nonneg (w - z α)])
  let cw : ℝ := cσ * cτ * (∏ α : Fin m, cθ α) * ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m
  have hcw_pos : 0 < cw :=
    mul_pos (mul_pos (mul_pos hcσ_pos hcτ_pos) (Finset.prod_pos fun α _ ↦ hcθ_pos α))
      (pow_pos (Real.rpow_pos_of_pos (by positivity) _) m)
  let fw : ℂ → ℂ := fun x ↦ sliceIntegrand z σ τ θ u' (w + x)
  have hfw_int : IntegrableOn fw (Metric.ball (0 : ℂ) δ) volume := by
    have hmp : MeasurePreserving (MeasurableEquiv.addLeft w) volume volume :=
      measurePreserving_add_left (volume : Measure ℂ) w
    have hpre : (MeasurableEquiv.addLeft w) ⁻¹' Metric.ball w δ = Metric.ball (0 : ℂ) δ := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.addLeft w).measurableEmbedding).mpr
      hf_int.integrableOn
  have hbound : ∀ x ∈ Metric.ball (0 : ℂ) δ, x ≠ 0 →
      cw * ‖x‖ ^ (2 * aw - 2 * (kw : ℝ)) ≤ ‖fw x‖ := by
    intro x hx hx0
    have hx_lt : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have haway : ∀ q ∈ P_bad, q ≠ w → δ ≤ ‖w + x - q‖ ∧ ‖w + x - q‖ ≤ ‖w - q‖ + δ := by
      intro q hq hqw
      have hsep := hδ_sep q hq hqw
      have htri1 := norm_sub_norm_le (w - q) (-x)
      have htri2 := norm_add_le (w - q) x
      rw [sub_neg_eq_add, norm_neg] at htri1
      rw [show w + x - q = (w - q) + x by ring]
      exact ⟨by linarith, by linarith⟩
    have hu0 : w + x ≠ 0 := by
      by_cases hw0 : w = 0
      · subst hw0; simpa using hx0
      · have h0 := haway 0 (Finset.mem_insert_self 0 _) (Ne.symm hw0)
        rw [sub_zero] at h0; exact norm_ne_zero_iff.mp (by linarith)
    have hu1 : w + x ≠ 1 := by
      by_cases hw1 : w = 1
      · subst hw1; intro h; apply hx0; linear_combination h
      · have h1 := haway 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)) (Ne.symm hw1)
        intro h; rw [h, sub_self, norm_zero] at h1; linarith
    have huz : ∀ α : Fin m, w + x ≠ z α := fun α ↦ by
      by_cases hzw : z α = w
      · rw [hzw]; intro h; apply hx0; linear_combination h
      · have hza := haway (z α) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem z (Finset.mem_univ α)))) hzw
        intro h; rw [h, sub_self, norm_zero] at hza; linarith
    have huu : ∀ i : Fin m, 1 / 2 ≤ ‖w + x - u' i‖ := fun i ↦ by
      have htri1 := norm_sub_norm_le (u' i) w
      have htri2 := norm_sub_norm_le (u' i - w) x
      rw [show w + x - u' i = -(u' i - w - x) by ring, norm_neg]
      linarith [(hu' i).1, hw_le_R, hx_lt, hδ_le_quarter]
    have huu_ne : ∀ i : Fin m, w + x ≠ u' i := fun i h ↦ by
      have h1 := huu i; rw [h, sub_self, norm_zero] at h1; linarith
    have hb0 : cσ * ‖x‖ ^ (if w = 0 then 2 * σ.floor - 2 else 0) ≤
        ‖w + x‖ ^ (2 * σ.floor - 2) := by
      by_cases hw0 : w = 0
      · subst hw0; simp [cσ]
      · have h0 := haway 0 (Finset.mem_insert_self 0 _) (Ne.symm hw0)
        simp only [sub_zero] at h0
        simp only [cσ, hw0, ↓reduceIte, Real.rpow_zero, mul_one]
        exact min_rpow_le hδ_pos h0.1 h0.2
    have hb1 : cτ * ‖x‖ ^ (if w = 1 then 2 * τ.floor - 2 else 0) ≤
        ‖1 - (w + x)‖ ^ (2 * τ.floor - 2) := by
      by_cases hw1 : w = 1
      · subst hw1; simp [cτ, norm_neg]
      · have h1 := haway 1 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)) (Ne.symm hw1)
        rw [norm_sub_rev w 1] at h1
        simp only [cτ, hw1, ↓reduceIte, Real.rpow_zero, mul_one]
        rw [norm_sub_rev (1 : ℂ) (w + x)]
        exact min_rpow_le hδ_pos h1.1 h1.2
    have hbθ : ∀ α : Fin m,
        cθ α * ‖x‖ ^ (if z α = w then 2 * (θ α).floor - 2 else 0) ≤
          ‖w + x - z α‖ ^ (2 * (θ α).floor - 2) := fun α ↦ by
      by_cases hzw : z α = w
      · simp [cθ, hzw]
      · have hza := haway (z α) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem z (Finset.mem_univ α)))) hzw
        simp only [cθ, hzw, ↓reduceIte, Real.rpow_zero, mul_one]
        exact min_rpow_le hδ_pos hza.1 hza.2
    have hbθ_prod :
        (∏ α : Fin m, cθ α) * ‖x‖ ^ ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0) ≤
          ∏ α : Fin m, ‖w + x - z α‖ ^ (2 * (θ α).floor - 2) := by
      have hprod_rpow : (∏ α : Fin m, ‖x‖ ^ (if z α = w then 2 * (θ α).floor - 2 else 0)) =
          ‖x‖ ^ ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0) := by
        classical
        induction (Finset.univ : Finset (Fin m)) using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx_pos]
      rw [← hprod_rpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun α _ ↦ mul_nonneg (hcθ_pos α).le (Real.rpow_nonneg hx_pos.le _))
        fun α _ ↦ hbθ α
    have hbu_prod : ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m ≤
        ∏ i : Fin m, ‖w + x - u' i‖ ^ (2 : ℝ) := by
      have hlhs : ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m = ∏ _i : Fin m, (1 / 2 : ℝ) ^ (2 : ℝ) := by simp
      rw [hlhs]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦
        Real.rpow_le_rpow (by positivity) (huu i) (by norm_num)
    have hexp_eq :
        (if w = 0 then 2 * σ.floor - 2 else 0) + (if w = 1 then 2 * τ.floor - 2 else 0) +
            ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0) =
          2 * aw - 2 * (kw : ℝ) := by
      have hsum_filter :
          ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0) =
            2 * (∑ α ∈ Sw, (θ α).floor) - 2 * (Sw.card : ℝ) := by
        rw [← Finset.sum_filter]
        change ∑ α ∈ Sw, (2 * (θ α).floor - 2) = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hkw_cast : (kw : ℝ) = (if w = 0 then (1 : ℝ) else 0) + (if w = 1 then 1 else 0) +
          (Sw.card : ℝ) := by
        dsimp only [kw]; push_cast; split_ifs <;> simp
      rw [hsum_filter, hkw_cast]
      dsimp only [aw]
      split_ifs <;> ring
    have hrpow_comb :
        ‖x‖ ^ (if w = 0 then 2 * σ.floor - 2 else 0) *
            ‖x‖ ^ (if w = 1 then 2 * τ.floor - 2 else 0) *
            ‖x‖ ^ ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0) =
          ‖x‖ ^ (2 * aw - 2 * (kw : ℝ)) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, hexp_eq]
    have hmul1 :
        cσ * ‖x‖ ^ (if w = 0 then 2 * σ.floor - 2 else 0) *
            (cτ * ‖x‖ ^ (if w = 1 then 2 * τ.floor - 2 else 0)) ≤
          ‖w + x‖ ^ (2 * σ.floor - 2) * ‖1 - (w + x)‖ ^ (2 * τ.floor - 2) :=
      mul_le_mul hb0 hb1 (mul_nonneg hcτ_pos.le (Real.rpow_nonneg hx_pos.le _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hmul2 :
        cσ * ‖x‖ ^ (if w = 0 then 2 * σ.floor - 2 else 0) *
            (cτ * ‖x‖ ^ (if w = 1 then 2 * τ.floor - 2 else 0)) *
            ((∏ α : Fin m, cθ α) *
              ‖x‖ ^ ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0)) ≤
          ‖w + x‖ ^ (2 * σ.floor - 2) * ‖1 - (w + x)‖ ^ (2 * τ.floor - 2) *
            ∏ α : Fin m, ‖w + x - z α‖ ^ (2 * (θ α).floor - 2) :=
      mul_le_mul hmul1 hbθ_prod
        (mul_nonneg (Finset.prod_nonneg fun α _ ↦ (hcθ_pos α).le) (Real.rpow_nonneg hx_pos.le _))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hmul3 := mul_le_mul hmul2 hbu_prod (pow_nonneg (Real.rpow_nonneg (by positivity) _) m)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.prod_nonneg fun α _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    rw [norm_sliceIntegrand z σ τ θ u' hu0 hu1 huz huu_ne]
    calc cw * ‖x‖ ^ (2 * aw - 2 * (kw : ℝ))
        = cσ * ‖x‖ ^ (if w = 0 then 2 * σ.floor - 2 else 0) *
            (cτ * ‖x‖ ^ (if w = 1 then 2 * τ.floor - 2 else 0)) *
            ((∏ α : Fin m, cθ α) *
              ‖x‖ ^ ∑ α : Fin m, (if z α = w then 2 * (θ α).floor - 2 else 0)) *
            ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ m := by
          rw [← hrpow_comb]; dsimp only [cw]; ring
      _ ≤ _ := hmul3
  have hrad := integrableOn_rpow_add_one_of_polar measurableSet_ball measurableSet_Ioo
    Ioo_subset_Ioi_self
    (fun q hq ↦ by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq.1.1]
      exact hq.1.2)
    hcw_pos hbound hfw_int
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos] at hrad
  linarith

private lemma integrable_neretinMainLemmaIntegrand_mp {m : ℕ} {z : Fin m → ℂ}
    {σ τ : FieldExponent} {θ : Fin m → FieldExponent}
    (hint : Integrable (neretinMainLemmaIntegrand z σ τ θ) volume) :
    IsNeretinMainLemmaConv σ τ θ ∧ Function.Injective z ∧
      (∀ α : Fin m, z α ≠ 0) ∧ (∀ α : Fin m, z α ≠ 1) := by
  obtain ⟨u', hu', hslice⟩ := exists_integrable_slice_of_integrable hint
  have hsum_lt : (σ + τ + ∑ α : Fin m, θ α).floor < 1 :=
    sliceIntegrand_sum_lt_one hu' hslice
  have hS_lt : σ.floor + τ.floor + ∑ α : Fin m, (θ α).floor < 1 := by
    rwa [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum] at hsum_lt
  let S₀ : Finset (Fin m) := Finset.univ.filter fun α ↦ z α = 0
  let S₁ : Finset (Fin m) := Finset.univ.filter fun α ↦ z α = 1
  let T : Finset ℂ := ((Finset.image z Finset.univ).erase 1).erase 0
  have h0_lt : (S₀.card : ℝ) < σ.floor + ∑ α ∈ S₀, (θ α).floor := by
    have h := sliceIntegrand_local_lt hu' hslice (w := 0) (Finset.mem_insert_self 0 _)
    simpa [S₀, zero_ne_one] using h
  have h1_lt : (S₁.card : ℝ) < τ.floor + ∑ α ∈ S₁, (θ α).floor := by
    have h := sliceIntegrand_local_lt hu' hslice (w := 1)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
    simpa [S₁, one_ne_zero] using h
  have hT_lt : ∀ w ∈ T,
      ((Finset.univ.filter fun α ↦ z α = w).card - 1 : ℕ) <
        ∑ α ∈ Finset.univ.filter (fun α ↦ z α = w), (θ α).floor := fun w hw ↦ by
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have hw1 : w ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hw_img : w ∈ Finset.image z Finset.univ :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hw_mem : w ∈ insert (0 : ℂ) (insert (1 : ℂ) (Finset.image z Finset.univ)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw_img)
    have h := sliceIntegrand_local_lt hu' hslice (w := w) hw_mem
    have hne : (Finset.univ.filter fun α ↦ z α = w).Nonempty := by
      obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hw_img
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩⟩
    have hcard_ge : 1 ≤ (Finset.univ.filter fun α ↦ z α = w).card :=
      Finset.card_pos.mpr hne
    simp only [hw0, hw1, ↓reduceIte, zero_add] at h
    rw [Nat.cast_sub hcard_ge, Nat.cast_one]
    linarith
  have hsum_θ :
      (∑ α ∈ S₀, (θ α).floor) + (∑ α ∈ S₁, (θ α).floor) +
          ∑ w ∈ T, ∑ α ∈ Finset.univ.filter (fun α ↦ z α = w), (θ α).floor =
        ∑ α : Fin m, (θ α).floor := by
    let P : Finset ℂ := insert 0 (insert 1 T)
    have hmaps : ∀ α ∈ (Finset.univ : Finset (Fin m)), z α ∈ P := fun α _ ↦ by
      by_cases h0 : z α = 0
      · simp [P, h0]
      · by_cases h1 : z α = 1
        · simp [P, h1]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨h0, Finset.mem_erase.mpr ⟨h1, Finset.mem_image_of_mem z
              (Finset.mem_univ α)⟩⟩))
    have hpart := (Finset.sum_fiberwise_of_maps_to hmaps (fun α ↦ (θ α).floor)).symm
    have h0_nmem : (0 : ℂ) ∉ insert 1 T := by simp [T]
    have h1_nmem : (1 : ℂ) ∉ T := by simp [T]
    rw [Finset.sum_insert h0_nmem, Finset.sum_insert h1_nmem] at hpart
    dsimp only [S₀, S₁]
    rw [hpart]; ring
  let K : ℕ := S₀.card + S₁.card +
    ∑ w ∈ T, ((Finset.univ.filter fun α ↦ z α = w).card - 1)
  have hK_lt : (K : ℝ) < 1 := by
    have hT_sum : (∑ w ∈ T, (((Finset.univ.filter fun α ↦ z α = w).card - 1 : ℕ) : ℝ)) ≤
        ∑ w ∈ T, ∑ α ∈ Finset.univ.filter (fun α ↦ z α = w), (θ α).floor :=
      Finset.sum_le_sum fun w hw ↦ (hT_lt w hw).le
    have hK_cast : (K : ℝ) = (S₀.card : ℝ) + (S₁.card : ℝ) +
        ∑ w ∈ T, (((Finset.univ.filter fun α ↦ z α = w).card - 1 : ℕ) : ℝ) := by
      dsimp only [K]; push_cast; rfl
    linarith
  have hK_zero : K = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hK_lt)
  have hS0_empty : S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
  have hS1_empty : S₁ = ∅ := Finset.card_eq_zero.mp (by omega)
  have hT_card : ∀ w ∈ T, (Finset.univ.filter fun α ↦ z α = w).card = 1 := fun w hw ↦ by
    have hsum_z : ∑ u ∈ T, ((Finset.univ.filter fun α ↦ z α = u).card - 1) = 0 := by omega
    have h0 := (Finset.sum_eq_zero_iff.mp hsum_z) w hw
    have hw_img : w ∈ Finset.image z Finset.univ :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hw_img
    have hpos : 0 < (Finset.univ.filter fun β ↦ z β = w).card :=
      Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩⟩
    omega
  have hz0 : ∀ α : Fin m, z α ≠ 0 := fun α hα ↦ by
    have hmem : α ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
    rw [hS0_empty] at hmem; simp at hmem
  have hz1 : ∀ α : Fin m, z α ≠ 1 := fun α hα ↦ by
    have hmem : α ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
    rw [hS1_empty] at hmem; simp at hmem
  have hz_inj : Function.Injective z := fun α β hab ↦ by
    have hmemT : z α ∈ T := Finset.mem_erase.mpr ⟨hz0 α, Finset.mem_erase.mpr ⟨hz1 α,
      Finset.mem_image_of_mem z (Finset.mem_univ α)⟩⟩
    have hcard := hT_card (z α) hmemT
    exact Finset.card_le_one.mp hcard.le α (Finset.mem_filter.mpr ⟨Finset.mem_univ α, rfl⟩)
      β (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hab.symm⟩)
  have hσ_pos : 0 < σ.floor := by
    rw [hS0_empty, Finset.card_empty, Finset.sum_empty, Nat.cast_zero, add_zero] at h0_lt
    exact h0_lt
  have hτ_pos : 0 < τ.floor := by
    rw [hS1_empty, Finset.card_empty, Finset.sum_empty, Nat.cast_zero, add_zero] at h1_lt
    exact h1_lt
  have hθ_pos : ∀ α : Fin m, 0 < (θ α).floor := fun α ↦ by
    have hmemT : z α ∈ T := Finset.mem_erase.mpr ⟨hz0 α, Finset.mem_erase.mpr ⟨hz1 α,
      Finset.mem_image_of_mem z (Finset.mem_univ α)⟩⟩
    have h := hT_lt (z α) hmemT
    have hfilt : (Finset.univ.filter fun β ↦ z β = z α) = {α} := by
      ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hb ↦ hz_inj hb, fun hb ↦ hb ▸ rfl⟩
    simpa [hfilt] using h
  exact ⟨⟨hσ_pos, hτ_pos, hθ_pos, hsum_lt⟩, hz_inj, hz0, hz1⟩

/-- Sharp necessary and sufficient condition for Lebesgue integrability of
`neretinMainLemmaIntegrand` on `Fin (m + 1) → ℂ`. -/
theorem integrable_neretinMainLemmaIntegrand_iff {m : ℕ} (z : Fin m → ℂ)
    (σ τ : FieldExponent) (θ : Fin m → FieldExponent) :
    Integrable (neretinMainLemmaIntegrand z σ τ θ) volume ↔
      IsNeretinMainLemmaConv σ τ θ ∧ Function.Injective z ∧
        (∀ α : Fin m, z α ≠ 0) ∧ (∀ α : Fin m, z α ≠ 1) :=
  ⟨integrable_neretinMainLemmaIntegrand_mp,
    fun ⟨hconv, hz, hz0, hz1⟩ ↦ integrable_neretinMainLemmaIntegrand hz hz0 hz1 hconv⟩

/-- Sharp necessary and sufficient exponent condition for Lebesgue integrability of
`neretinMainLemmaIntegrand` at generic external points `z`. -/
theorem integrable_neretinMainLemmaIntegrand_iff_of_generic {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (hz0 : ∀ α : Fin m, z α ≠ 0) (hz1 : ∀ α : Fin m, z α ≠ 1)
    (σ τ : FieldExponent) (θ : Fin m → FieldExponent) :
    Integrable (neretinMainLemmaIntegrand z σ τ θ) volume ↔ IsNeretinMainLemmaConv σ τ θ := by
  rw [integrable_neretinMainLemmaIntegrand_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz, hz0, hz1⟩⟩

/-- Degenerate external points (`z α = 0`, `z α = 1`, or `¬ Function.Injective z`) always prevent
Lebesgue integrability of `neretinMainLemmaIntegrand`. -/
theorem not_integrable_neretinMainLemmaIntegrand_of_degenerate {m : ℕ} {z : Fin m → ℂ}
    (hdeg : (∃ α : Fin m, z α = 0) ∨ (∃ α : Fin m, z α = 1) ∨ ¬ Function.Injective z)
    (σ τ : FieldExponent) (θ : Fin m → FieldExponent) :
    ¬ Integrable (neretinMainLemmaIntegrand z σ τ θ) volume := by
  rw [integrable_neretinMainLemmaIntegrand_iff]
  rintro ⟨_, hz, hz0, hz1⟩
  rcases hdeg with ⟨α, hα⟩ | ⟨α, hα⟩ | hninj
  · exact hz0 α hα
  · exact hz1 α hα
  · exact hninj hz

/-! ### 3. Exact `ENNReal` norm integral and evaluation of the Main Lemma -/

/-- Exact factored `ENNReal` Lebesgue integral of `‖neretinMainLemmaIntegrand z σ τ θ u‖ₑ` for
generic `z` and convergent exponents `IsNeretinMainLemmaConv σ τ θ`. -/
theorem lintegral_norm_neretinMainLemmaIntegrand_eq {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (hz0 : ∀ α : Fin m, z α ≠ 0) (hz1 : ∀ α : Fin m, z α ≠ 1)
    {σ τ : FieldExponent} {θ : Fin m → FieldExponent} (hconv : IsNeretinMainLemmaConv σ τ θ) :
    ∫⁻ u : Fin (m + 1) → ℂ, ‖neretinMainLemmaIntegrand z σ τ θ u‖ₑ =
      ENNReal.ofReal (((m + 1).factorial : ℝ) * π ^ (m + 1) *
        ((gammaC (FieldExponent.ofComplex σ.floor) * gammaC (FieldExponent.ofComplex τ.floor) *
          ∏ α : Fin m, gammaC (FieldExponent.ofComplex (θ α).floor)) /
          gammaC (FieldExponent.ofComplex ((σ + τ + ∑ α : Fin m, θ α).floor : ℂ))).re) *
        ‖(∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
            fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
            fieldPow (z β - z α) (θ α - FieldExponent.half))‖ₑ := by
  obtain ⟨hσ, hτ, hθ, hsum⟩ := hconv
  let α : Fin (m + 2) → FieldExponent := Fin.snoc (Fin.snoc θ σ) τ
  have hpos : ∀ j : Fin (m + 2), 0 < (α j).floor :=
    Fin.lastCases (by simpa [α] using hτ)
      (Fin.lastCases (by simpa [α] using hσ) fun i ↦ by simpa [α] using hθ i)
  have hsum_eq : ∑ j : Fin (m + 2), α j = σ + τ + ∑ i : Fin m, θ i := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [α, Fin.snoc_last, Fin.snoc_castSucc]; abel
  have hsum' : (∑ j : Fin (m + 2), α j).floor < 1 := by rwa [hsum_eq]
  have hdir := lintegral_norm_dirichletCIntegrand_eq hpos hsum'
  have hprod_gamma :
      (∏ j : Fin (m + 2), gammaC (FieldExponent.ofComplex ((α j).floor : ℂ))) =
        gammaC (FieldExponent.ofComplex σ.floor) * gammaC (FieldExponent.ofComplex τ.floor) *
          ∏ i : Fin m, gammaC (FieldExponent.ofComplex (θ i).floor) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [α, Fin.snoc_last, Fin.snoc_castSucc]; ring
  rw [hprod_gamma, hsum_eq] at hdir
  have hdir_enorm :
      ∫⁻ v : Fin (m + 1) → ℂ, ‖dirichletCIntegrand α v‖ₑ =
        ENNReal.ofReal (π ^ (m + 1) *
          ((gammaC (FieldExponent.ofComplex σ.floor) * gammaC (FieldExponent.ofComplex τ.floor) *
            ∏ α : Fin m, gammaC (FieldExponent.ofComplex (θ α).floor)) /
            gammaC (FieldExponent.ofComplex ((σ + τ + ∑ α : Fin m, θ α).floor : ℂ))).re) := by
    simp_rw [← ofReal_norm]; exact hdir
  have hsign : ‖(-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff)‖ₑ = 1 := by
    rw [← ofReal_norm, norm_zpow, norm_neg, norm_one, one_zpow, ENNReal.ofReal_one]
  have hfac_nonneg : 0 ≤ ((m + 1).factorial : ℝ) := Nat.cast_nonneg _
  rw [show neretinMainLemmaIntegrand z σ τ θ = _ from
    funext (neretinMainLemmaIntegrand_def z σ τ θ),
    lintegral_neretinPrimary_step5 hz hz0 hz1 σ τ θ]
  simp_rw [step5Dirichlet_eq_dirichletCIntegrand σ τ θ]
  rw [hdir_enorm, mul_assoc ((-1 : ℂ) ^ _), eNorm_mul, hsign, one_mul,
    show ((m + 1).factorial : ℝ≥0∞) = ENNReal.ofReal ((m + 1).factorial : ℝ) by simp,
    mul_right_comm, ← ENNReal.ofReal_mul hfac_nonneg, ← mul_assoc]

/-- Exact `ENNReal` Lebesgue integral of `‖neretinMainLemmaIntegrand z σ τ θ u‖ₑ` expressed
directly as `‖neretinMainLemmaRHS‖ₑ` at diagonal floor weights. -/
theorem lintegral_norm_neretinMainLemmaIntegrand_eq_rhs {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (hz0 : ∀ α : Fin m, z α ≠ 0) (hz1 : ∀ α : Fin m, z α ≠ 1)
    {σ τ : FieldExponent} {θ : Fin m → FieldExponent} (hconv : IsNeretinMainLemmaConv σ τ θ) :
    ∫⁻ u : Fin (m + 1) → ℂ, ‖neretinMainLemmaIntegrand z σ τ θ u‖ₑ =
      ‖neretinMainLemmaRHS z (FieldExponent.ofComplex σ.floor)
        (FieldExponent.ofComplex τ.floor) (fun α ↦ FieldExponent.ofComplex (θ α).floor)‖ₑ := by
  let σ₀ := FieldExponent.ofComplex σ.floor
  let τ₀ := FieldExponent.ofComplex τ.floor
  let θ₀ : Fin m → FieldExponent := fun α ↦ FieldExponent.ofComplex (θ α).floor
  have hconv₀ : IsNeretinMainLemmaConv σ₀ τ₀ θ₀ := by
    obtain ⟨hσ, hτ, hθ, hsum⟩ := hconv
    refine ⟨by simpa [σ₀] using hσ, by simpa [τ₀] using hτ,
      fun α ↦ by simpa [θ₀] using hθ α, ?_⟩
    rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum]
    rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum] at hsum
    simpa [σ₀, τ₀, θ₀] using hsum
  have hint_norm : Integrable (fun u : Fin (m + 1) → ℂ ↦
      ‖neretinMainLemmaIntegrand z σ τ θ u‖) volume :=
    (integrable_neretinMainLemmaIntegrand hz hz0 hz1 hconv).norm
  have hcast : ((∫ u : Fin (m + 1) → ℂ, ‖neretinMainLemmaIntegrand z σ τ θ u‖ : ℝ) : ℂ) =
      neretinMainLemmaIntegral z σ₀ τ₀ θ₀ := by
    rw [← integral_complex_ofReal, neretinMainLemmaIntegral_def]
    exact integral_congr_ae (Eventually.of_forall
      (norm_neretinMainLemmaIntegrand_eq_ofComplex z σ τ θ))
  have h_eval : neretinMainLemmaIntegral z σ₀ τ₀ θ₀ = neretinMainLemmaRHS z σ₀ τ₀ θ₀ := by
    rw [neretinMainLemmaIntegral_def]
    simp_rw [neretinMainLemmaIntegrand_def]
    rw [integral_neretinPrimary_step5 hz hz0 hz1 σ₀ τ₀ θ₀]
    simp_rw [step5Dirichlet_eq_dirichletCIntegrand σ₀ τ₀ θ₀]
    rw [← dirichletC_def]
    obtain ⟨hσ₀, hτ₀, hθ₀, hsum₀⟩ := hconv₀
    rw [dirichletC_snoc_snoc hθ₀ hσ₀ hτ₀ hsum₀, neretinMainLemmaRHS_def]
    ring
  rw [h_eval] at hcast
  have hre : (∫ u : Fin (m + 1) → ℂ, ‖neretinMainLemmaIntegrand z σ τ θ u‖) =
      (neretinMainLemmaRHS z σ₀ τ₀ θ₀).re := by
    simpa only [ofReal_re] using congrArg Complex.re hcast
  have him : (neretinMainLemmaRHS z σ₀ τ₀ θ₀).im = 0 := by
    simpa only [ofReal_im] using (congrArg Complex.im hcast).symm
  have hnonneg : 0 ≤ (neretinMainLemmaRHS z σ₀ τ₀ θ₀).re := by
    rw [← hre]; exact integral_nonneg fun _ ↦ norm_nonneg _
  have hlhs : ∫⁻ u : Fin (m + 1) → ℂ, ‖neretinMainLemmaIntegrand z σ τ θ u‖ₑ =
      ENNReal.ofReal (∫ u : Fin (m + 1) → ℂ, ‖neretinMainLemmaIntegrand z σ τ θ u‖) := by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal hint_norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  have hnorm_rhs : ‖neretinMainLemmaRHS z σ₀ τ₀ θ₀‖ = (neretinMainLemmaRHS z σ₀ τ₀ θ₀).re := by
    have hreal : neretinMainLemmaRHS z σ₀ τ₀ θ₀ = ((neretinMainLemmaRHS z σ₀ τ₀ θ₀).re : ℂ) :=
      Complex.ext rfl him
    conv_lhs => rw [hreal]
    rw [norm_real, Real.norm_of_nonneg hnonneg]
  rw [hlhs, hre, ← hnorm_rhs, ofReal_norm]

/-- For real weights `a, b, c α > 0` with `a + b + ∑ α, c α < 1` and generic external points
`z : Fin m → ℂ`, `neretinMainLemmaRHS` is real and strictly positive. -/
theorem neretinMainLemmaRHS_ofComplex_real_pos {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α : Fin m, z α ≠ 0) (hz1 : ∀ α : Fin m, z α ≠ 1) {a b : ℝ} {c : Fin m → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : ∀ α : Fin m, 0 < c α)
    (hsum : a + b + ∑ α : Fin m, c α < 1) :
    0 < (neretinMainLemmaRHS z (FieldExponent.ofComplex a) (FieldExponent.ofComplex b)
        (fun α ↦ FieldExponent.ofComplex (c α))).re ∧
      (neretinMainLemmaRHS z (FieldExponent.ofComplex a) (FieldExponent.ofComplex b)
        (fun α ↦ FieldExponent.ofComplex (c α))).im = 0 := by
  let σ := FieldExponent.ofComplex a
  let τ := FieldExponent.ofComplex b
  let θ : Fin m → FieldExponent := fun α ↦ FieldExponent.ofComplex (c α)
  let α_dir : Fin (m + 2) → FieldExponent := Fin.snoc (Fin.snoc θ σ) τ
  let r_dir : Fin (m + 2) → ℝ := Fin.snoc (Fin.snoc c a) b
  have hr_pos : ∀ j : Fin (m + 2), 0 < r_dir j :=
    Fin.lastCases (by simpa [r_dir] using hb)
      (Fin.lastCases (by simpa [r_dir] using ha) fun i ↦ by simpa [r_dir] using hc i)
  have hr_sum : ∑ j : Fin (m + 2), r_dir j < 1 := by
    have heq : ∑ j : Fin (m + 2), r_dir j = a + b + ∑ α : Fin m, c α := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [r_dir, Fin.snoc_last, Fin.snoc_castSucc]; ring
    rwa [heq]
  have hα_dir_eq : α_dir = fun j : Fin (m + 2) ↦ FieldExponent.ofComplex (r_dir j : ℂ) := by
    ext j <;> refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) j <;>
      simp [α_dir, r_dir, σ, τ, θ]
  have hdir_pos := dirichletC_ofComplex_real_pos hr_pos hr_sum
  have hdir_eval :
      dirichletC (fun j : Fin (m + 2) ↦ FieldExponent.ofComplex (r_dir j : ℂ)) =
        (π : ℂ) ^ (m + 1) * ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
          gammaC (σ + τ + ∑ α : Fin m, θ α)) := by
    rw [← hα_dir_eq]; dsimp only [α_dir]
    refine (dirichletC_snoc_snoc (θ := θ) (σ := σ) (τ := τ)
      (fun α ↦ by simpa [θ, FieldExponent.floor_ofComplex, ofReal_re] using hc α)
      (by simpa [σ, FieldExponent.floor_ofComplex, ofReal_re] using ha)
      (by simpa [τ, FieldExponent.floor_ofComplex, ofReal_re] using hb) ?_).trans
      (mul_div_assoc _ _ _)
    rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum]
    simpa [σ, τ, θ, FieldExponent.floor_ofComplex, ofReal_re] using hsum
  rw [hdir_eval] at hdir_pos
  have hpow_real : ∀ (w : ℂ) (r : ℝ), w ≠ 0 →
      fieldPow w (FieldExponent.ofComplex r) = ((‖w‖ ^ (2 * r) : ℝ) : ℂ) := fun w r hw ↦ by
    rw [fieldPow_ofComplex_of_ne_zero hw, ← ofReal_cpow (sq_nonneg ‖w‖),
      ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
  have hz_prod_eq :
      (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
          fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) =
        ((∏ α : Fin m, ‖z α‖ ^ (2 * (a + c α - 1)) *
          ‖1 - z α‖ ^ (2 * (b + c α - 1)) : ℝ) : ℂ) := by
    rw [ofReal_prod]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have h1 : σ + θ α - FieldExponent.unit = FieldExponent.ofComplex (a + c α - 1 : ℝ) := by
      rw [FieldExponent.unit_def]; ext <;> simp [σ, θ]
    have h2 : τ + θ α - FieldExponent.unit = FieldExponent.ofComplex (b + c α - 1 : ℝ) := by
      rw [FieldExponent.unit_def]; ext <;> simp [τ, θ]
    rw [h1, h2, hpow_real (z α) _ (hz0 α), hpow_real (1 - z α) _ (sub_ne_zero.mpr (hz1 α).symm),
      ← ofReal_mul]
  have hoff_eq :
      (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α - FieldExponent.half)) =
        ((∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, ‖z β - z α‖ ^ (2 * (c α - 1 / 2)) : ℝ) : ℂ) := by
    rw [ofReal_prod]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [ofReal_prod]; refine Finset.prod_congr rfl fun β hβ ↦ ?_
    have h1 : θ α - FieldExponent.half = FieldExponent.ofComplex (c α - 1 / 2 : ℝ) := by
      rw [FieldExponent.half_def]; ext <;> simp [θ]
    rw [h1, hpow_real (z β - z α) _ (sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hβ)))]
  have hz_pos : 0 < ∏ α : Fin m, ‖z α‖ ^ (2 * (a + c α - 1)) *
      ‖1 - z α‖ ^ (2 * (b + c α - 1)) :=
    Finset.prod_pos fun α _ ↦ mul_pos
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hz0 α)) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz1 α).symm)) _)
  have hoff_pos : 0 < ∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
      ‖z β - z α‖ ^ (2 * (c α - 1 / 2)) :=
    Finset.prod_pos fun α _ ↦ Finset.prod_pos fun β hβ ↦
      Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hβ)))) _
  have hsign : (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) = 1 := by
    simp [θ]
  let q : ℝ := ((π : ℂ) ^ (m + 1) * ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
    gammaC (σ + τ + ∑ α : Fin m, θ α))).re
  have hq_eq : (π : ℂ) ^ (m + 1) * ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
      gammaC (σ + τ + ∑ α : Fin m, θ α)) = (q : ℂ) := Complex.ext rfl hdir_pos.2
  have hrhs_real :
      neretinMainLemmaRHS z σ τ θ =
        (((m + 1).factorial : ℝ) * q *
          (∏ α : Fin m, ‖z α‖ ^ (2 * (a + c α - 1)) * ‖1 - z α‖ ^ (2 * (b + c α - 1))) *
          (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, ‖z β - z α‖ ^ (2 * (c α - 1 / 2))) : ℝ) := by
    rw [neretinMainLemmaRHS_def, hsign, one_mul, hz_prod_eq, hoff_eq,
      show (π : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) *
          ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
            gammaC (σ + τ + ∑ α : Fin m, θ α)) =
        ((m + 1).factorial : ℂ) *
          ((π : ℂ) ^ (m + 1) * ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
            gammaC (σ + τ + ∑ α : Fin m, θ α))) by ring,
      hq_eq]
    push_cast; rfl
  rw [hrhs_real, ofReal_re, ofReal_im]
  exact ⟨mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hdir_pos.1) hz_pos)
    hoff_pos, rfl⟩

/-- Neretin's complex Selberg Main Lemma (`eq:lemma-1`): for generic external points
`z : Fin m → ℂ` (pairwise distinct and avoiding `0` and `1`) and convergent exponents
`IsNeretinMainLemmaConv σ τ θ`, `neretinMainLemmaIntegral z σ τ θ` evaluates to
`neretinMainLemmaRHS z σ τ θ`. -/
theorem neretinMainLemmaIntegral_eq {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α : Fin m, z α ≠ 0) (hz1 : ∀ α : Fin m, z α ≠ 1) {σ τ : FieldExponent}
    {θ : Fin m → FieldExponent} (hconv : IsNeretinMainLemmaConv σ τ θ) :
    neretinMainLemmaIntegral z σ τ θ = neretinMainLemmaRHS z σ τ θ := by
  obtain ⟨hσ, hτ, hθ, hsum⟩ := hconv
  rw [neretinMainLemmaIntegral_def]
  simp_rw [neretinMainLemmaIntegrand_def]
  rw [integral_neretinPrimary_step5 hz hz0 hz1 σ τ θ]
  simp_rw [step5Dirichlet_eq_dirichletCIntegrand σ τ θ]
  rw [← dirichletC_def, dirichletC_snoc_snoc hθ hσ hτ hsum, neretinMainLemmaRHS_def]
  ring

/-! ### 4. Remark on off-diagonal `z_β - z_α` factors -/

private theorem prod_univ_erase_eq_prod_Ioi_main {n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin n → Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  have huniv : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, f i j := by
    rw [Finset.prod_sigma' Finset.univ Finset.Iio f,
      Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j ↦ f j i)]
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j by
    simp_rw [huniv, Finset.prod_union (hdisj _), Finset.prod_mul_distrib], hswap, mul_comm]

/-- Separating the `FieldExponent.half` denominator from
`∏ α, ∏ β ≠ α, fieldPow (z β - z α) (θ α - FieldExponent.half)` yields the ordered product
`∏ α, ∏ β > α, fieldPow (z β - z α) (-FieldExponent.unit)`. -/
theorem prod_erase_fieldPow_sub_half_eq_mul_Ioi_neg_unit {m : ℕ} (z : Fin m → ℂ)
    (θ : Fin m → FieldExponent) :
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
        fieldPow (z β - z α) (θ α - FieldExponent.half)) =
      (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α)) *
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (-FieldExponent.unit) := by
  have hsplit :
      (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z β - z α) (θ α - FieldExponent.half)) =
        (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α)) *
          ∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (-FieldExponent.half) := by
    simp_rw [sub_eq_add_neg, fieldPow_add, Finset.prod_mul_distrib]
  have hhalf_symm : ∀ α β : Fin m,
      fieldPow (z α - z β) (-FieldExponent.half) = fieldPow (z β - z α) (-FieldExponent.half) :=
    fun α β ↦ by
    rw [← neg_sub (z β) (z α), fieldPow_neg_left, FieldExponent.neg_diff, FieldExponent.half_diff,
      neg_zero, zpow_zero, one_mul]
  have hunit_comb :
      (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (-FieldExponent.half)) =
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (-FieldExponent.unit) := by
    rw [prod_univ_erase_eq_prod_Ioi_main
      (fun α β ↦ fieldPow (z β - z α) (-FieldExponent.half))]
    have hswap :
        (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (-FieldExponent.half)) =
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (-FieldExponent.half) :=
      Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ hhalf_symm α β
    rw [hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    rw [← fieldPow_add, ← neg_add, FieldExponent.half_add_half]
  rw [hsplit, hunit_comb]

/-- Exact signed Remark identity uniting `(z_β - z_α)^(θ_α - 1/2)` over `α ≠ β` into ordered pairs
`α < β` with exponent `θ_α + θ_β - 1`. -/
theorem prod_erase_fieldPow_sub_half_eq_sign_Ioi {m : ℕ} (z : Fin m → ℂ)
    (θ : Fin m → FieldExponent) :
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
        fieldPow (z β - z α) (θ α - FieldExponent.half)) =
      (-1 : ℂ) ^ (∑ α : Fin m, ∑ β ∈ Finset.Ioi α, (θ β).diff) *
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α,
          fieldPow (z β - z α) (θ α + θ β - FieldExponent.unit) := by
  have hflip : ∀ α β : Fin m,
      fieldPow (z α - z β) (θ β - FieldExponent.half) =
        (-1 : ℂ) ^ (θ β).diff * fieldPow (z β - z α) (θ β - FieldExponent.half) :=
    fun α β ↦ by
    rw [← neg_sub (z β) (z α), fieldPow_neg_left, FieldExponent.sub_diff, FieldExponent.half_diff,
      sub_zero]
  have hsign : ∀ (s : Finset (Fin m)) (f : Fin m → ℤ),
      (∏ i ∈ s, (-1 : ℂ) ^ f i) = (-1 : ℂ) ^ (∑ i ∈ s, f i) := fun s f ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  have hexp : ∀ a b : FieldExponent,
      (a - FieldExponent.half) + (b - FieldExponent.half) = a + b - FieldExponent.unit :=
    fun a b ↦ by
    rw [← FieldExponent.half_add_half]; abel
  rw [prod_univ_erase_eq_prod_Ioi_main (fun α β ↦ fieldPow (z β - z α) (θ α - FieldExponent.half))]
  have hrhs_sign :
      (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (θ β - FieldExponent.half)) =
        (-1 : ℂ) ^ (∑ α : Fin m, ∑ β ∈ Finset.Ioi α, (θ β).diff) *
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (θ β - FieldExponent.half) := by
    simp_rw [hflip, Finset.prod_mul_distrib, hsign]
  rw [hrhs_sign]
  have hcomb :
      (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (θ α - FieldExponent.half)) *
          (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (θ β - FieldExponent.half)) =
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α,
          fieldPow (z β - z α) (θ α + θ β - FieldExponent.unit) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    rw [← fieldPow_add, hexp]
  rw [← mul_assoc, mul_comm _ ((-1 : ℂ) ^ _), mul_assoc, hcomb]

/-- Sign-existential form uniting the off-diagonal difference products into ordered pairs `α < β`:
`± ∏ α < β, (z β - z α) ^ (θ α + θ β - 1)`. -/
theorem exists_sign_prod_erase_fieldPow_mul_Ioi_neg_unit {m : ℕ} (z : Fin m → ℂ)
    (θ : Fin m → FieldExponent) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α)) *
          (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) (-FieldExponent.unit)) =
        (s : ℂ) * ∏ α : Fin m, ∏ β ∈ Finset.Ioi α,
          fieldPow (z β - z α) (θ α + θ β - FieldExponent.unit) := by
  let k : ℤ := ∑ α : Fin m, ∑ β ∈ Finset.Ioi α, (θ β).diff
  refine ⟨(-1 : ℤ) ^ k.natAbs, neg_one_pow_eq_or ℤ k.natAbs, ?_⟩
  have hsign : (((-1 : ℤ) ^ k.natAbs : ℤ) : ℂ) = (-1 : ℂ) ^ k := by
    rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hev : Even k.natAbs := by
        obtain ⟨s, hs⟩ : ∃ s : ℕ, k.natAbs = 2 * s := by
          refine ⟨r.natAbs, ?_⟩
          have hk : k = 2 * r := by rw [hr]; ring
          rw [hk, Int.natAbs_mul]; norm_num
        exact ⟨s, by rw [hs, two_mul]⟩
      have h1 : (-1 : ℂ) ^ k = 1 := by
        rw [hr, show r + r = 2 * r by ring, zpow_mul]; simp
      have h2 : (-1 : ℤ) ^ k.natAbs = 1 := hev.neg_one_pow
      rw [h1, h2, Int.cast_one]
    · have hodd : Odd k.natAbs := by
        have hk : k.natAbs % 2 = 1 := by omega
        exact Nat.odd_iff.mpr hk
      have h1 : (-1 : ℂ) ^ k = -1 := by
        rw [hr, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]; simp
      have h2 : (-1 : ℤ) ^ k.natAbs = -1 := hodd.neg_one_pow
      rw [h1, h2, Int.cast_neg, Int.cast_one]
  rw [hsign, ← prod_erase_fieldPow_sub_half_eq_mul_Ioi_neg_unit,
    prod_erase_fieldPow_sub_half_eq_sign_Ioi]

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for `neretinMainLemmaIntegral_eq` at `m = 1` (`n = 2`) with nonzero
angular spin `θ 0 = ⟨3 / 4, 1⟩` and `z = ![2]`: the integral converges and equals `16 * π ^ 2`. -/
theorem neretinMainLemmaIntegral_one_spin_witness :
    let z : Fin 1 → ℂ := ![2]
    let σ : FieldExponent := ⟨1 / 4, 0⟩
    let τ : FieldExponent := ⟨1 / 4, 0⟩
    let θ : Fin 1 → FieldExponent := ![⟨3 / 4, 1⟩]
    Function.Injective z ∧ (∀ α : Fin 1, z α ≠ 0) ∧ (∀ α : Fin 1, z α ≠ 1) ∧
      IsNeretinMainLemmaConv σ τ θ ∧
      neretinMainLemmaIntegral z σ τ θ = 16 * (π : ℂ) ^ 2 := by
  intro z σ τ θ
  have hz : Function.Injective z := fun a b _ ↦ Subsingleton.elim a b
  have hz0 : ∀ α : Fin 1, z α ≠ 0 := fun α ↦ by fin_cases α; norm_num [z]
  have hz1 : ∀ α : Fin 1, z α ≠ 1 := fun α ↦ by fin_cases α; norm_num [z]
  have hconv : IsNeretinMainLemmaConv σ τ θ := by
    refine ⟨?_, ?_, fun α ↦ ?_, ?_⟩
    · rw [FieldExponent.floor_eq_fst_sub]; norm_num [σ]
    · rw [FieldExponent.floor_eq_fst_sub]; norm_num [τ]
    · fin_cases α; rw [FieldExponent.floor_eq_fst_sub]; norm_num [θ]
    · rw [FieldExponent.floor_add, FieldExponent.floor_add, Fin.sum_univ_one]
      simp only [FieldExponent.floor_eq_fst_sub, σ, τ, θ, Matrix.cons_val_zero]; norm_num
  refine ⟨hz, hz0, hz1, hconv, ?_⟩
  rw [neretinMainLemmaIntegral_eq hz hz0 hz1 hconv, neretinMainLemmaRHS_def]
  simp_rw [Fin.sum_univ_one, Fin.prod_univ_one]
  have hsum_eq : σ + τ + θ 0 = ⟨5 / 4, 1⟩ := by
    ext <;> simp [σ, τ, θ]; norm_num
  have hσ_g : gammaC σ = Gamma (1 / 4) / Gamma (3 / 4) := by
    rw [gammaC_eq_fst_div_of_diff_nonneg (by norm_num [σ] : (0 : ℤ) ≤ σ.diff)]
    simp only [σ, FieldExponent.snd_def, Int.cast_zero, sub_zero, zpow_zero, one_mul]
    congr 2; norm_num
  have hθ_g : gammaC (θ 0) = I * (Gamma (3 / 4) / Gamma (5 / 4)) := by
    rw [gammaC_eq_fst_div_of_diff_nonneg (by norm_num [θ] : (0 : ℤ) ≤ (θ 0).diff)]
    simp only [θ, Matrix.cons_val_zero, FieldExponent.snd_def, Int.cast_one, zpow_one]
    congr 3; norm_num
  have hG54 : Gamma (5 / 4 : ℂ) = (1 / 4 : ℂ) * Gamma (1 / 4 : ℂ) := by
    rw [show (5 / 4 : ℂ) = (1 / 4 : ℂ) + 1 by norm_num, Gamma_add_one (1 / 4) (by norm_num)]
  have hG14 : Gamma (1 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hG34 : Gamma (3 / 4 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hσθ : σ + θ 0 - FieldExponent.unit = ⟨0, 1⟩ := by
    rw [FieldExponent.unit_def]; ext <;> simp [σ, θ]; norm_num
  have hz2 : fieldPow (z 0) ⟨0, 1⟩ = 1 / 2 := by
    have h2 : (z 0 : ℂ) = 2 := rfl
    rw [h2, fieldPow_of_ne_zero (by norm_num)]
    simp only [FieldExponent.snd_def, Int.cast_one, zero_sub, zpow_one, norm_ofNat, ofReal_ofNat]
    have hhalf : ((0 : ℂ) + -1) / 2 = ((-1 / 2 : ℝ) : ℂ) := by norm_num
    rw [show ((2 : ℝ) ^ 2 : ℝ) = (4 : ℝ) by norm_num, ofReal_ofNat, hhalf,
      show (2 : ℂ) / 2 = 1 by norm_num, mul_one, ← ofReal_ofNat 4, ← ofReal_cpow (by positivity),
      show (4 : ℝ) ^ (-1 / 2 : ℝ) = (2 ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hz1_neg : fieldPow (1 - z 0) ⟨0, 1⟩ = -1 := by
    have h12 : (1 - z 0 : ℂ) = -1 := by simp [z]; norm_num
    rw [h12, fieldPow_neg_one_left]; norm_num
  have herase : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
  rw [hsum_eq, gammaC_five_fourths_one_fourth, hσ_g, hθ_g, hG54, hσθ, hz2, hz1_neg,
    herase, Finset.prod_empty, mul_one]
  simp only [θ, Matrix.cons_val_zero, zpow_one]
  have hfac : ((1 + 1).factorial : ℂ) = 2 := by norm_num [Nat.factorial_succ]
  rw [hfac]; field_simp [hG14, hG34, I_ne_zero]; ring

/-- Non-vacuity witness for `m = 2` (`n = 3`) with nontrivial off-diagonal factor and nonzero spin:
`z = ![2, 3]`, `σ = τ = ⟨1 / 8, 0⟩`, `θ = ![⟨5 / 8, 1⟩, ⟨5 / 8, 1⟩]`. -/
theorem neretinMainLemma_two_conv_witness :
    let z : Fin 2 → ℂ := ![2, 3]
    let σ : FieldExponent := ⟨1 / 8, 0⟩
    let τ : FieldExponent := ⟨1 / 8, 0⟩
    let θ : Fin 2 → FieldExponent := ![⟨5 / 8, 1⟩, ⟨5 / 8, 1⟩]
    Function.Injective z ∧ (∀ α : Fin 2, z α ≠ 0) ∧ (∀ α : Fin 2, z α ≠ 1) ∧
      IsNeretinMainLemmaConv σ τ θ ∧
      Integrable (neretinMainLemmaIntegrand z σ τ θ) volume ∧
      neretinMainLemmaIntegral z σ τ θ = neretinMainLemmaRHS z σ τ θ := by
  intro z σ τ θ
  have hz : Function.Injective z := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [z] at hab ⊢
  have hz0 : ∀ α : Fin 2, z α ≠ 0 := fun α ↦ by fin_cases α <;> norm_num [z]
  have hz1 : ∀ α : Fin 2, z α ≠ 1 := fun α ↦ by fin_cases α <;> norm_num [z]
  have hconv : IsNeretinMainLemmaConv σ τ θ := by
    refine ⟨?_, ?_, fun α ↦ ?_, ?_⟩
    · rw [FieldExponent.floor_eq_fst_sub]; norm_num [σ]
    · rw [FieldExponent.floor_eq_fst_sub]; norm_num [τ]
    · fin_cases α <;> rw [FieldExponent.floor_eq_fst_sub] <;> norm_num [θ]
    · rw [FieldExponent.floor_add, FieldExponent.floor_add, Fin.sum_univ_two]
      simp only [FieldExponent.floor_eq_fst_sub, σ, τ, θ, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num
  exact ⟨hz, hz0, hz1, hconv, integrable_neretinMainLemmaIntegrand hz hz0 hz1 hconv,
    neretinMainLemmaIntegral_eq hz hz0 hz1 hconv⟩

/-- Sharpness witness: even when `IsNeretinMainLemmaConv` holds, `z 0 = 0` prevents integrability
of `neretinMainLemmaIntegrand`. -/
theorem not_integrable_neretinMainLemmaIntegrand_zero_point_witness :
    IsNeretinMainLemmaConv ⟨1 / 4, 0⟩ ⟨1 / 4, 0⟩ ![⟨3 / 4, 1⟩] ∧
      ¬ Integrable (neretinMainLemmaIntegrand ![0] ⟨1 / 4, 0⟩ ⟨1 / 4, 0⟩ ![⟨3 / 4, 1⟩])
        volume := by
  refine ⟨neretinMainLemmaIntegral_one_spin_witness.2.2.2.1, ?_⟩
  exact not_integrable_neretinMainLemmaIntegrand_of_degenerate (Or.inl ⟨0, rfl⟩) _ _ _

/-- Sharpness witness: even when `IsNeretinMainLemmaConv` holds, `z 0 = 1` prevents integrability
of `neretinMainLemmaIntegrand`. -/
theorem not_integrable_neretinMainLemmaIntegrand_one_point_witness :
    IsNeretinMainLemmaConv ⟨1 / 4, 0⟩ ⟨1 / 4, 0⟩ ![⟨3 / 4, 1⟩] ∧
      ¬ Integrable (neretinMainLemmaIntegrand ![1] ⟨1 / 4, 0⟩ ⟨1 / 4, 0⟩ ![⟨3 / 4, 1⟩])
        volume := by
  refine ⟨neretinMainLemmaIntegral_one_spin_witness.2.2.2.1, ?_⟩
  exact not_integrable_neretinMainLemmaIntegrand_of_degenerate (Or.inr (Or.inl ⟨0, rfl⟩)) _ _ _

/-- Sharpness witness: even when `IsNeretinMainLemmaConv` holds and `z` avoids `0` and `1`,
coinciding points `z = ![2, 2]` prevent integrability of `neretinMainLemmaIntegrand`. -/
theorem not_integrable_neretinMainLemmaIntegrand_collision_witness :
    IsNeretinMainLemmaConv ⟨1 / 8, 0⟩ ⟨1 / 8, 0⟩ ![⟨5 / 8, 1⟩, ⟨5 / 8, 1⟩] ∧
      ¬ Integrable (neretinMainLemmaIntegrand ![2, 2] ⟨1 / 8, 0⟩ ⟨1 / 8, 0⟩
        ![⟨5 / 8, 1⟩, ⟨5 / 8, 1⟩]) volume := by
  refine ⟨neretinMainLemma_two_conv_witness.2.2.2.1, ?_⟩
  refine not_integrable_neretinMainLemmaIntegrand_of_degenerate (Or.inr (Or.inr fun h ↦ ?_)) _ _ _
  have h01 : (0 : Fin 2) = 1 := h rfl
  norm_num at h01

/-- Sharpness witness: at generic `z = ![2]`, reaching the total weight boundary
`(σ + τ + θ 0).floor = 1` prevents integrability of `neretinMainLemmaIntegrand`. -/
theorem not_integrable_neretinMainLemmaIntegrand_sum_boundary_witness :
    ¬ Integrable (neretinMainLemmaIntegrand ![2] ⟨1 / 4, 0⟩ ⟨1 / 4, 0⟩ ![⟨1, 1⟩]) volume := by
  rw [integrable_neretinMainLemmaIntegrand_iff]
  rintro ⟨⟨_, _, _, hsum⟩, _, _, _⟩
  rw [FieldExponent.floor_add, FieldExponent.floor_add, Fin.sum_univ_one] at hsum
  simp only [Matrix.cons_val_zero, FieldExponent.floor_eq_fst_sub] at hsum
  norm_num at hsum

end Papers.arxiv_2212_09112
