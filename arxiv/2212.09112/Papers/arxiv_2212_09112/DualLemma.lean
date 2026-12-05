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
# Neretin's Dual Complex Selberg Lemma

This module proves Neretin's Dual Lemma from
`arXiv:2212.09112v1`, establishing sharp integrability, non-integrability on colliding nodes, the
exact `ENNReal` norm integral, the closed-form Gamma-quotient evaluation for all `n : ℕ`, and
concrete nonzero-spin evaluation and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2212_09112.isNeretinDualLemmaConv_of_le`: monotonicity of
  `IsNeretinDualLemmaConv` in dimension.
- `Papers.arxiv_2212_09112.integrable_neretinDualLemmaIntegrand_zero`,
  `Papers.arxiv_2212_09112.integrable_neretinDualLemmaIntegrand`,
  `Papers.arxiv_2212_09112.integrable_neretinDualLemmaIntegrand_iff`,
  `Papers.arxiv_2212_09112.not_integrable_neretinDualLemmaIntegrand_of_not_injective`:
  unconditional integrability in dimension `0`, sharp convergence criterion
  `0 < θ.floor ∧ ((n + 1) • θ).floor < 1` for injective nodes in dimension `1 ≤ n`, and
  failure of integrability when nodes collide.
- `Papers.arxiv_2212_09112.lintegral_norm_neretinDualLemmaIntegrand_eq`,
  `Papers.arxiv_2212_09112.lintegral_norm_neretinDualLemmaIntegrand_eq_enorm`:
  exact `ENNReal` Lebesgue integral evaluations of `‖neretinDualLemmaIntegrand u θ z‖`.
- `Papers.arxiv_2212_09112.neretinDualLemmaIntegral_eq`:
  exact evaluation `neretinDualLemmaIntegral u θ = neretinDualLemmaRHS u θ` for all `n : ℕ`,
  injective `u`, and `IsNeretinDualLemmaConv n θ`.
- `Papers.arxiv_2212_09112.neretinDualLemmaIntegral_one_witness`,
  `Papers.arxiv_2212_09112.neretinDualLemmaIntegral_two_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinDualLemmaIntegrand_one_noninjective_witness`,
  `Papers.arxiv_2212_09112.not_integrable_neretinDualLemmaIntegrand_one_boundary_witness`:
  nonzero-spin evaluations in dimensions `1` and `2` (`θ = ⟨2 / 3, 1⟩`) and divergence witnesses.

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: Lemma `\label{l:dual}` and Eq. `\label{eq:int-dual}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private helpers -/

private lemma dual_integrand_eq_jacobian_integrand {n : ℕ} (u : Fin (n + 1) → ℂ)
    (θ : FieldExponent) :
    neretinDualLemmaIntegrand u θ = fun z : Fin n → ℂ ↦
      (∏ α : Fin n, ∏ p : Fin (n + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
        (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit) :=
  funext (neretinDualLemmaIntegrand_def u θ)

private lemma dirichlet_const_eq_jacobian_dirichlet {n : ℕ} (θ : FieldExponent) :
    dirichletCIntegrand (fun _ : Fin (n + 1) ↦ θ) = fun w : Fin n → ℂ ↦
      (∏ α : Fin n, fieldPow (w α) (θ - FieldExponent.unit)) *
        fieldPow (1 - ∑ α : Fin n, w α) (θ - FieldExponent.unit) :=
  funext (dirichletCIntegrand_def (fun _ : Fin (n + 1) ↦ θ))

private lemma sum_const_fieldExponent (n : ℕ) (θ : FieldExponent) :
    (∑ _ : Fin (n + 1), θ) = (n + 1) • θ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma gammaC_dual_ratio_ofComplex_real_pos {n : ℕ} {θ : FieldExponent}
    (hθ : IsNeretinDualLemmaConv n θ) :
    0 < (gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) ^ (n + 1) /
        gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ))).re ∧
      (gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) ^ (n + 1) /
        gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ))).im = 0 := by
  have hθ0 : 0 < θ.floor := hθ.1
  have hθn1 : ((n + 1) • θ).floor < 1 := hθ.2
  have hθn0 : 0 < ((n + 1) • θ).floor := by
    rw [FieldExponent.floor_nsmul]; positivity
  have hθ1 : θ.floor < 1 := by
    rw [FieldExponent.floor_nsmul, Nat.cast_succ] at hθn1
    have h1 : θ.floor ≤ ((n : ℝ) + 1) * θ.floor :=
      le_mul_of_one_le_left hθ0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  obtain ⟨ha_re, ha_im⟩ := gammaC_ofComplex_real_pos hθ0 hθ1
  obtain ⟨hb_re, hb_im⟩ := gammaC_ofComplex_real_pos hθn0 hθn1
  let a : ℝ := (gammaC (FieldExponent.ofComplex (θ.floor : ℂ))).re
  let b : ℝ := (gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ))).re
  have ha_eq : gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) = (a : ℂ) :=
    Complex.ext rfl ha_im
  have hb_eq : gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ)) = (b : ℂ) :=
    Complex.ext rfl hb_im
  have hcast : gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) ^ (n + 1) /
      gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ)) =
      ((a ^ (n + 1) / b : ℝ) : ℂ) := by
    rw [ha_eq, hb_eq, ← ofReal_pow, ← ofReal_div]
  rw [hcast, ofReal_re, ofReal_im]
  exact ⟨div_pos (pow_pos ha_re (n + 1)) hb_re, rfl⟩

private lemma volume_fin_complex_ne_zero (m : ℕ) : (volume : Measure (Fin m → ℂ)) ≠ 0 := by
  intro hzero
  have hbox : volume (Set.pi Set.univ fun _ : Fin m ↦ Metric.ball (0 : ℂ) 1) = 0 := by
    simp [hzero]
  have hne : volume (Set.pi Set.univ fun _ : Fin m ↦ Metric.ball (0 : ℂ) 1) ≠ 0 := by
    rw [volume_pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  exact hne hbox

private lemma not_integrableOn_ball_norm_rpow {δ p : ℝ} (hδ : 0 < δ) (hp : p ≤ -2) :
    ¬ IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ p) (Metric.ball (0 : ℂ) δ) volume := by
  intro hint
  have hfin : ∫⁻ w in Metric.ball (0 : ℂ) δ, ENNReal.ofReal (‖w‖ ^ p) < ⊤ := by
    have hf := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hf
    refine lt_of_le_of_lt (le_of_eq ?_) hf
    refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) p)]
  let S : Set ℂ := Metric.ball (0 : ℂ) δ
  have hsub : Ioo 0 δ ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target := fun q hq ↦ ⟨hq.1.1, hq.2⟩
  have hprod_meas : MeasurableSet (Ioo 0 δ ×ˢ Ioo (-π) π) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 •
        S.indicator (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ p)) (Complex.polarCoord.symm q))
      (fun q : ℝ × ℝ ↦ (Ioo 0 δ ×ˢ Ioo (-π) π).indicator
        (fun x : ℝ × ℝ ↦ ENNReal.ofReal (x.1 ^ (p + 1))) q)
      Complex.polarCoord.target := by
    intro q hq
    have hq0 : 0 < q.1 := hq.1
    simp only [smul_eq_mul]
    have hmem : Complex.polarCoord.symm q ∈ S ↔ q.1 ∈ Ioo 0 δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq0, mem_Ioo]
      exact ⟨fun h ↦ ⟨hq0, h⟩, fun h ↦ h.2⟩
    by_cases hqR : q ∈ Ioo 0 δ ×ˢ Ioo (-π) π
    · rw [indicator_of_mem (hmem.mpr hqR.1), indicator_of_mem hqR, Complex.norm_polarCoord_symm,
        abs_of_pos hq0, ← ENNReal.ofReal_mul hq0.le, mul_comm q.1, Real.rpow_add_one hq0.ne']
    · have hnotS : Complex.polarCoord.symm q ∉ S := fun hs ↦ hqR ⟨hmem.mp hs, hq.2⟩
      rw [indicator_of_notMem hnotS, indicator_of_notMem hqR, mul_zero]
  have hpol : ∫⁻ w in S, ENNReal.ofReal (‖w‖ ^ p) =
      ∫⁻ q in Ioo 0 δ ×ˢ Ioo (-π) π, ENNReal.ofReal (q.1 ^ (p + 1)) * 1 := by
    rw [← lintegral_indicator measurableSet_ball,
      ← Complex.lintegral_comp_polarCoord_symm (S.indicator fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ p)),
      show _root_.polarCoord.target = Complex.polarCoord.target from rfl,
      setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hcongr,
      ← lintegral_indicator Complex.polarCoord.open_target.measurableSet,
      Set.indicator_indicator, Set.inter_eq_right.mpr hsub, lintegral_indicator hprod_meas]
    exact setLIntegral_congr_fun hprod_meas fun q _ ↦ (mul_one _).symm
  have hrad_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (p + 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hfac : ∫⁻ w in S, ENNReal.ofReal (‖w‖ ^ p) =
      (∫⁻ r in Ioo 0 δ, ENNReal.ofReal (r ^ (p + 1))) * volume (Ioo (-π) π) := by
    rw [hpol, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      lintegral_prod_mul hrad_meas.aemeasurable aemeasurable_const, setLIntegral_const, one_mul]
  have hV_pos : volume (Ioo (-π) π) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hrad_lt : ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (r ^ (p + 1)) < ⊤ := by
    by_contra htop
    have hrad_top : ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (r ^ (p + 1)) = ⊤ :=
      top_le_iff.mp (not_lt.mp htop)
    rw [hfac, hrad_top, ENNReal.top_mul hV_pos] at hfin
    exact hfin.false
  have hIoo_int : IntegrableOn (fun r : ℝ ↦ r ^ (p + 1)) (Ioo 0 δ) volume := by
    refine ⟨(measurable_id.pow_const (p + 1)).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_of_eq ?_) hrad_lt
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ] at hIoo_int
  linarith

private lemma ae_slice_good_for_dual {m : ℕ} (u : Fin (m + 2) → ℂ) :
    ∀ᵐ z' : Fin m → ℂ, (∀ (i : Fin m) (r : Fin (m + 2)), z' i ≠ u r) ∧
      (∀ i j : Fin m, i ≠ j → z' i ≠ z' j) := by
  have h1 : ∀ᵐ z' : Fin m → ℂ, ∀ (i : Fin m) (r : Fin (m + 2)), z' i ≠ u r := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro r
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin m ↦ (volume : Measure ℂ)) i (u r)
  have h2 : ∀ᵐ z' : Fin m → ℂ, ∀ i j : Fin m, i ≠ j → z' i ≠ z' j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · subst hij; exact Eventually.of_forall fun _ hne ↦ absurd rfl hne
    · refine Eventually.mono ?_ fun z' hz' _ ↦ hz'
      let L : (Fin m → ℂ) →ₗ[ℝ] ℂ :=
        { toFun := fun v ↦ v i - v j
          map_add' := fun v w ↦ by simp only [Pi.add_apply]; ring
          map_smul' := fun c v ↦ by
            simp only [Pi.smul_apply, RingHom.id_apply]
            rw [← smul_sub] }
      have hker_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
        have hmem : Pi.single i (1 : ℂ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker] at hmem
        have hval : L (Pi.single i (1 : ℂ)) = 1 := by simp [L, hij]
        exact one_ne_zero (hval ▸ hmem)
      have hvol0 : volume {v : Fin m → ℂ | v i = v j} = 0 := by
        rw [show {v : Fin m → ℂ | v i = v j} = (LinearMap.ker L : Set (Fin m → ℂ)) by
          ext v; simp [L, LinearMap.mem_ker, sub_eq_zero]]
        exact Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
      exact compl_mem_ae_iff.mpr hvol0
  exact h1.and h2

/-! ### 1. Monotonicity and sharp integrability criteria -/

/-- Monotonicity of `IsNeretinDualLemmaConv`: convergence in dimension `n` implies convergence in
every dimension `k ≤ n`. -/
theorem isNeretinDualLemmaConv_of_le {k n : ℕ} (hk : k ≤ n) {θ : FieldExponent}
    (hθ : IsNeretinDualLemmaConv n θ) : IsNeretinDualLemmaConv k θ := by
  rw [isNeretinDualLemmaConv_iff_div] at hθ ⊢
  refine ⟨hθ.1, lt_of_lt_of_le hθ.2 ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)

/-- In dimension `0`, `neretinDualLemmaIntegrand u θ` is unconditionally integrable. -/
theorem integrable_neretinDualLemmaIntegrand_zero (u : Fin 1 → ℂ) (θ : FieldExponent) :
    Integrable (neretinDualLemmaIntegrand u θ) volume := by
  rw [show neretinDualLemmaIntegrand u θ = fun _ : Fin 0 → ℂ ↦ (1 : ℂ) from
    funext (neretinDualLemmaIntegrand_zero u θ)]
  exact integrable_const (1 : ℂ)

/-- Integrability of `neretinDualLemmaIntegrand u θ` on `Fin n → ℂ` for all `n : ℕ` whenever `u`
is injective and `IsNeretinDualLemmaConv n θ`. -/
theorem integrable_neretinDualLemmaIntegrand {n : ℕ} {u : Fin (n + 1) → ℂ}
    (hu : Function.Injective u) {θ : FieldExponent} (hθ : IsNeretinDualLemmaConv n θ) :
    Integrable (neretinDualLemmaIntegrand u θ) volume := by
  rw [dual_integrand_eq_jacobian_integrand, integrable_neretinDual_iff hu θ,
    ← dirichlet_const_eq_jacobian_dirichlet]
  refine integrable_dirichletCIntegrand (fun _ ↦ hθ.1) ?_
  rw [sum_const_fieldExponent]
  exact hθ.2

/-- Sharp necessary and sufficient condition for integrability of `neretinDualLemmaIntegrand u θ`
on `Fin n → ℂ` when `1 ≤ n` and `u` is injective: `IsNeretinDualLemmaConv n θ`. -/
theorem integrable_neretinDualLemmaIntegrand_iff {n : ℕ} (hn : 1 ≤ n)
    {u : Fin (n + 1) → ℂ} (hu : Function.Injective u) (θ : FieldExponent) :
    Integrable (neretinDualLemmaIntegrand u θ) volume ↔ IsNeretinDualLemmaConv n θ := by
  rw [dual_integrand_eq_jacobian_integrand, integrable_neretinDual_iff hu θ,
    ← dirichlet_const_eq_jacobian_dirichlet, integrable_dirichletCIntegrand_iff hn,
    isNeretinDualLemmaConv_iff, sum_const_fieldExponent]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, h2⟩⟩

/-- Failure of integrability of `neretinDualLemmaIntegrand u θ` when `IsNeretinDualLemmaConv n θ`
holds and the nodes `u : Fin (n + 1) → ℂ` fail to be injective. -/
theorem not_integrable_neretinDualLemmaIntegrand_of_not_injective {n : ℕ}
    {u : Fin (n + 1) → ℂ} (hu : ¬ Function.Injective u) {θ : FieldExponent}
    (hθ : IsNeretinDualLemmaConv n θ) :
    ¬ Integrable (neretinDualLemmaIntegrand u θ) volume := by
  intro hint
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hu fun a b _ ↦ Fin.ext (by omega)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hθ_div := (isNeretinDualLemmaConv_iff_div (m + 1) θ).mp hθ
  have hθ_half : θ.floor < 1 / 2 := by
    have hle : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le zero_lt_two (by push_cast; linarith)
    exact lt_of_lt_of_le hθ_div.2 hle
  have hu_pair : ∃ p q : Fin (m + 2), p ≠ q ∧ u p = u q := by
    by_contra h
    push Not at h
    exact hu fun p q hpq ↦ by_contra fun hne ↦ h p q hne hpq
  rcases hu_pair with ⟨p, q, hpq, hupq⟩
  let a : ℂ := u p
  let S : Finset (Fin (m + 2)) := Finset.univ.filter fun r ↦ u r = a
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hupq.symm⟩
  have hS_ge : 2 ≤ S.card := by
    have hsub : {p, q} ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hpS, Finset.singleton_subset_iff.mpr hqS⟩
    calc 2 = ({p, q} : Finset (Fin (m + 2))).card := (Finset.card_pair hpq).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let pExp : ℝ := (S.card : ℝ) * (2 * θ.floor - 2)
  have hpExp_lt : pExp < -2 := by
    have hneg : 2 * θ.floor - 2 < -1 := by linarith
    have hcard : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_ge
    nlinarith
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0
  have hint_p : Integrable
      (fun w : ℂ × (Fin m → ℂ) ↦ neretinDualLemmaIntegrand u θ (e.symm w))
      ((volume : Measure ℂ).prod (volume : Measure (Fin m → ℂ))) := by
    rw [← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  have hae : ∀ᵐ z' : Fin m → ℂ,
      Integrable (fun s : ℂ ↦ neretinDualLemmaIntegrand u θ (e.symm (s, z'))) volume ∧
        (∀ (i : Fin m) (r : Fin (m + 2)), z' i ≠ u r) ∧
        (∀ i j : Fin m, i ≠ j → z' i ≠ z' j) :=
    hint_p.prod_left_ae.and (ae_slice_good_for_dual u)
  have hnb : (ae (volume : Measure (Fin m → ℂ))).NeBot :=
    ae_neBot.mpr (volume_fin_complex_ne_zero m)
  obtain ⟨z', hz'_int, hz'_u, hz'_z⟩ := hae.exists
  let D : Finset ℝ :=
    insert 1 ((Finset.univ.image fun r : Fin (m + 2) ↦
        if u r = a then (1 : ℝ) else ‖a - u r‖ / 2) ∪
      (Finset.univ.image fun i : Fin m ↦ ‖z' i - a‖ / 2))
  have hD_ne : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hD_pos : ∀ x ∈ D, 0 < x := by
    intro x hx
    simp only [D, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨r, hr⟩ | ⟨i, hi⟩
    · exact zero_lt_one
    · subst hr; split_ifs with hura
      · exact zero_lt_one
      · exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hura)))
    · subst hi; exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz'_u i p)))
  let δ : ℝ := D.min' hD_ne
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff D hD_ne).mpr hD_pos
  have hδ_le_one : δ ≤ 1 := Finset.min'_le D 1 (Finset.mem_insert_self _ _)
  have hδ_u : ∀ r : Fin (m + 2), r ∉ S → δ ≤ ‖a - u r‖ / 2 := by
    intro r hrS
    have hne : u r ≠ a := fun h ↦ hrS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
    have hmem : ‖a - u r‖ / 2 ∈ D := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,
        Finset.mem_univ r, ?_⟩))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact Finset.min'_le D _ hmem
  have hδ_z : ∀ i : Fin m, δ ≤ ‖z' i - a‖ / 2 := fun i ↦
    Finset.min'_le D _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  let c₁ : ℝ := ‖(∏ i : Fin m, ∏ r : Fin (m + 2), fieldPow (z' i - u r) (θ - FieldExponent.unit)) *
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, fieldPow (z' j - z' i) FieldExponent.unit)‖
  have hc₁_pos : 0 < c₁ := by
    refine norm_pos_iff.mpr (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun r _ ↦
        fieldPow_ne_zero (sub_ne_zero.mpr (hz'_u i r)) _
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        fieldPow_ne_zero (sub_ne_zero.mpr (hz'_z j i (Finset.mem_Ioi.mp hj).ne')) _
  let c₂ : ℝ := ∏ r ∈ Finset.univ \ S, (1 + ‖a - u r‖) ^ (2 * θ.floor - 2)
  have hc₂_pos : 0 < c₂ :=
    Finset.prod_pos fun r _ ↦ Real.rpow_pos_of_pos (by linarith [norm_nonneg (a - u r)]) _
  let c₃ : ℝ := ∏ _ : Fin m, δ ^ 2
  have hc₃_pos : 0 < c₃ := Finset.prod_pos fun _ _ ↦ sq_pos_of_pos hδ_pos
  let c : ℝ := c₁ * c₂ * c₃
  have hc_pos : 0 < c := mul_pos (mul_pos hc₁_pos hc₂_pos) hc₃_pos
  have he_zero : ∀ s : ℂ, e.symm (s, z') 0 = s := fun s ↦ by simp [e]
  have he_succ : ∀ (s : ℂ) (i : Fin m), e.symm (s, z') i.succ = z' i := fun s i ↦ by simp [e]
  have hslice_norm : ∀ s : ℂ,
      ‖neretinDualLemmaIntegrand u θ (e.symm (s, z'))‖ =
        c₁ * (∏ r : Fin (m + 2), ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖) *
          (∏ i : Fin m, ‖z' i - s‖ ^ 2) := by
    intro s
    rw [neretinDualLemmaIntegrand_def]
    have hfirst :
        (∏ α : Fin (m + 1), ∏ r : Fin (m + 2),
            fieldPow (e.symm (s, z') α - u r) (θ - FieldExponent.unit)) =
          (∏ r : Fin (m + 2), fieldPow (s - u r) (θ - FieldExponent.unit)) *
            ∏ i : Fin m, ∏ r : Fin (m + 2),
              fieldPow (z' i - u r) (θ - FieldExponent.unit) := by
      rw [Fin.prod_univ_succ]
      simp_rw [he_zero, he_succ]
    have hdiff_split :
        (∏ α : Fin (m + 1), ∏ β ∈ Finset.Ioi α,
            fieldPow (e.symm (s, z') β - e.symm (s, z') α) FieldExponent.unit) =
          (∏ i : Fin m, fieldPow (z' i - s) FieldExponent.unit) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, fieldPow (z' j - z' i) FieldExponent.unit) := by
      rw [Fin.prod_univ_succ, he_zero]
      congr 1
      · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.coe_succEmb, he_succ]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.Ioi_succ, Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.coe_succEmb, he_succ, he_succ]
    rw [hfirst, hdiff_split, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod, norm_prod]
    have hunit : (∏ i : Fin m, ‖fieldPow (z' i - s) FieldExponent.unit‖) =
        ∏ i : Fin m, ‖z' i - s‖ ^ 2 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [fieldPow_unit, norm_pow, norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hunit]
    dsimp only [c₁]
    rw [norm_mul, norm_prod, norm_prod]
    ring
  have hlower : ∀ s ∈ Metric.ball a δ,
      c * ‖s - a‖ ^ pExp ≤ ‖neretinDualLemmaIntegrand u θ (e.symm (s, z'))‖ := by
    intro s hs
    have hsa_lt : ‖s - a‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    rw [hslice_norm s]
    have hsplit_u :
        (∏ r : Fin (m + 2), ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖) =
          (∏ r ∈ S, ‖fieldPow (s - a) (θ - FieldExponent.unit)‖) *
            ∏ r ∈ Finset.univ \ S, ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖ := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2]
    have hS_term : (∏ r ∈ S, ‖fieldPow (s - a) (θ - FieldExponent.unit)‖) = ‖s - a‖ ^ pExp := by
      rw [Finset.prod_const]
      by_cases hsa0 : s - a = 0
      · rw [hsa0, fieldPow_zero_left, norm_zero, zero_pow (by omega),
          Real.zero_rpow (by linarith : pExp ≠ 0)]
      · rw [norm_fieldPow hsa0, FieldExponent.floor_sub, FieldExponent.floor_unit,
          ← Real.rpow_natCast _ S.card, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        dsimp only [pExp]
        ring
    have hcompl_ge : c₂ ≤ ∏ r ∈ Finset.univ \ S, ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun r hr ↦ ?_
      have hrS : r ∉ S := (Finset.mem_sdiff.mp hr).2
      have hδr := hδ_u r hrS
      have hsu_low : δ ≤ ‖s - u r‖ := by
        have htri := norm_sub_le (a - s) (u r - s)
        rw [show (a - s) - (u r - s) = a - u r by ring, norm_sub_rev a s,
          norm_sub_rev (u r) s] at htri
        linarith
      have hsu_upp : ‖s - u r‖ ≤ 1 + ‖a - u r‖ := by
        have htri := norm_add_le (s - a) (a - u r)
        rw [show (s - a) + (a - u r) = s - u r by ring] at htri
        linarith
      have hsu_pos : 0 < ‖s - u r‖ := lt_of_lt_of_le hδ_pos hsu_low
      have hsu_ne : s - u r ≠ 0 := norm_ne_zero_iff.mp hsu_pos.ne'
      rw [norm_fieldPow hsu_ne, FieldExponent.floor_sub, FieldExponent.floor_unit,
        show 2 * (θ.floor - 1) = 2 * θ.floor - 2 by ring]
      exact Real.rpow_le_rpow_of_nonpos hsu_pos hsu_upp (by linarith)
    have hzi_ge : c₃ ≤ ∏ i : Fin m, ‖z' i - s‖ ^ 2 := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg δ) fun i _ ↦ ?_
      have hδi := hδ_z i
      have hzi_low : δ ≤ ‖z' i - s‖ := by
        have htri := norm_sub_le (z' i - s) (a - s)
        rw [show (z' i - s) - (a - s) = z' i - a by ring, norm_sub_rev a s] at htri
        linarith
      exact sq_le_sq' (by linarith) hzi_low
    calc c * ‖s - a‖ ^ pExp
        = c₁ * (‖s - a‖ ^ pExp * c₂) * c₃ := by dsimp only [c]; ring
      _ ≤ c₁ * (‖s - a‖ ^ pExp *
            ∏ r ∈ Finset.univ \ S, ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖) *
            ∏ i : Fin m, ‖z' i - s‖ ^ 2 := by gcongr
      _ = c₁ * ((∏ r ∈ S, ‖fieldPow (s - a) (θ - FieldExponent.unit)‖) *
            ∏ r ∈ Finset.univ \ S, ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖) *
            ∏ i : Fin m, ‖z' i - s‖ ^ 2 := by rw [hS_term]
      _ = c₁ * (∏ r : Fin (m + 2), ‖fieldPow (s - u r) (θ - FieldExponent.unit)‖) *
            ∏ i : Fin m, ‖z' i - s‖ ^ 2 := by rw [← hsplit_u]
  have hint_ball_a :
      IntegrableOn (fun s : ℂ ↦ c * ‖s - a‖ ^ pExp) (Metric.ball a δ) volume := by
    change Integrable (fun s : ℂ ↦ c * ‖s - a‖ ^ pExp) (volume.restrict (Metric.ball a δ))
    have hz'_ball : Integrable (fun s : ℂ ↦ neretinDualLemmaIntegrand u θ (e.symm (s, z')))
        (volume.restrict (Metric.ball a δ)) := hz'_int.integrableOn
    refine hz'_ball.mono ?_ ?_
    · exact (measurable_const.mul ((continuous_id.sub continuous_const).norm.measurable.pow_const
        pExp)).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
      exact hlower s hs
  have hint_ball_0 : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ pExp) (Metric.ball (0 : ℂ) δ) volume := by
    let g := MeasurableEquiv.addLeft a
    have hg : MeasurePreserving g volume volume := MeasureTheory.measurePreserving_add_left volume a
    have hpre : g ⁻¹' Metric.ball a δ = Metric.ball (0 : ℂ) δ := by
      ext w
      simp [g, Metric.mem_ball, dist_eq_norm]
    have hint_g : IntegrableOn (fun w : ℂ ↦ c * ‖w‖ ^ pExp) (Metric.ball (0 : ℂ) δ) volume := by
      have hcomp := (hg.integrableOn_comp_preimage g.measurableEmbedding).mpr hint_ball_a
      rw [hpre] at hcomp
      refine hcomp.congr_fun (fun w _ ↦ ?_) measurableSet_ball
      simp [g]
    have hint_g' :
        IntegrableOn (fun w : ℂ ↦ c⁻¹ * (c * ‖w‖ ^ pExp)) (Metric.ball (0 : ℂ) δ) volume :=
      hint_g.const_mul c⁻¹
    refine hint_g'.congr_fun (fun w _ ↦ ?_) measurableSet_ball
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact not_integrableOn_ball_norm_rpow hδ_pos hpExp_lt.le hint_ball_0

/-! ### 2. Exact `ENNReal` norm integral and closed-form Gamma evaluation -/

/-- Exact `ENNReal` Lebesgue integral evaluation of `‖neretinDualLemmaIntegrand u θ z‖` as a
product of the `ENNReal` Gamma prefactor and the `u`-difference `‖...‖ₑ` factor. -/
theorem lintegral_norm_neretinDualLemmaIntegrand_eq_enorm {n : ℕ} {u : Fin (n + 1) → ℂ}
    (hu : Function.Injective u) {θ : FieldExponent} (hθ : IsNeretinDualLemmaConv n θ) :
    ∫⁻ z : Fin n → ℂ, ‖neretinDualLemmaIntegrand u θ z‖ₑ =
      ENNReal.ofReal ((n.factorial : ℝ) * π ^ n *
        (gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) ^ (n + 1) /
          gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ))).re) *
        ‖∏ p : Fin (n + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.half)‖ₑ := by
  have hdir_lin := lintegral_norm_dirichletCIntegrand_eq (α := fun _ : Fin (n + 1) ↦ θ)
    (fun _ ↦ hθ.1) (by rw [sum_const_fieldExponent]; exact hθ.2)
  rw [dirichlet_const_eq_jacobian_dirichlet, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    sum_const_fieldExponent] at hdir_lin
  simp_rw [ofReal_norm] at hdir_lin
  rw [dual_integrand_eq_jacobian_integrand, lintegral_neretinDual hu θ, hdir_lin,
    ← ENNReal.ofReal_natCast n.factorial, mul_right_comm, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_assoc (n.factorial : ℝ)]

/-- Exact `ENNReal` Lebesgue integral evaluation of `‖neretinDualLemmaIntegrand u θ z‖` under
`Function.Injective u` and `IsNeretinDualLemmaConv n θ`. -/
theorem lintegral_norm_neretinDualLemmaIntegrand_eq {n : ℕ} {u : Fin (n + 1) → ℂ}
    (hu : Function.Injective u) {θ : FieldExponent} (hθ : IsNeretinDualLemmaConv n θ) :
    ∫⁻ z : Fin n → ℂ, ENNReal.ofReal ‖neretinDualLemmaIntegrand u θ z‖ =
      ENNReal.ofReal ((n.factorial : ℝ) * π ^ n *
        (gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) ^ (n + 1) /
          gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ))).re *
        ∏ p : Fin (n + 1), ∏ q ∈ Finset.univ.erase p, ‖u p - u q‖ ^ (2 * θ.floor - 1)) := by
  have hnorm_u :
      ‖∏ p : Fin (n + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.half)‖ =
        ∏ p : Fin (n + 1), ∏ q ∈ Finset.univ.erase p, ‖u p - u q‖ ^ (2 * θ.floor - 1) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [norm_fieldPow (sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hq).symm)),
      FieldExponent.floor_sub, FieldExponent.floor_half]
    ring_nf
  have hpre_nn : 0 ≤ (n.factorial : ℝ) * π ^ n *
      (gammaC (FieldExponent.ofComplex (θ.floor : ℂ)) ^ (n + 1) /
        gammaC (FieldExponent.ofComplex (((n + 1) • θ).floor : ℂ))).re :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg Real.pi_pos.le n))
      (gammaC_dual_ratio_ofComplex_real_pos hθ).1.le
  simp_rw [ofReal_norm]
  rw [lintegral_norm_neretinDualLemmaIntegrand_eq_enorm hu hθ, ← ofReal_norm, hnorm_u,
    ← ENNReal.ofReal_mul hpre_nn]

/-- Neretin's Dual Lemma: for all `n : ℕ`,
`Function.Injective u`, and `IsNeretinDualLemmaConv n θ`,
`neretinDualLemmaIntegral u θ = neretinDualLemmaRHS u θ`. -/
theorem neretinDualLemmaIntegral_eq {n : ℕ} {u : Fin (n + 1) → ℂ}
    (hu : Function.Injective u) {θ : FieldExponent} (hθ : IsNeretinDualLemmaConv n θ) :
    neretinDualLemmaIntegral u θ = neretinDualLemmaRHS u θ := by
  have hdir := dirichletC_eq (α := fun _ : Fin (n + 1) ↦ θ)
    (fun _ ↦ hθ.1) (by rw [sum_const_fieldExponent]; exact hθ.2)
  rw [dirichletC_def, dirichlet_const_eq_jacobian_dirichlet, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sum_const_fieldExponent] at hdir
  rw [neretinDualLemmaIntegral_def, dual_integrand_eq_jacobian_integrand,
    integral_neretinDual hu θ, hdir, neretinDualLemmaRHS_def]
  ring

/-! ### 3. Concrete nonzero-spin evaluation and sharpness witnesses -/

private lemma gammaC_two_thirds_spin :
    gammaC ⟨2 / 3, 1⟩ = 3 * I * (Gamma (2 / 3) / Gamma (1 / 3)) := by
  have hG : gammaC (⟨2 / 3, 1⟩ : FieldExponent) =
      I ^ (1 : ℤ) * (Gamma (2 / 3) / Gamma (4 / 3)) := by
    rw [gammaC_eq_fst_div_of_diff_nonneg
      (by norm_num : (0 : ℤ) ≤ (⟨2 / 3, 1⟩ : FieldExponent).diff)]
    have hsnd : 1 - (⟨2 / 3, 1⟩ : FieldExponent).snd = 4 / 3 := by
      rw [FieldExponent.snd_def]; norm_num
    rw [hsnd]
  have hG43 : Gamma (4 / 3 : ℂ) = (1 / 3 : ℂ) * Gamma (1 / 3 : ℂ) := by
    rw [show (4 / 3 : ℂ) = (1 / 3 : ℂ) + 1 by norm_num, Gamma_add_one (1 / 3) (by norm_num)]
  have hG13 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [hG, hG43, zpow_one]
  field_simp [hG13]

private lemma fieldPow_neg_one_two_thirds_sub_half :
    fieldPow (-1) (⟨2 / 3, 1⟩ - FieldExponent.half) = -1 := by
  rw [fieldPow_neg_one_left, FieldExponent.sub_diff, FieldExponent.half_diff, sub_zero]
  norm_num

/-- Non-vacuity witness in dimension `n = 1` with nonzero angular spin `θ = ⟨2 / 3, 1⟩`:
`neretinDualLemmaIntegral ![0, 1] ⟨2 / 3, 1⟩ = -18 * π * (Gamma (2 / 3) / Gamma (1 / 3)) ^ 3`. -/
theorem neretinDualLemmaIntegral_one_witness :
    neretinDualLemmaIntegral ![0, 1] ⟨2 / 3, 1⟩ =
      -18 * (π : ℂ) * (Gamma (2 / 3) / Gamma (1 / 3)) ^ 3 := by
  let θ : FieldExponent := ⟨2 / 3, 1⟩
  let u : Fin 2 → ℂ := ![0, 1]
  have hu : Function.Injective u := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [u] at hab ⊢
  have hθ_fl : θ.floor = 1 / 6 := by
    rw [FieldExponent.floor_eq_fst_sub]; norm_num [θ]
  have hconv : IsNeretinDualLemmaConv 1 θ := by
    rw [isNeretinDualLemmaConv_iff_div, hθ_fl]
    norm_num
  have h2θ : (2 : ℕ) • θ = ⟨4 / 3, 2⟩ := by
    ext <;> simp [θ]
    norm_num
  have hG2θ : gammaC (2 • θ) = -(1 / 2 : ℂ) * (Gamma (1 / 3) / Gamma (2 / 3)) := by
    rw [h2θ, gammaC_eq_fst_div_of_diff_nonneg
      (by norm_num : (0 : ℤ) ≤ (⟨4 / 3, 2⟩ : FieldExponent).diff)]
    have hsnd : 1 - (⟨4 / 3, 2⟩ : FieldExponent).snd = 5 / 3 := by
      rw [FieldExponent.snd_def]; norm_num
    have hG43 : Gamma (4 / 3 : ℂ) = (1 / 3 : ℂ) * Gamma (1 / 3 : ℂ) := by
      rw [show (4 / 3 : ℂ) = (1 / 3 : ℂ) + 1 by norm_num, Gamma_add_one (1 / 3) (by norm_num)]
    have hG53 : Gamma (5 / 3 : ℂ) = (2 / 3 : ℂ) * Gamma (2 / 3 : ℂ) := by
      rw [show (5 / 3 : ℂ) = (2 / 3 : ℂ) + 1 by norm_num, Gamma_add_one (2 / 3) (by norm_num)]
    have hG23 : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    rw [hsnd, show (⟨4 / 3, 2⟩ : FieldExponent).fst = 4 / 3 from rfl,
      show (⟨4 / 3, 2⟩ : FieldExponent).diff = 2 from rfl, zpow_two, I_mul_I, hG43, hG53]
    field_simp [hG23]
  have hu_prod :
      (∏ p : Fin 2, ∏ q ∈ Finset.univ.erase p, fieldPow (u p - u q) (θ - FieldExponent.half)) =
        -1 := by
    rw [Fin.prod_univ_two, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide]
    simp only [Finset.prod_singleton, u, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
      sub_zero, fieldPow_one_left, mul_one]
    exact fieldPow_neg_one_two_thirds_sub_half
  have hG13 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hG23 : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  change neretinDualLemmaIntegral u θ = _
  rw [neretinDualLemmaIntegral_eq hu hconv, neretinDualLemmaRHS_def, hu_prod,
    gammaC_two_thirds_spin, hG2θ]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  rw [show (1 + 1 : ℕ) = 2 by rfl, mul_pow, mul_pow, div_pow, I_sq]
  field_simp [hG13, hG23]
  ring

/-- Non-vacuity witness in dimension `n = 2` with nonzero angular spin `θ = ⟨2 / 3, 1⟩`:
`neretinDualLemmaIntegral ![0, 1, 2] ⟨2 / 3, 1⟩ =`
`-54 * π ^ 2 * (Gamma (2 / 3) / Gamma (1 / 3)) ^ 3 * (2 : ℝ) ^ (-4 / 3 : ℝ)`. -/
theorem neretinDualLemmaIntegral_two_witness :
    neretinDualLemmaIntegral ![0, 1, 2] ⟨2 / 3, 1⟩ =
      -54 * (π : ℂ) ^ 2 * (Gamma (2 / 3) / Gamma (1 / 3)) ^ 3 *
        (((2 : ℝ) ^ (-4 / 3 : ℝ) : ℝ) : ℂ) := by
  let θ : FieldExponent := ⟨2 / 3, 1⟩
  let u : Fin 3 → ℂ := ![0, 1, 2]
  have hu : Function.Injective u := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [u] at hab ⊢
  have hθ_fl : θ.floor = 1 / 6 := by
    rw [FieldExponent.floor_eq_fst_sub]; norm_num [θ]
  have hconv : IsNeretinDualLemmaConv 2 θ := by
    rw [isNeretinDualLemmaConv_iff_div, hθ_fl]
    norm_num
  have h3θ : (3 : ℕ) • θ = ⟨2, 3⟩ := by
    ext <;> simp [θ]
    norm_num
  have hG3θ : gammaC (3 • θ) = -I := by
    rw [h3θ, gammaC_eq_fst_div_of_diff_nonneg
      (by norm_num : (0 : ℤ) ≤ (⟨2, 3⟩ : FieldExponent).diff)]
    have hsnd : 1 - (⟨2, 3⟩ : FieldExponent).snd = 2 := by
      rw [FieldExponent.snd_def]; norm_num
    have hG2 : Gamma (2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
    rw [hsnd, show (⟨2, 3⟩ : FieldExponent).fst = 2 from rfl,
      show (⟨2, 3⟩ : FieldExponent).diff = 3 from rfl, div_self hG2, mul_one,
      show (3 : ℤ) = 2 + 1 by norm_num, zpow_add₀ I_ne_zero, zpow_two, zpow_one, I_mul_I]
    ring
  have h2_pow :
      fieldPow 2 (θ - FieldExponent.half) ^ 2 = (((2 : ℝ) ^ (-4 / 3 : ℝ) : ℝ) : ℂ) := by
    have h2_val : fieldPow 2 (θ - FieldExponent.half) = (((2 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) := by
      rw [fieldPow_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hmid : ((θ - FieldExponent.half).fst + (θ - FieldExponent.half).snd) / 2 =
          ((-1 / 3 : ℝ) : ℂ) := by
        simp only [θ, FieldExponent.sub_fst, FieldExponent.half_fst, FieldExponent.snd_def]
        norm_num
      have hdiff : (θ - FieldExponent.half).diff = 1 := by
        simp [θ, FieldExponent.sub_diff, FieldExponent.half_diff]
      rw [hnorm2, hmid, hdiff, zpow_one,
        show (2 : ℂ) / ((2 : ℝ) : ℂ) = 1 from by norm_num,
        mul_one, ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        show (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2_val, ← ofReal_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hneg2 : fieldPow (-2) (θ - FieldExponent.half) = -fieldPow 2 (θ - FieldExponent.half) := by
    rw [fieldPow_neg_left, FieldExponent.sub_diff, FieldExponent.half_diff]
    simp [θ]
  have hu0 : u 0 = 0 := rfl
  have hu1 : u 1 = 1 := rfl
  have hu2 : u 2 = 2 := rfl
  have hu_prod :
      (∏ p : Fin 3, ∏ q ∈ Finset.univ.erase p, fieldPow (u p - u q) (θ - FieldExponent.half)) =
        -(((2 : ℝ) ^ (-4 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_three,
      show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      hu0, hu1, hu2]
    rw [show (0 : ℂ) - 1 = -1 by norm_num, show (0 : ℂ) - 2 = -2 by norm_num,
      show (1 : ℂ) - 0 = 1 by norm_num, show (1 : ℂ) - 2 = -1 by norm_num,
      show (2 : ℂ) - 0 = 2 by norm_num, show (2 : ℂ) - 1 = 1 by norm_num,
      fieldPow_one_left, fieldPow_neg_one_two_thirds_sub_half, hneg2]
    calc ((-1 : ℂ) * -fieldPow 2 (θ - FieldExponent.half)) * (1 * (-1 : ℂ)) *
          (fieldPow 2 (θ - FieldExponent.half) * 1)
        = -(fieldPow 2 (θ - FieldExponent.half) ^ 2) := by ring
      _ = -(((2 : ℝ) ^ (-4 / 3 : ℝ) : ℝ) : ℂ) := by rw [h2_pow]
  have hG13 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  change neretinDualLemmaIntegral u θ = _
  rw [neretinDualLemmaIntegral_eq hu hconv, neretinDualLemmaRHS_def, hu_prod,
    gammaC_two_thirds_spin, hG3θ]
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  rw [show (3 * I * (Gamma (2 / 3) / Gamma (1 / 3))) ^ 3 =
      27 * I ^ 3 * (Gamma (2 / 3) / Gamma (1 / 3)) ^ 3 by ring,
    show I ^ 3 = -I by rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, I_sq]; ring]
  field_simp [I_ne_zero, hG13]
  ring

/-- Sharpness witness: when nodes collide (`u = ![0, 0]`), `neretinDualLemmaIntegrand` fails
integrability even under `IsNeretinDualLemmaConv 1 ⟨2 / 3, 1⟩`. -/
theorem not_integrable_neretinDualLemmaIntegrand_one_noninjective_witness :
    ¬ Integrable (neretinDualLemmaIntegrand ![0, 0] ⟨2 / 3, 1⟩) volume := by
  have hu : ¬ Function.Injective (![0, 0] : Fin 2 → ℂ) := fun h ↦ by
    have heq : (0 : Fin 2) = 1 := h (by norm_num)
    exact absurd heq (by decide)
  have hconv : IsNeretinDualLemmaConv 1 ⟨2 / 3, 1⟩ := by
    rw [isNeretinDualLemmaConv_iff_div, FieldExponent.floor_eq_fst_sub]
    norm_num
  exact not_integrable_neretinDualLemmaIntegrand_of_not_injective hu hconv

/-- Sharpness witness: at the boundary exponent `θ = ⟨1 / 2, 0⟩` (where `(2 • θ).floor = 1`),
`neretinDualLemmaIntegrand ![0, 1]` fails integrability. -/
theorem not_integrable_neretinDualLemmaIntegrand_one_boundary_witness :
    ¬ Integrable (neretinDualLemmaIntegrand ![0, 1] ⟨1 / 2, 0⟩) volume := by
  have hu : Function.Injective (![0, 1] : Fin 2 → ℂ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  rw [integrable_neretinDualLemmaIntegrand_iff le_rfl hu, isNeretinDualLemmaConv_iff_div,
    FieldExponent.floor_eq_fst_sub]
  norm_num

end Papers.arxiv_2212_09112
