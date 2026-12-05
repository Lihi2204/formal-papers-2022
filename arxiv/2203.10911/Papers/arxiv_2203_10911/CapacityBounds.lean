module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10911.Defs
public import Papers.arxiv_2203_10911.TestFunctionBounds

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Localized Mass and Nonlinear Capacity Bounds

Localized $L^{(p+q)/2}$ mass, Lemma 2.1 (`\label{lk}`), and Hölder space-time capacity bounds
for R. Filippucci and M. Ghergu, *Higher order evolution inequalities with nonlinear convolution
terms* (`arXiv:2203.10911`, `Hyperbolic_inequalities.tex`).

## Main declarations

* `Papers.«arxiv-2203.10911».localizedMass`,
  `Papers.«arxiv-2203.10911».localizedMass_def`,
  `Papers.«arxiv-2203.10911».localizedMass_apply`,
  `Papers.«arxiv-2203.10911».localizedMass_nonneg`: spatial $L^{a/2}$ mass.
* `Papers.«arxiv-2203.10911».lemma_lk_general`,
  `Papers.«arxiv-2203.10911».lemma_lk`: quadratic convolution lower bounds.
* `Papers.«arxiv-2203.10911».exists_integral_abs_mul_iteratedDeriv_le`,
  `Papers.«arxiv-2203.10911».exists_integral_abs_mul_iteratedLaplacian_le`,
  `Papers.«arxiv-2203.10911».exists_integral_rhs_le_localizedMass`:
  Hölder space-time capacity bounds.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

* `\eqref{JJ}`, `\label{lk}`, `\eqref{J^2_1}`, `\eqref{weak_J^2}`, `\eqref{IJ}` (492–532,
  845–853): `localizedMass`, `lemma_lk_general`, `lemma_lk`.
* `\eqref{rho_tt<}`, `\eqref{estimat1}`, `\eqref{Delta_m_rho<}`, `\eqref{estimat2}`,
  `\eqref{weak_weak}`, `\eqref{weaksystem01}` (533–585, 875–888):
  `exists_integral_abs_mul_iteratedDeriv_le`,
  `exists_integral_abs_mul_iteratedLaplacian_le`,
  `exists_integral_rhs_le_localizedMass`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10911

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Distributions ENNReal Topology

/-! ### 1. Localized Mass Functional -/

section LocalizedMass

/-- Localized spatial `L^{a/2}` mass functional at time `t`,
`localizedMass u φ a t = ∫ x, |u (x, t)| ^ (a / 2) * φ (x, t)`. -/
noncomputable def localizedMass {N : ℕ} (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), |u (x, t)| ^ (a / 2) * φ (x, t)

/-- Definitional formula for `Papers.«arxiv-2203.10911».localizedMass`. -/
theorem localizedMass_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (a : ℝ) (t : ℝ) : localizedMass u φ a t =
      ∫ x : EuclideanSpace ℝ (Fin N), |u (x, t)| ^ (a / 2) * φ (x, t) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2203.10911».localizedMass`. -/
@[simp, grind =] theorem localizedMass_apply {N : ℕ} (u φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (a t : ℝ) : localizedMass u φ a t = ∫ x, |u (x, t)| ^ (a / 2) * φ (x, t) := rfl

/-- Nonnegativity of `localizedMass` when `0 ≤ φ`. -/
theorem localizedMass_nonneg {N : ℕ} (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hφ : ∀ pt, 0 ≤ φ pt) (a : ℝ) (t : ℝ) :
    0 ≤ localizedMass u φ a t :=
  integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hφ (x, t))

end LocalizedMass

/-! ### 2. Common Measure-Theory Helpers -/

section Helpers

private lemma ae_swap_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {P : α × β → Prop} (hP : ∀ᵐ pt ∂(μ.prod ν), P pt) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := Measure.ae_ae_of_ae_prod
  (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae.eventually hP)

private lemma prod_restrict_univ_Ioi {N : ℕ} : ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod
    volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) =
    volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private lemma setIntegral_prod_swap_eq {N : ℕ} {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hf : IntegrableOn f (s ×ˢ I) (volume.prod volume)) :
    ∫ pt in s ×ˢ I, f pt ∂(volume.prod volume) = ∫ t in I, ∫ x in s, f (x, t) := by
  rw [← setIntegral_prod_swap (s := s) (t := I) (f := f),
    setIntegral_prod (fun pt ↦ f pt.swap) hf.swap]; simp only [Prod.swap_prod_mk]

private lemma aestronglyMeasurable_setIntegral_space {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {A : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hA : MeasurableSet A) (hI : I ⊆ Set.Ioi (0 : ℝ))
    (hF : AEStronglyMeasurable F ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)))) :
    AEStronglyMeasurable (fun t ↦ ∫ x in A, F (x, t)) (volume.restrict I) := by
  rw [prod_restrict_univ_Ioi] at hF
  have h_ind : AEStronglyMeasurable (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ A.indicator
      (fun x ↦ F (x, pt.2)) pt.1) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [show (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ A.indicator (fun x ↦ F (x, pt.2)) pt.1) =
        (A ×ˢ Set.univ).indicator F from funext fun pt ↦ by by_cases h : pt.1 ∈ A <;> simp [h]]
    exact hF.indicator (hA.prod MeasurableSet.univ)
  rw [← show (fun t ↦ ∫ x, A.indicator (fun x ↦ F (x, t)) x) = fun t ↦ ∫ x in A, F (x, t) from
    funext fun _ ↦ integral_indicator hA]
  exact h_ind.prod_swap.integral_prod_right'.mono_measure (Measure.restrict_mono hI le_rfl)

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h; simp at h0⟩⟩

end Helpers

/-! ### 3. Lemma 2.1: Quadratic Convolution Lower Bound -/

section LemmaLk

private lemma potential_le_of_mem_Ioc {N : ℕ} {K : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K)
    {R₀ R : ℝ} (hR₀ : ∀ R' > R₀, sInf (K '' Ioo 0 R') = K R') (hRR₀ : R₀ < R) {r : ℝ}
    (hr : r ∈ Ioc 0 R) : K R ≤ K r := by
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact le_rfl
  · exact hK.le_of_mem_Ioo hR₀ R hRR₀ r ⟨hr.1, hlt⟩

private lemma integrable_mul_testFunction_of_locallyIntegrableOn {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hF : LocallyIntegrableOn F (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) :
    IntegrableOn (fun pt ↦ F pt * φ pt) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) := by
  let Kset := tsupport φ ∩ (Set.univ ×ˢ Set.Ici (0 : ℝ))
  have hK : IsCompact Kset := φ.hasCompactSupport.inter_right (isClosed_univ.prod isClosed_Ici)
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hKmul : Integrable (Kset.indicator fun pt ↦ F pt * φ pt) (volume.prod volume) :=
    (integrable_indicator_iff hK.measurableSet).mpr ((Integrable.bdd_mul (f := fun pt ↦ φ pt)
      (g := F) (hF.integrableOn_compact_subset inter_subset_right hK)
      φ.continuous.aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun pt ↦ by
        simpa [Real.norm_eq_abs] using hC pt)).congr (Filter.Eventually.of_forall fun _ ↦
        mul_comm _ _))
  refine ((integrable_indicator_iff (isClosed_univ.prod isClosed_Ici).measurableSet).mp
    (hKmul.congr (Filter.Eventually.of_forall fun pt ↦ ?_))).mono_set
    (prod_mono Subset.rfl Ioi_subset_Ici_self); by_cases hpt : pt ∈ Kset
  · simp [hpt, hpt.2]
  · simp only [indicator_of_notMem hpt]; by_cases hmem : pt ∈ Set.univ ×ˢ Set.Ici (0 : ℝ)
    · simp [hmem, image_eq_zero_of_notMem_tsupport (fun h ↦ hpt ⟨h, hmem⟩)]
    · simp [hmem]

private lemma lemma_lk_pointwise {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {K : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K) {R₀ : ℝ} (hR₀1 : 1 < R₀)
    (hR₀ : ∀ R' > R₀, sInf (K '' Set.Ioo 0 R') = K R') {R γ : ℝ} (hRR₀ : R₀ ≤ R)
    {κ : ℕ} (hκ : 1 ≤ κ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {t : ℝ}
    (hu_meas : AEStronglyMeasurable (fun x ↦ |u (x, t)|) volume)
    (hx_conv : ∀ᵐ x ∂volume, Integrable (fun y ↦ K ‖x - y‖ * |u (y, t)| ^ p) volume)
    (hG_int : Integrable (fun x ↦ radialConv K p u x t * |u (x, t)| ^ q *
      scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t)) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u (x, t)| ^ ((p + q) / 2) *
      scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t)) volume ∧
    K (4 * R) * (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith)) (p + q) t) ^ 2
      ≤ ∫ x : EuclideanSpace ℝ (Fin N), radialConv K p u x t * |u (x, t)| ^ q *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hR : 0 < R := by linarith
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
  let a : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |u (x, t)|
  let w : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ (x, t))
  have ha_meas : AEMeasurable a volume := hu_meas.aemeasurable.ennreal_ofReal
  have hw_meas : AEMeasurable w volume := (φ.continuous.comp
    (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal.aemeasurable
  let f1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ a x ^ (p / 2) * w x ^ (1 / 2 : ℝ)
  let f2 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ a x ^ (q / 2) * w x ^ (1 / 2 : ℝ)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
    (f := f1) (g := f2) ((ha_meas.pow_const _).mul (hw_meas.pow_const _))
    ((ha_meas.pow_const _).mul (hw_meas.pow_const _))
  rw [show (fun x ↦ (f1 * f2) x) = fun x ↦ a x ^ ((p + q) / 2) * w x from funext fun x ↦ by
      simp only [Pi.mul_apply, f1, f2]
      rw [show a x ^ (p / 2) * w x ^ (1 / 2 : ℝ) * (a x ^ (q / 2) * w x ^ (1 / 2 : ℝ)) =
          (a x ^ (p / 2) * a x ^ (q / 2)) * (w x ^ (1 / 2 : ℝ) * w x ^ (1 / 2 : ℝ)) by ring,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show p / 2 + q / 2 = (p + q) / 2 by ring, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        ENNReal.rpow_one],
    show (fun x ↦ f1 x ^ (2 : ℝ)) = fun x ↦ a x ^ p * w x from funext fun x ↦ by
      simp only [f1]; rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]; norm_num [mul_assoc],
    show (fun x ↦ f2 x ^ (2 : ℝ)) = fun x ↦ a x ^ q * w x from funext fun x ↦ by
      simp only [f2]; rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]; norm_num [mul_assoc]] at hcs
  have hcs_sq : (∫⁻ x, a x ^ ((p + q) / 2) * w x) ^ (2 : ℕ) ≤
      (∫⁻ y, a y ^ p * w y) * (∫⁻ x, a x ^ q * w x) := (pow_le_pow_left' hcs 2).trans_eq (by
    simp_rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num)
  have hK4R_pos : 0 < K (4 * R) := hK.pos (4 * R) (by linarith)
  have h_norm_le : ∀ z, w z ≠ 0 → ‖z‖ ≤ 2 * R := fun z hwz ↦ by
    have hφz : 0 < φ (z, t) := by
      by_contra hle; push Not at hle; exact hwz (ENNReal.ofReal_eq_zero.mpr hle)
    simpa [mem_closedBall_zero_iff] using (tsupport_scaledSpaceTimeTest_subset ϱ hϱ κ hκ R γ hR
      (subset_tsupport φ (Function.mem_support.mpr hφz.ne'))).1
  have hkernel_le : ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ ≤ 2 * R →
      ENNReal.ofReal (K (4 * R)) * (∫⁻ y, a y ^ p * w y) ≤
        ∫⁻ y, ENNReal.ofReal (K ‖x - y‖) * a y ^ p := fun x hx ↦ by
    rw [← lintegral_const_mul'' (f := fun y ↦ a y ^ p * w y) (ENNReal.ofReal (K (4 * R)))
      ((ha_meas.pow_const p).mul hw_meas)]
    refine lintegral_mono_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy; by_cases hwy : w y = 0
    · simp [hwy]
    · have := h_norm_le y hwy
      have hKle := potential_le_of_mem_Ioc hK hR₀ (R := 4 * R) (by linarith [hR₀1])
        ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)), (norm_sub_le x y).trans (by linarith)⟩
      have hwy_le : w y ≤ 1 := (ENNReal.ofReal_le_ofReal
        (scaledSpaceTimeTest_le_one ϱ hϱ κ hκ R γ hR (y, t))).trans_eq ENNReal.ofReal_one
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hKle)
        (mul_le_mul_of_nonneg_left hwy_le (by positivity))).trans_eq (by rw [mul_one])
  have htonelli : ENNReal.ofReal (K (4 * R)) * (∫⁻ x, a x ^ ((p + q) / 2) * w x) ^ (2 : ℕ) ≤
      ∫⁻ x, ENNReal.ofReal (radialConv K p u x t * |u (x, t)| ^ q * φ (x, t)) := by
    refine (mul_le_mul_of_nonneg_left hcs_sq (by positivity)).trans ?_
    rw [← mul_assoc, ← lintegral_const_mul'' (f := fun x ↦ a x ^ q * w x)
      (ENNReal.ofReal (K (4 * R)) * ∫⁻ y, a y ^ p * w y) ((ha_meas.pow_const q).mul hw_meas)]
    refine lintegral_mono_ae ?_; filter_upwards [hx_conv] with x hx_int; by_cases hwx : w x = 0
    · simp [hwx, le_antisymm (ENNReal.ofReal_eq_zero.mp hwx)
        (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t))]
    · have hconv_eq : ∫⁻ y, ENNReal.ofReal (K ‖x - y‖) * a y ^ p =
          ENNReal.ofReal (radialConv K p u x t) := by
        have hnn : ∀ᵐ y ∂volume, 0 ≤ K ‖x - y‖ * |u (y, t)| ^ p := by
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
          exact mul_nonneg (hK.pos ‖x - y‖ (norm_pos_iff.mpr (sub_ne_zero.mpr
            (Ne.symm hy)))).le (Real.rpow_nonneg (abs_nonneg _) _)
        rw [radialConv_def, ofReal_integral_eq_lintegral_ofReal hx_int hnn]
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
        rw [ENNReal.ofReal_mul (hK.pos ‖x - y‖
            (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))).le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      have hrc := radialConv_nonneg hN hK.nonneg p u x t
      refine (mul_le_mul_of_nonneg_right (hkernel_le x (h_norm_le x hwx)) (by positivity)).trans_eq
        ?_
      rw [hconv_eq, ENNReal.ofReal_mul (mul_nonneg hrc (Real.rpow_nonneg (abs_nonneg _) q)),
        ENNReal.ofReal_mul hrc, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]; ring
  have hG_nn : ∀ x, 0 ≤ radialConv K p u x t * |u (x, t)| ^ q * φ (x, t) := fun x ↦
    mul_nonneg (mul_nonneg (radialConv_nonneg hN hK.nonneg p u x t)
      (Real.rpow_nonneg (abs_nonneg _) q)) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t))
  rw [← ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nn)] at htonelli
  have hfin : ∫⁻ x, a x ^ ((p + q) / 2) * w x < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have hlt := lt_of_le_of_lt htonelli ENNReal.ofReal_lt_top
    rw [htop, ENNReal.top_pow (by omega : (2 : ℕ) ≠ 0), ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr hK4R_pos).ne'] at hlt; exact lt_irrefl ⊤ hlt
  have h_int : Integrable (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) volume :=
    ⟨((hu_meas.aemeasurable.pow_const _).aestronglyMeasurable).mul
      (φ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable, by
      simpa [HasFiniteIntegral, fun x ↦ show ‖|u (x, t)| ^ ((p + q) / 2) * φ (x, t)‖ₑ =
        a x ^ ((p + q) / 2) * w x by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t))), ENNReal.ofReal_mul
          (Real.rpow_nonneg (abs_nonneg _) _), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          (by positivity)]] using hfin⟩
  refine ⟨h_int, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hG_nn)).mp ?_⟩
  have hmass_eq : ENNReal.ofReal (localizedMass u φ (p + q) t) =
      ∫⁻ x, a x ^ ((p + q) / 2) * w x := by
    rw [localizedMass_def, ofReal_integral_eq_lintegral_ofReal h_int (Filter.Eventually.of_forall
      fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t)))]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
  rwa [ENNReal.ofReal_mul hK4R_pos.le, ENNReal.ofReal_pow (localizedMass_nonneg u
    (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR) (p + q) t) 2, hmass_eq]

/-- General quadratic convolution lower bound, giving both the pointwise-in-`t` lower bound and
its `t`-integrated form on `(0, 2 * R ^ γ)` for any nonnegative product
`radialConv K p u * |u|^q`. -/
theorem lemma_lk_general {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {K : ℝ → ℝ} (hK : IsRadialDecreasingPotential N K)
    {R₀ : ℝ} (hR₀1 : 1 < R₀) (hR₀ : ∀ R > R₀, sInf (K '' Set.Ioo 0 R) = K R)
    {R γ : ℝ} (hRR₀ : R₀ ≤ R) {κ : ℕ} (hκ : 1 ≤ κ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hloc : LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hae : ∀ᵐ pt ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        |u (x, t)| ^ ((p + q) / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t))
        volume ∧
      K (4 * R) * (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith))
          (p + q) t) ^ 2 ≤
        ∫ x : EuclideanSpace ℝ (Fin N), radialConv K p u x t * |u (x, t)| ^ q *
          scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t)) ∧
    IntegrableOn (fun t ↦ (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith))
        (p + q) t) ^ 2) (Set.Ioo 0 (2 * R ^ γ)) volume ∧
    K (4 * R) * ∫ t in Set.Ioo 0 (2 * R ^ γ),
        (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith)) (p + q) t) ^ 2 ≤
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), radialConv K p u pt.1 pt.2 * |u pt| ^ q *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) pt := by
  have hR : 0 < R := by linarith
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
  have hG_int := integrable_mul_testFunction_of_locallyIntegrableOn hloc φ
  have hG_prod : Integrable (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by rwa [← prod_restrict_univ_Ioi]
  have hae_prod : ∀ᵐ pt ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume := by
    rwa [← prod_restrict_univ_Ioi]
  have hu_prod : AEStronglyMeasurable u (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rwa [← prod_restrict_univ_Ioi]
  have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ ((p + q) / 2) * φ (x, t)) volume ∧
      K (4 * R) * (localizedMass u φ (p + q) t) ^ 2 ≤
        ∫ x, radialConv K p u x t * |u (x, t)| ^ q * φ (x, t) := by
    filter_upwards [hu_prod.prodMk_right.mono fun _ ht ↦ ht.norm, ae_swap_prod hae_prod,
      hG_prod.prod_left_ae] with t ht_u ht_conv ht_G
    exact lemma_lk_pointwise hN hp hq hK hR₀1 hR₀ hRR₀ hκ hϱ ht_u ht_conv ht_G
  have hmass_aesm : AEStronglyMeasurable (fun t ↦ (localizedMass u φ (p + q) t) ^ 2)
      (volume.restrict (Set.Ioo 0 (2 * R ^ γ))) :=
    ((aestronglyMeasurable_setIntegral_space MeasurableSet.univ Ioo_subset_Ioi_self
      ((hu_meas.norm.aemeasurable.pow_const ((p + q) / 2)).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable)).congr (Filter.Eventually.of_forall fun _ ↦ by
          simp)).pow 2
  have hG_t_int := hG_prod.integral_prod_right
  have h_mono_Ioo : IntegrableOn (fun t ↦ (localizedMass u φ (p + q) t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume := by
    refine ((hG_t_int.const_mul (K (4 * R))⁻¹).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).mono' hmass_aesm ?_
    filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hpt] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_inv_mul_iff₀ (hK.pos (4 * R) (by linarith))).mpr (by linarith [ht.2])
  refine ⟨hpt, h_mono_Ioo, ?_⟩
  calc K (4 * R) * ∫ t in Set.Ioo 0 (2 * R ^ γ), (localizedMass u φ (p + q) t) ^ 2
      = ∫ t in Set.Ioo 0 (2 * R ^ γ), K (4 * R) * (localizedMass u φ (p + q) t) ^ 2 := by
        rw [integral_const_mul]
    _ ≤ ∫ t in Set.Ioo 0 (2 * R ^ γ), ∫ x, radialConv K p u x t * |u (x, t)| ^ q * φ (x, t) := by
        refine integral_mono_ae (h_mono_Ioo.const_mul (K (4 * R)))
          (hG_t_int.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
        filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hpt] with t ht
        exact ht.2
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), ∫ x, radialConv K p u x t * |u (x, t)| ^ q * φ (x, t) :=
        setIntegral_mono_set hG_t_int (Filter.Eventually.of_forall fun t ↦ integral_nonneg fun x ↦
          mul_nonneg (mul_nonneg (radialConv_nonneg hN hK.nonneg p u x t)
            (Real.rpow_nonneg (abs_nonneg _) q))
            (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR (x, t)))
          Ioo_subset_Ioi_self.eventuallySubset
    _ = ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt := by
        rw [Measure.volume_eq_prod, setIntegral_prod_swap_eq hG_int]; simp_rw [setIntegral_univ]

/-- Quadratic convolution lower bound for weak evolution inequality solutions: for a.e. `t > 0`,
`u(·, t) ∈ L^{(p+q)/2}_{loc}(ℝ^N)` and
`K (4 * R) * J(t)^2 ≤ ∫ x, (K * |u|^p)(x, t) |u(x, t)|^q φ(x, t)`
for every `R ≥ R₀`, `γ > 0`, `κ ≥ 1`, and standard cutoff `ϱ`. -/
theorem lemma_lk {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsol : IsWeakEvolutionSol m k p q K uInit u) (hK : IsRadialDecreasingPotential N K)
    {R₀ : ℝ} (hR₀1 : 1 < R₀) (hR₀ : ∀ R > R₀, sInf (K '' Set.Ioo 0 R) = K R) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u (x, t)| ^ ((p + q) / 2)) volume ∧
      ∀ (R : ℝ) (hRR₀ : R₀ ≤ R) (γ : ℝ) (hγ : 0 < γ) (κ : ℕ) (hκ : 1 ≤ κ)
        (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ),
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u (x, t)| ^ ((p + q) / 2) *
          scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t)) volume ∧
        K (4 * R) * (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith))
            (p + q) t) ^ 2 ≤
          ∫ x : EuclideanSpace ℝ (Fin N), radialConv K p u x t * |u (x, t)| ^ q *
            scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t) := by
  have hae_prod : ∀ᵐ pt ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume := by
    rw [← prod_restrict_univ_Ioi]; exact hsol.ae_integrable_radialConv
  have hu_prod : AEStronglyMeasurable u (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [← prod_restrict_univ_Ioi]; exact (hsol.locallyIntegrableOn.mono_set
      (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  have hnonlin_n : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ∈ Set.Icc (0 : ℝ) n →
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ radialConv K p u x t * |u (x, t)| ^ q)
        (closedBall 0 n) volume := fun n ↦ by
    have hK_prod : Integrable (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
        ((volume.restrict (closedBall 0 n)).prod (volume.restrict (Set.Icc (0 : ℝ) n))) := by
      rw [Measure.prod_restrict]
      exact hsol.locallyIntegrableOn_nonlin.integrableOn_compact_subset
        (prod_mono (subset_univ _) fun _ ht ↦ ht.1) ((isCompact_closedBall _ _).prod isCompact_Icc)
    have hslice := hK_prod.prod_left_ae
    rw [ae_restrict_iff' measurableSet_Icc] at hslice; exact ae_restrict_of_ae hslice
  have hnonlin_all : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), LocallyIntegrable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ radialConv K p u x t * |u (x, t)| ^ q) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_all_iff.mpr hnonlin_n] with t ht0 ht
    rw [locallyIntegrable_iff]; intro C hC
    obtain ⟨r, hCr⟩ := hC.isBounded.subset_ball 0; obtain ⟨n, hn⟩ := exists_nat_ge (max r t)
    exact (ht n ⟨ht0.le, (le_max_right r t).trans hn⟩).mono_set (hCr.trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall ((le_max_left r t).trans hn))))
  obtain ⟨ϱ₀, hϱ₀⟩ := exists_isStandardRadialCutoff
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_prod.prodMk_right.mono fun _ ht ↦ ht.norm,
    ae_swap_prod hae_prod, hnonlin_all] with t ht0 ht_u ht_conv ht_nonlin
  have h_for_any : ∀ (R : ℝ) (hRR₀ : R₀ ≤ R) (γ : ℝ) (κ : ℕ) (hκ : 1 ≤ κ)
      (ϱ : ℝ → ℝ) (hϱ : IsStandardRadialCutoff ϱ),
      Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ |u (x, t)| ^ ((p + q) / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t)) volume ∧
      K (4 * R) * (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith))
          (p + q) t) ^ 2 ≤
        ∫ x : EuclideanSpace ℝ (Fin N), radialConv K p u x t * |u (x, t)| ^ q *
          scaledSpaceTimeTest ϱ hϱ κ hκ R γ (by linarith) (x, t) := by
    intro R hRR₀ γ κ hκ ϱ hϱ; have hR : 0 < R := by linarith
    let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ R γ hR
    have hφ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ φ (x, t)) :=
      φ.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).bddAbove_image
      hφ_cont.abs.continuousOn
    have hcb : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)) :=
      measurableSet_closedBall
    have hG_int : Integrable (fun x ↦ radialConv K p u x t * |u (x, t)| ^ q * φ (x, t)) volume := by
      rw [show (fun x ↦ radialConv K p u x t * |u (x, t)| ^ q * φ (x, t)) =
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)).indicator
            (fun x ↦ radialConv K p u x t * |u (x, t)| ^ q * φ (x, t)) from funext fun x ↦ by
          by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R)
          · rw [indicator_of_mem hx]
          · rw [mem_closedBall_zero_iff, not_le] at hx
            rw [indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hx.not_ge),
              scaledSpaceTimeTest_eq_zero_of_norm_gt ϱ hϱ κ hκ R γ hR hx t, mul_zero],
        integrable_indicator_iff hcb]
      refine (Integrable.bdd_mul (f := fun x ↦ φ (x, t))
        (g := fun x ↦ radialConv K p u x t * |u (x, t)| ^ q)
        (ht_nonlin.integrableOn_isCompact (isCompact_closedBall _ _))
        hφ_cont.aestronglyMeasurable.restrict (by
          filter_upwards [ae_restrict_mem hcb] with x hx
          simpa [Real.norm_eq_abs] using hM ⟨x, hx, rfl⟩)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    exact lemma_lk_pointwise hsol.one_le_dim hsol.pos_p hsol.pos_q hK hR₀1 hR₀ hRR₀ hκ hϱ
      ht_u ht_conv hG_int
  refine ⟨?_, fun R hRR₀ γ _ κ hκ ϱ hϱ ↦ h_for_any R hRR₀ γ κ hκ ϱ hϱ⟩
  rw [locallyIntegrable_iff]; intro C hC; obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
  let R : ℝ := max R₀ (max r (t + 1))
  refine ((h_for_any R (le_max_left _ _) 1 1 le_rfl ϱ₀ hϱ₀).1.integrableOn.mono_set
    (hr.trans ball_subset_closedBall)).congr_fun (fun x hx ↦ ?_) hC.measurableSet
  dsimp only; rw [scaledSpaceTimeTest_eq_one_of_mem ϱ₀ hϱ₀ 1 le_rfl R 1
    (by linarith [le_max_left R₀ (max r (t + 1))])
    (lt_of_lt_of_le (mem_ball_zero_iff.mp (hr hx)) ((le_max_left _ _).trans (le_max_right _ _)))
    (by rw [Real.rpow_one, abs_of_pos ht0]
        exact lt_of_lt_of_le (lt_add_one t) ((le_max_right _ _).trans (le_max_right _ _))), mul_one]

end LemmaLk

/-! ### 4. Hölder RHS Capacity Bounds -/

section HolderRHS

private lemma contDiff_comp_norm_div_local {N : ℕ} {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ ϱ (‖x‖ / R)) := by
  rw [contDiff_iff_contDiffAt]; intro x; rcases lt_or_ge ‖x‖ R with hx | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact ((isStandardRadialCutoff_iff ϱ).mp hϱ).2.2.2.1 (‖y‖ / R)
      ⟨by linarith [div_nonneg (norm_nonneg y) hR.le],
        (div_lt_one hR).mpr (mem_ball_zero_iff.mp hy)⟩
  · exact ((isStandardRadialCutoff_iff ϱ).mp hϱ).1.contDiffAt.comp x
      ((contDiffAt_norm ℝ (norm_pos_iff.mp (hR.trans_le hx))).div_const R)

private lemma iteratedFDeriv_pow_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {x : E} (hx : f x = 0) :
    ∀ (κ j : ℕ), j < κ → iteratedFDeriv ℝ j (fun y ↦ f y ^ κ) x = 0 := by
  intro κ; induction κ with
  | zero => intro j hj; omega
  | succ κ ih =>
    intro j hj; refine norm_le_zero_iff.mp ?_
    rw [show (fun y ↦ f y ^ (κ + 1)) = fun y ↦ f y * f y ^ κ from funext fun y ↦ pow_succ' _ _]
    refine (norm_iteratedFDeriv_mul_le hf (hf.pow κ) x (n := j) (by simp)).trans
      (Finset.sum_nonpos fun i hi ↦ ?_)
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.eq_zero_or_pos i with rfl | _ <;> [simp [hx]; simp [ih (j - i) (by omega)]]

private lemma iteratedFDeriv_laplacian_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    {x : E} {j : ℕ} (hj : iteratedFDeriv ℝ (j + 2) h x = 0) :
    iteratedFDeriv ℝ j (Δ h) x = 0 := by
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (stdOrthonormalBasis ℝ E i))
  have hL : Δ h = L ∘ fderiv ℝ (fderiv ℝ h) := funext fun y ↦ by
    simp [L, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ h)) :=
    (hh.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ h)).fderiv_right (by simp)
  have hfd0 : iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ h)) x = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv, hj, norm_zero]
  rw [hL, L.iteratedFDeriv_comp_left h2.contDiffAt (by simp), hfd0]; ext; simp

private lemma iteratedLaplacian_eq_zero_of_iteratedFDeriv_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (m : ℕ) {h : E → ℝ}, ContDiff ℝ ∞ h → ∀ {x : E},
      (∀ j ≤ 2 * m, iteratedFDeriv ℝ j h x = 0) → InnerProductSpace.iteratedLaplacian m h x = 0
  | 0, h, _, x, hj => by
    have hn : ‖h x‖ = 0 := by simpa [norm_iteratedFDeriv_zero] using congrArg norm (hj 0 le_rfl)
    simpa [InnerProductSpace.iteratedLaplacian_zero] using hn
  | m + 1, h, hh, x, hj => by
    rw [InnerProductSpace.iteratedLaplacian_succ']
    exact iteratedLaplacian_eq_zero_of_iteratedFDeriv_zero m (hh.laplacian (by simp)) fun j _ ↦
      iteratedFDeriv_laplacian_eq_zero hh (hj (j + 2) (by omega))

private lemma iteratedDeriv_scaledSpaceTimeTest_eq_zero_of_eq_zero {N k κ : ℕ} (hk : k < κ)
    (hκ1 : 1 ≤ κ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R)
    {pt : EuclideanSpace ℝ (Fin N) × ℝ} (h0 : scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt = 0) :
    iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2 = 0 := by
  rw [scaledSpaceTimeTest_apply, mul_eq_zero, pow_eq_zero_iff (by omega),
    pow_eq_zero_iff (by omega)] at h0; rcases h0 with hx0 | ht0
  · rw [show (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) = fun _ ↦ 0 from
      funext fun s ↦ by rw [scaledSpaceTimeTest_apply, hx0, zero_pow (by omega), zero_mul],
      iteratedDeriv_const]; split_ifs <;> rfl
  · rw [show (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) =
      fun s ↦ (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (s / R ^ γ)) ^ κ from funext fun s ↦
        scaledSpaceTimeTest_apply ϱ hϱ κ hκ1 R γ hR (pt.1, s), iteratedDeriv_const_mul_field]
    have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ ϱ (s / R ^ γ)) :=
      ((isStandardRadialCutoff_iff ϱ).mp hϱ).1.comp (contDiff_id.div_const _)
    rw [show iteratedDeriv k (fun s : ℝ ↦ (ϱ (s / R ^ γ)) ^ κ) pt.2 = 0 by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_pow_eq_zero hcd ht0 κ k hk]; simp,
      mul_zero]

private lemma iteratedLaplacian_scaledSpaceTimeTest_eq_zero_of_eq_zero {N m κ : ℕ} (hm : 2 * m < κ)
    (hκ1 : 1 ≤ κ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R)
    {pt : EuclideanSpace ℝ (Fin N) × ℝ} (h0 : scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR pt = 0) :
    InnerProductSpace.iteratedLaplacian m
      (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1 = 0 := by
  rw [scaledSpaceTimeTest_apply, mul_eq_zero, pow_eq_zero_iff (by omega),
    pow_eq_zero_iff (by omega)] at h0; rcases h0 with hx0 | ht0
  · have hcd := contDiff_comp_norm_div_local (N := N) hϱ hR
    have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) =
        (ϱ (pt.2 / R ^ γ)) ^ κ • fun y ↦ (ϱ (‖y‖ / R)) ^ κ := by
      ext y; rw [Pi.smul_apply, smul_eq_mul, scaledSpaceTimeTest_apply, mul_comm]
    rw [hfun, (InnerProductSpace.iteratedLaplacian_smul_nhds _
        ((hcd.pow κ).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).eq_of_nhds,
      Pi.smul_apply, smul_eq_mul, iteratedLaplacian_eq_zero_of_iteratedFDeriv_zero m (hcd.pow κ)
        fun j hj ↦ iteratedFDeriv_pow_eq_zero hcd hx0 κ j (lt_of_le_of_lt hj hm), mul_zero]
  · rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦
      scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) = 0 from funext fun y ↦ by
        rw [scaledSpaceTimeTest_apply, ht0, zero_pow (by omega), mul_zero, Pi.zero_apply],
      InnerProductSpace.iteratedLaplacian_zero_fun, Pi.zero_apply]

private lemma continuous_iteratedDeriv_scaledSpaceTimeTest {N k κ : ℕ} (hκ1 : 1 ≤ κ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R) :
    Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) pt.2) := by
  have h1 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (‖pt.1‖ / R)) ^ κ) :=
    ((contDiff_comp_norm_div_local hϱ hR).pow κ).continuous.comp continuous_fst
  have hcd : ContDiff ℝ ∞ (fun s : ℝ ↦ (ϱ s) ^ κ) :=
    ((isStandardRadialCutoff_iff ϱ).mp hϱ).1.pow κ
  have h2 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      (R ^ (-γ)) ^ k * iteratedDeriv k (fun s : ℝ ↦ (ϱ s) ^ κ) (R ^ (-γ) * pt.2)) :=
    continuous_const.mul
      ((hcd.continuous_iteratedDeriv k (by simp)).comp (continuous_const.mul continuous_snd))
  refine (h1.mul h2).congr fun pt ↦ ?_
  rw [show (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (pt.1, s)) =
    fun s ↦ (ϱ (‖pt.1‖ / R)) ^ κ * (ϱ (R ^ (-γ) * s)) ^ κ from funext fun s ↦ by
      rw [scaledSpaceTimeTest_apply, Real.rpow_neg hR.le, inv_mul_eq_div],
    iteratedDeriv_const_mul_field, Pi.mul_apply]
  exact congrArg _ (congrFun (iteratedDeriv_comp_const_mul (n := k) (hcd.of_le (by simp))
    (R ^ (-γ))) pt.2).symm

private lemma continuous_iteratedLaplacian_scaledSpaceTimeTest {N m κ : ℕ} (hκ1 : 1 ≤ κ)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {R γ : ℝ} (hR : 0 < R) :
    Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ InnerProductSpace.iteratedLaplacian m
      (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) pt.1) := by
  let η₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (ϱ ‖x‖) ^ κ
  have hη₁_cd : ContDiff ℝ ∞ η₁ := by
    simpa [η₁] using (contDiff_comp_norm_div_local hϱ one_pos).pow κ
  have hle : (0 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    rw [zero_add, ← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  have hlap_cd : ContDiff ℝ (0 : ℕ∞) (InnerProductSpace.iteratedLaplacian m η₁) :=
    hη₁_cd.iteratedLaplacian hle
  have h1 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ (ϱ (pt.2 / R ^ γ)) ^ κ) :=
    (((isStandardRadialCutoff_iff ϱ).mp hϱ).1.pow κ).continuous.comp (continuous_snd.div_const _)
  have h2 : Continuous (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      (R⁻¹) ^ (2 * m) * InnerProductSpace.iteratedLaplacian m η₁ (R⁻¹ • pt.1)) :=
    continuous_const.mul (hlap_cd.continuous.comp
      ((continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin N) × ℝ ↦ R⁻¹)).smul
        continuous_fst))
  refine (h1.mul h2).congr fun pt ↦ ?_
  have hfun : (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (y, pt.2)) =
      (ϱ (pt.2 / R ^ γ)) ^ κ • fun y : EuclideanSpace ℝ (Fin N) ↦ η₁ (R⁻¹ • y) := by
    ext y; rw [Pi.smul_apply, smul_eq_mul, scaledSpaceTimeTest_apply, mul_comm]
    simp only [η₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
  have hcd : ContDiffAt ℝ (2 * m : ℕ) (fun y : EuclideanSpace ℝ (Fin N) ↦ η₁ (R⁻¹ • y)) pt.1 :=
    (hη₁_cd.comp (contDiff_id.const_smul R⁻¹)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hfun, (InnerProductSpace.iteratedLaplacian_smul_nhds _ hcd).eq_of_nhds, Pi.smul_apply,
    congrFun (InnerProductSpace.iteratedLaplacian_comp_smul_right m R⁻¹ η₁) pt.1]
  simp only [Pi.mul_apply, smul_eq_mul]

private lemma integrableOn_rpow_half_prod_Ioo {N κ : ℕ} (hκ : 1 ≤ κ) {a R γ : ℝ} (hR : 0 < R)
    {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hu_mass_int : IntegrableOn (fun t ↦
      (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) a t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)) volume) :
    IntegrableOn (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) a)
      (Set.Ioo 0 (2 * R ^ γ)) volume ∧ IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
        |u pt| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt)
      (Set.univ ×ˢ Set.Ioo 0 (2 * R ^ γ)) (volume.prod volume) := by
  have hu_prod : AEStronglyMeasurable u (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rwa [← prod_restrict_univ_Ioi]
  have hH_aesm : AEStronglyMeasurable (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      |u pt| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    ((hu_prod.norm.aemeasurable.pow_const _).aestronglyMeasurable).mul
      (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR).continuous.aestronglyMeasurable
  have hIoo_sub : Set.Ioo 0 (2 * R ^ γ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hmass_int : IntegrableOn (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) a)
      (Set.Ioo 0 (2 * R ^ γ)) volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).add hu_mass_int).mono'
      (hH_aesm.prod_swap.integral_prod_right'.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (localizedMass_nonneg u (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR)
      a t)]; simp only [Pi.add_apply]
    nlinarith [sq_nonneg (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) a t - 1)]
  refine ⟨hmass_int, ?_⟩
  have hprod_Ioo_eq : ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume).restrict
      (Set.univ ×ˢ Set.Ioo 0 (2 * R ^ γ)) = volume.prod (volume.restrict (Set.Ioo 0 (2 * R ^ γ)))
      := by rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hH_aesm_Ioo := hH_aesm.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono hIoo_sub le_rfl))
  have hH_nn : ∀ pt : EuclideanSpace ℝ (Fin N) × ℝ,
      0 ≤ |u pt| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR pt := fun pt ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR pt)
  refine ⟨by rw [hprod_Ioo_eq]; exact hH_aesm_Ioo, ?_⟩
  rw [HasFiniteIntegral, hprod_Ioo_eq, lintegral_prod_symm _ hH_aesm_Ioo.eNorm]
  have hcongr : (fun t ↦ ∫⁻ x, ‖|u (x, t)| ^ (a / 2) *
      scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)‖ₑ) =ᵐ[volume.restrict (Set.Ioo 0 (2 * R ^ γ))]
      fun t ↦ ENNReal.ofReal (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR) a t) := by
    filter_upwards [ae_mono (Measure.restrict_mono hIoo_sub le_rfl) hu_slice_int] with t ht
    rw [show (fun x ↦ ‖|u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)‖ₑ) =
      fun x ↦ ENNReal.ofReal (|u (x, t)| ^ (a / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ R γ hR (x, t)) from funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hH_nn (x, t))],
      localizedMass_def, ← ofReal_integral_eq_lintegral_ofReal ht
        (Filter.Eventually.of_forall fun x ↦ hH_nn (x, t))]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hmass_int
    (Filter.Eventually.of_forall fun t ↦
      localizedMass_nonneg u (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ R γ hR) a t)]
  exact ENNReal.ofReal_lt_top

private lemma integral_Ioo_sq_holder_rpow {c d a : ℝ} (hcd : c ≤ d) (ha : 0 < a) {ψ : ℝ → ℝ}
    (hψ_nn : ∀ t, 0 ≤ ψ t) (hψ_int : IntegrableOn ψ (Set.Ioo c d) volume)
    (hψ_sq : IntegrableOn (fun t ↦ (ψ t) ^ 2) (Set.Ioo c d) volume) :
    (∫ t in Set.Ioo c d, ψ t) ^ (2 / a) ≤
      (d - c) ^ (1 / a) * (∫ t in Set.Ioo c d, (ψ t) ^ 2) ^ (1 / a) := by
  let μ := volume.restrict (Set.Ioo c d); have _ : IsFiniteMeasure μ := ⟨by simp⟩
  have hψ_memLp : MemLp ψ (ENNReal.ofReal 2) μ := by
    rw [← integrable_norm_rpow_iff hψ_int.aestronglyMeasurable (by simp) (by simp)]
    rw [IntegrableOn] at hψ_sq; simpa [Real.norm_of_nonneg (hψ_nn _)] using hψ_sq
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    ((Real.holderConjugate_iff (p := 2) (q := 2)).mpr ⟨by norm_num, by norm_num⟩)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) (Filter.Eventually.of_forall hψ_nn)
    (memLp_const 1) hψ_memLp
  have hμ : μ.real Set.univ = d - c := by simp [μ, Real.volume_real_Ioo, sub_nonneg.mpr hcd]
  have h1 : ∫ t in Set.Ioo c d, ψ t ≤
      (d - c) ^ (2⁻¹ : ℝ) * (∫ t in Set.Ioo c d, (ψ t) ^ 2) ^ (2⁻¹ : ℝ) := by
    simpa [μ, hμ, Real.rpow_two] using hcs
  refine (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hψ_nn t) h1
    (by positivity : 0 ≤ 2 / a)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hcd) _)
      (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ sq_nonneg (ψ t)) _),
    ← Real.rpow_mul (sub_nonneg.mpr hcd),
    ← Real.rpow_mul (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ sq_nonneg (ψ t))]
  have ha0 : a ≠ 0 := ha.ne'; rw [show (2⁻¹ : ℝ) * (2 / a) = 1 / a by field_simp]

private lemma holder_univ_Ioi_of_factor {N : ℕ} {a : ℝ} (ha : 2 < a)
    {φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)}
    (hφ_nn : ∀ pt, 0 ≤ φ pt) {D : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hD_meas : AEStronglyMeasurable D ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hD_zero : ∀ pt ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ), φ pt = 0 → D pt = 0)
    {S : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ))
    (hD_supp : ∀ᵐ pt ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      pt ∉ S → D pt = 0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    (hH_int : IntegrableOn (fun pt ↦ |u pt| ^ (a / 2) * φ pt) S (volume.prod volume))
    (hG_int : IntegrableOn (fun pt ↦ (φ pt) ^ (1 - a / (a - 2)) * |D pt| ^ (a / (a - 2)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume)) :
    IntegrableOn (fun pt ↦ |u pt| * |D pt|) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
    ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| * |D pt| ≤
      (∫ pt in S, |u pt| ^ (a / 2) * φ pt) ^ (2 / a) * (∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        (φ pt) ^ (1 - a / (a - 2)) * |D pt| ^ (a / (a - 2))) ^ ((a - 2) / a) := by
  let μ := ((volume : Measure (EuclideanSpace ℝ (Fin N))).prod volume).restrict
    (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  let p₁ : ℝ := a / 2; let ς : ℝ := a / (a - 2)
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith
  have hς_pos : 0 < ς := by dsimp [ς]; positivity
  have hconj : p₁.HolderConjugate ς := Real.holderConjugate_iff.mpr
    ⟨by dsimp [p₁]; linarith, by dsimp [p₁, ς]; field_simp; ring⟩
  let f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ≥0∞ :=
    S.indicator fun pt ↦ ENNReal.ofReal (|u pt| * (φ pt) ^ (2 / a))
  let g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ≥0∞ :=
    fun pt ↦ ENNReal.ofReal ((φ pt) ^ (-2 / a) * |D pt|)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (f := f) (g := g)
    (((hu_meas.norm.aemeasurable.mul
      (φ.continuous.measurable.pow_const _).aemeasurable).ennreal_ofReal).indicator hS_meas)
    (((φ.continuous.measurable.pow_const _).aemeasurable.mul
      hD_meas.norm.aemeasurable).ennreal_ofReal)
  have h_ae_eq : (fun pt ↦ ENNReal.ofReal (|u pt| * |D pt|)) =ᵐ[μ] fun pt ↦ (f * g) pt := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi), hD_supp]
      with pt hpt_mem hpt_supp; by_cases hptS : pt ∈ S
    · simp only [Pi.mul_apply, f, g, indicator_of_mem hptS]
      rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hφ_nn pt) _))]
      congr 1; rcases eq_or_lt_of_le (hφ_nn pt) with h0 | hpos
      · simp [hD_zero pt hpt_mem h0.symm, h0.symm, Real.zero_rpow (by positivity : (2 / a) ≠ 0)]
      · rw [show |u pt| * (φ pt) ^ (2 / a) * ((φ pt) ^ (-2 / a) * |D pt|) =
            |u pt| * ((φ pt) ^ (2 / a) * (φ pt) ^ (-(2 / a))) * |D pt| by rw [neg_div]; ring,
          ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
    · simp [f, indicator_of_notMem hptS, hpt_supp hptS]
  have hf_pow : (fun pt ↦ f pt ^ p₁) =
      S.indicator fun pt ↦ ENNReal.ofReal (|u pt| ^ (a / 2) * φ pt) := by
    ext pt; by_cases hptS : pt ∈ S
    · simp only [f, indicator_of_mem hptS]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (hφ_nn pt) _)) hp₁_pos.le, Real.mul_rpow (abs_nonneg _)
          (Real.rpow_nonneg (hφ_nn pt) _), ← Real.rpow_mul (hφ_nn pt),
        show (2 / a) * p₁ = 1 by dsimp [p₁]; field_simp, Real.rpow_one]
    · simp [f, indicator_of_notMem hptS, ENNReal.zero_rpow_of_pos hp₁_pos]
  have hg_pow : (fun pt ↦ g pt ^ ς) = fun pt ↦ ENNReal.ofReal ((φ pt) ^ (1 - ς) * |D pt| ^ ς) := by
    ext pt; simp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg (hφ_nn pt) _)
        (abs_nonneg _)) hς_pos.le, Real.mul_rpow (Real.rpow_nonneg (hφ_nn pt) _) (abs_nonneg _),
      ← Real.rpow_mul (hφ_nn pt), show (-2 / a) * ς = 1 - ς by
        dsimp [ς]; field_simp [show a - 2 ≠ 0 by linarith]; ring]
  have hS_nn : 0 ≤ ∫ pt in S, |u pt| ^ (a / 2) * φ pt := setIntegral_nonneg hS_meas fun pt _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hφ_nn pt)
  have hG_nn : 0 ≤ ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), (φ pt) ^ (1 - ς) * |D pt| ^ ς :=
    setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦
      mul_nonneg (Real.rpow_nonneg (hφ_nn pt) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← lintegral_congr_ae h_ae_eq, hf_pow, hg_pow] at hholder
  have hf_lint_eq : ∫⁻ pt, S.indicator (fun pt ↦ ENNReal.ofReal (|u pt| ^ (a / 2) * φ pt)) pt ∂μ =
      ENNReal.ofReal (∫ pt in S, |u pt| ^ (a / 2) * φ pt) := by
    rw [lintegral_indicator hS_meas, Measure.restrict_restrict hS_meas, inter_eq_left.mpr hS_sub,
      Measure.volume_eq_prod]
    exact (ofReal_integral_eq_lintegral_ofReal hH_int (Filter.Eventually.of_forall fun pt ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hφ_nn pt))).symm
  have hg_lint_eq : ∫⁻ pt, ENNReal.ofReal ((φ pt) ^ (1 - ς) * |D pt| ^ ς) ∂μ =
      ENNReal.ofReal (∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), (φ pt) ^ (1 - ς) * |D pt| ^ ς) := by
    rw [Measure.volume_eq_prod]; exact (ofReal_integral_eq_lintegral_ofReal hG_int
      (Filter.Eventually.of_forall fun pt ↦
        mul_nonneg (Real.rpow_nonneg (hφ_nn pt) _) (Real.rpow_nonneg (abs_nonneg _) _))).symm
  rw [hf_lint_eq, hg_lint_eq, show 1 / p₁ = 2 / a by dsimp [p₁]; field_simp,
    show 1 / ς = (a - 2) / a by dsimp [ς]; field_simp,
    ENNReal.ofReal_rpow_of_nonneg hS_nn (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hG_nn (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hS_nn _)] at hholder
  have h_int : IntegrableOn (fun pt ↦ |u pt| * |D pt|) (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (volume.prod volume) := ⟨hu_meas.norm.mul hD_meas.norm, by
    simp only [HasFiniteIntegral, fun pt ↦ show ‖|u pt| * |D pt|‖ₑ =
      ENNReal.ofReal (|u pt| * |D pt|) by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]]
    dsimp only [μ] at hholder; exact lt_of_le_of_lt hholder ENNReal.ofReal_lt_top⟩
  refine ⟨h_int, ?_⟩; rw [← ofReal_integral_eq_lintegral_ofReal h_int
    (Filter.Eventually.of_forall fun pt ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg hG_nn _))).mp hholder

private lemma rpow_exp_simplify {R : ℝ} (hR : 0 < R) {m k : ℕ} (hk : 1 ≤ k)
    {N a γ : ℝ} (ha : 2 < a) (hγ : γ = (2 * m : ℝ) / k) :
    (R ^ ((N + γ - (2 * m : ℝ) * (a / (a - 2))) * ((a - 2) / a))) * R ^ (γ / a) =
      R ^ (N - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) := by
  rw [← Real.rpow_add hR]; congr 1
  have ha0 : a ≠ 0 := by linarith
  have ha2 : a - 2 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  subst hγ; field_simp; ring

private lemma holder_rhs_combine_rpow {N m k : ℕ} (hk : 1 ≤ k) {a γ R C_cap c_t I_t I_cap : ℝ}
    (hR : 0 < R) (ha : 2 < a) (hγ : γ = (2 * m : ℝ) / k) (hC : 0 ≤ C_cap) (hc : 0 ≤ c_t)
    (hIt : 0 ≤ I_t) (hIcap : 0 ≤ I_cap) {S_t : ℝ}
    (ht : S_t ^ (2 / a) ≤ c_t * R ^ (γ / a) * I_t ^ (1 / a))
    (hcap : I_cap ≤ C_cap * R ^ ((N : ℝ) + γ - 2 * m * (a / (a - 2)))) :
    S_t ^ (2 / a) * I_cap ^ ((a - 2) / a) ≤ (C_cap ^ ((a - 2) / a) * c_t) *
      R ^ ((N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) *
      I_t ^ (1 / a) := by
  refine (mul_le_mul ht ((Real.rpow_le_rpow hIcap hcap (by positivity)).trans_eq (by
    rw [Real.mul_rpow hC (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]))
    (Real.rpow_nonneg hIcap _) (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hR.le _))
    (Real.rpow_nonneg hIt _))).trans_eq ?_
  rw [show (c_t * R ^ (γ / a) * I_t ^ (1 / a)) * (C_cap ^ ((a - 2) / a) *
      R ^ (((N : ℝ) + γ - (2 * m : ℝ) * (a / (a - 2))) * ((a - 2) / a))) =
    (C_cap ^ ((a - 2) / a) * c_t) * ((R ^ (((N : ℝ) + γ - (2 * m : ℝ) * (a / (a - 2))) *
      ((a - 2) / a))) * R ^ (γ / a)) * I_t ^ (1 / a) by ring, rpow_exp_simplify hR hk ha hγ]

private lemma integrableOn_annulus_sq_le_localizedMass {N κ : ℕ} (hκ1 : 1 ≤ κ) {a R γ : ℝ}
    (hR : 0 < R) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))))
    {A : Set (EuclideanSpace ℝ (Fin N))} (hA : MeasurableSet A)
    (hu_mass_int : IntegrableOn (fun t ↦
      (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) a t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), Integrable (fun x ↦
      |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) volume) :
    IntegrableOn (fun t ↦ (∫ x in A, |u (x, t)| ^ (a / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) ^ 2) (Set.Ioo 0 (2 * R ^ γ)) volume ∧
    ∫ t in Set.Ioo 0 (2 * R ^ γ), (∫ x in A, |u (x, t)| ^ (a / 2) *
        scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR (x, t)) ^ 2 ≤ ∫ t in Set.Ioo 0 (2 * R ^ γ),
        (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ hκ1 R γ hR) a t) ^ 2 := by
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 R γ hR
  have hIoo_sub : Set.Ioo 0 (2 * R ^ γ) ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have h_aesm := (aestronglyMeasurable_setIntegral_space hA hIoo_sub
    ((hu_meas.norm.aemeasurable.pow_const (a / 2)).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable)).pow 2
  have hpt_le : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 (2 * R ^ γ))),
      (∫ x in A, |u (x, t)| ^ (a / 2) * φ (x, t)) ^ 2 ≤ (localizedMass u φ a t) ^ 2 := by
    filter_upwards [ae_mono (Measure.restrict_mono hIoo_sub le_rfl) hu_slice_int] with t ht
    refine pow_le_pow_left₀ (setIntegral_nonneg hA fun x _ ↦ mul_nonneg (Real.rpow_nonneg
      (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR (x, t))) ?_ 2
    rw [localizedMass_def]
    exact setIntegral_le_integral ht (Filter.Eventually.of_forall fun x ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR (x, t)))
  have h_int : IntegrableOn (fun t ↦ (∫ x in A, |u (x, t)| ^ (a / 2) * φ (x, t)) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume :=
    hu_mass_int.mono' h_aesm (hpt_le.mono fun _ ht ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨h_int, integral_mono_ae h_int hu_mass_int hpt_le⟩

/-- Hölder RHS capacity bound for time derivatives: for `1 ≤ N, m, k`, `2 < a`, `γ = 2m / k`,
`(max (2m) k) * (a / (a - 2)) ≤ κ`, there exists `C > 0` independent of `R > 0` such that
`|u| * |∂_t^k φ_R|` is integrable on `ℝ^N × (0, ∞)` and its integral is at most
`C * R ^ (N - 2m(1 - 1/k) - (2N + 2m/k)/a) * (∫_{R^γ}^{2R^γ} (localizedMass u φ_R a t)^2 dt)^{1/a}`.
-/
theorem exists_integral_abs_mul_iteratedDeriv_le {N m k κ : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hk : 1 ≤ k) {a γ : ℝ} (ha : 2 < a) (hγ : γ = (2 * m : ℝ) / k)
    (hκ : (max (2 * m) k : ℝ) * (a / (a - 2)) ≤ κ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_loc : LocallyIntegrableOn u (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hu_mass_int : ∀ (R : ℝ) (hR : 0 < R), IntegrableOn (fun t ↦ (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
        ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
        (sub_le_self a zero_le_two))).trans hκ)) R γ hR) a t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ (R : ℝ) (hR : 0 < R), ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ
        (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
          (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
          (sub_le_self a zero_le_two))).trans hκ)) R γ hR (x, t)) volume) :
    ∃ C > 0, ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| * |iteratedDeriv k (fun s ↦
        scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
          ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
          (sub_le_self a zero_le_two))).trans hκ)) R γ hR (pt.1, s)) pt.2|)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| * |iteratedDeriv k (fun s ↦
        scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
          ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
          (sub_le_self a zero_le_two))).trans hκ)) R γ hR (pt.1, s)) pt.2| ≤
        C * R ^ ((N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) *
          (∫ t in Set.Ioo (R ^ γ) (2 * R ^ γ), (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ
            (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
              (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
              (sub_le_self a zero_le_two))).trans hκ)) R γ hR) a t) ^ 2) ^ (1 / a) := by
  let ς : ℝ := a / (a - 2)
  have hς : 1 < ς := by dsimp [ς]; rw [one_lt_div (by linarith)]; linarith
  have hk_cast : (k : ℝ) * ς ≤ κ :=
    (mul_le_mul_of_nonneg_right (le_max_right (2 * (m : ℝ)) k) (by positivity)).trans hκ
  have hk_lt_κ : k < κ := by
    have hk1 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    exact_mod_cast lt_of_lt_of_le (lt_mul_of_one_lt_right hk1 hς) hk_cast
  have hκ1 : 1 ≤ κ := by omega
  obtain ⟨C₁, hC₁, hcap⟩ := exists_integral_rpow_mul_iteratedDeriv_le hN hk hς (γ := γ)
    (by rw [hγ]; positivity) hk_cast hϱ
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hu_loc.mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  refine ⟨C₁ ^ ((a - 2) / a), Real.rpow_pos_of_pos hC₁ _, fun R hR ↦ ?_⟩
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 R γ hR
  let D : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦ iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2
  let S : Set (EuclideanSpace ℝ (Fin N) × ℝ) := Set.univ ×ˢ Set.Ioo (R ^ γ) (2 * R ^ γ)
  have hD_supp : ∀ᵐ pt ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      pt ∉ S → D pt = 0 := by
    have h_ne : ∀ᵐ t : ℝ, t ≠ R ^ γ ∧ t ≠ 2 * R ^ γ :=
      (by rw [ae_iff]; simp : ∀ᵐ t : ℝ, t ≠ R ^ γ).and (by rw [ae_iff]; simp)
    rw [prod_restrict_univ_Ioi]
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioi), Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_mono Measure.restrict_le_self h_ne)] with pt hpt_pos hpt_ne hnotS
    refine iteratedDeriv_scaledSpaceTimeTest_eq_zero_of_not_mem hk ϱ hϱ κ hκ1 R γ hR hpt_pos.le ?_
    rintro ⟨_, h1, h2⟩
    exact hnotS ⟨mem_univ _, lt_of_le_of_ne h1 hpt_ne.1.symm, lt_of_le_of_ne h2 hpt_ne.2⟩
  obtain ⟨hmass_int, hH_prod⟩ :=
    integrableOn_rpow_half_prod_Ioo hκ1 hR hϱ hu_meas (hu_mass_int R hR) (hu_slice_int R hR)
  have hH_S := hH_prod.mono_set (prod_mono Subset.rfl fun (t : ℝ)
    (ht : t ∈ Set.Ioo (R ^ γ) (2 * R ^ γ)) ↦ ⟨lt_trans (Real.rpow_pos_of_pos hR γ) ht.1, ht.2⟩)
  have hholder := holder_univ_Ioi_of_factor ha (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR)
    (continuous_iteratedDeriv_scaledSpaceTimeTest hκ1 hϱ hR).aestronglyMeasurable
    (fun pt _ h0 ↦ iteratedDeriv_scaledSpaceTimeTest_eq_zero_of_eq_zero hk_lt_κ hκ1 hϱ hR h0)
    (MeasurableSet.univ.prod measurableSet_Ioo)
    (prod_mono Subset.rfl fun t ht ↦ lt_trans (Real.rpow_pos_of_pos hR γ) ht.1)
    hD_supp hu_meas hH_S (hcap R hR).1; refine ⟨hholder.1, ?_⟩
  have hIoo_sub : Set.Ioo (R ^ γ) (2 * R ^ γ) ⊆ Set.Ioo 0 (2 * R ^ γ) := fun t ht ↦
    ⟨lt_trans (Real.rpow_pos_of_pos hR γ) ht.1, ht.2⟩
  have h_t_cs := integral_Ioo_sq_holder_rpow (a := a)
    (le_mul_of_one_le_left (Real.rpow_pos_of_pos hR γ).le one_le_two) (by linarith)
    (fun t ↦ localizedMass_nonneg u (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR) a t)
    (hmass_int.mono_set hIoo_sub) ((hu_mass_int R hR).mono_set hIoo_sub)
  rw [show 2 * R ^ γ - R ^ γ = R ^ γ by ring, ← Real.rpow_mul hR.le,
    show γ * (1 / a) = γ / a by ring] at h_t_cs
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcap2 := (hcap R hR).2
  rw [show (k : ℝ) * γ = 2 * m by rw [hγ]; field_simp] at hcap2
  have h1 := hholder.2
  rw [Measure.volume_eq_prod, setIntegral_prod_swap_eq hH_S] at h1
  simp_rw [setIntegral_univ, ← localizedMass_def] at h1
  refine h1.trans ((holder_rhs_combine_rpow hk hR ha hγ hC₁.le zero_le_one (setIntegral_nonneg
    measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (setIntegral_nonneg (MeasurableSet.univ.prod
    measurableSet_Ioi) fun pt _ ↦ mul_nonneg (Real.rpow_nonneg (scaledSpaceTimeTest_nonneg ϱ hϱ κ
    hκ1 R γ hR pt) _) (Real.rpow_nonneg (abs_nonneg _) _)) (by rw [one_mul]; exact h_t_cs)
    hcap2).trans_eq (by ring))

/-- Hölder RHS capacity bound for iterated spatial Laplacians: for `1 ≤ N, m, k`, `2 < a`,
`γ = 2m / k`, `(max (2m) k) * (a / (a - 2)) ≤ κ`, there exists `C > 0` independent of `R > 0` such
that `|u| * |Δ^m φ_R|` is integrable on `ℝ^N × (0, ∞)` and its integral is at most
`C * R^(N - 2m(1 - 1/k) - (2N + 2m/k)/a) *`
`(∫_0^{2R^γ} (∫_{B_{2R}\B_R} |u|^{a/2} φ_R dx)^2 dt)^{1/a}`.
-/
theorem exists_integral_abs_mul_iteratedLaplacian_le {N m k κ : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hk : 1 ≤ k) {a γ : ℝ} (ha : 2 < a) (hγ : γ = (2 * m : ℝ) / k)
    (hκ : (max (2 * m) k : ℝ) * (a / (a - 2)) ≤ κ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_loc : LocallyIntegrableOn u (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hu_mass_int : ∀ (R : ℝ) (hR : 0 < R), IntegrableOn (fun t ↦ (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
        ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
        (sub_le_self a zero_le_two))).trans hκ)) R γ hR) a t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ (R : ℝ) (hR : 0 < R), ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ
        (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
          (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
          (sub_le_self a zero_le_two))).trans hκ)) R γ hR (x, t)) volume) :
    ∃ C > 0, ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
        |InnerProductSpace.iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
          (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
            (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
            (sub_le_self a zero_le_two))).trans hκ)) R γ hR (y, pt.2)) pt.1|)
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        |InnerProductSpace.iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
          (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
            (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
            (sub_le_self a zero_le_two))).trans hκ)) R γ hR (y, pt.2)) pt.1| ≤
        C * R ^ ((N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) *
          (∫ t in Set.Ioo 0 (2 * R ^ γ),
            (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R,
              |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp
                ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
                  (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
                  (sub_le_self a zero_le_two))).trans hκ)) R γ hR (x, t)) ^ 2) ^ (1 / a) := by
  let ς : ℝ := a / (a - 2)
  have hς : 1 < ς := by dsimp [ς]; rw [one_lt_div (by linarith)]; linarith
  have hm_cast : (2 * m : ℝ) * ς ≤ κ :=
    (mul_le_mul_of_nonneg_right (le_max_left (2 * (m : ℝ)) k) (by positivity)).trans hκ
  have hm_lt_κ : 2 * m < κ := by
    have hm1 : (0 : ℝ) < 2 * m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    exact_mod_cast lt_of_lt_of_le (lt_mul_of_one_lt_right hm1 hς) hm_cast
  have hκ1 : 1 ≤ κ := by omega
  obtain ⟨C₂, hC₂, hcap⟩ := exists_integral_rpow_mul_iteratedLaplacian_le hN hm hς (γ := γ)
    (by rw [hγ]; positivity) hm_cast hϱ
  have hu_meas : AEStronglyMeasurable u
      ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :=
    (hu_loc.mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  refine ⟨C₂ ^ ((a - 2) / a) * (2 : ℝ) ^ (1 / a),
    mul_pos (Real.rpow_pos_of_pos hC₂ _) (Real.rpow_pos_of_pos zero_lt_two _), fun R hR ↦ ?_⟩
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 R γ hR
  let L : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun pt ↦
    InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1
  let A : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 (2 * R) \ ball 0 R
  let S : Set (EuclideanSpace ℝ (Fin N) × ℝ) := A ×ˢ Set.Ioo 0 (2 * R ^ γ)
  have hA_meas : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hL_supp : ∀ᵐ pt ∂((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ))),
      pt ∉ S → L pt = 0 := by
    have h_ne : ∀ᵐ t : ℝ, t ≠ 2 * R ^ γ := by rw [ae_iff]; simp
    rw [prod_restrict_univ_Ioi]
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioi), Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (ae_mono Measure.restrict_le_self h_ne)] with pt hpt_pos hpt_ne hnotS
    refine iteratedLaplacian_scaledSpaceTimeTest_eq_zero_of_not_mem hm ϱ hϱ κ hκ1 R γ hR ?_
    rintro ⟨hx1, hx2, ht⟩; apply hnotS
    refine ⟨⟨mem_closedBall_zero_iff.mpr hx2, by simpa [mem_ball_zero_iff, not_lt] using hx1⟩,
      hpt_pos, ?_⟩; rw [abs_of_pos hpt_pos] at ht; exact lt_of_le_of_ne ht hpt_ne
  obtain ⟨_, hH_prod⟩ :=
    integrableOn_rpow_half_prod_Ioo hκ1 hR hϱ hu_meas (hu_mass_int R hR) (hu_slice_int R hR)
  have hH_S := hH_prod.mono_set (prod_mono (subset_univ A) Subset.rfl)
  have hholder := holder_univ_Ioi_of_factor ha (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR)
    (continuous_iteratedLaplacian_scaledSpaceTimeTest hκ1 hϱ hR).aestronglyMeasurable
    (fun pt _ h0 ↦ iteratedLaplacian_scaledSpaceTimeTest_eq_zero_of_eq_zero hm_lt_κ hκ1 hϱ hR h0)
    (hA_meas.prod measurableSet_Ioo) (prod_mono (subset_univ _) Ioo_subset_Ioi_self)
    hL_supp hu_meas hH_S (hcap R hR).1; refine ⟨hholder.1, ?_⟩
  let ψ : ℝ → ℝ := fun t ↦ ∫ x in A, |u (x, t)| ^ (a / 2) * φ (x, t)
  have hψ_nn : ∀ t, 0 ≤ ψ t := fun t ↦ setIntegral_nonneg hA_meas fun x _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR (x, t))
  have hψ_sq_int := (integrableOn_annulus_sq_le_localizedMass hκ1 hR hϱ hu_meas hA_meas
    (hu_mass_int R hR) (hu_slice_int R hR)).1
  have hψ_int : IntegrableOn ψ (Set.Ioo 0 (2 * R ^ γ)) volume := by
    have hH_swap : Integrable (fun pt : ℝ × EuclideanSpace ℝ (Fin N) ↦
        |u pt.swap| ^ (a / 2) * φ pt.swap)
        ((volume.restrict (Set.Ioo 0 (2 * R ^ γ))).prod (volume.restrict A)) := by
      rw [Measure.prod_restrict]; exact hH_S.swap
    exact (hH_swap.integral_prod_left : IntegrableOn (fun t ↦
      ∫ x in A, |u (x, t)| ^ (a / 2) * φ (x, t)) (Set.Ioo 0 (2 * R ^ γ)) volume)
  have h_t_cs := integral_Ioo_sq_holder_rpow (a := a)
    (mul_pos zero_lt_two (Real.rpow_pos_of_pos hR γ)).le (by linarith) hψ_nn hψ_int hψ_sq_int
  rw [sub_zero, Real.mul_rpow zero_le_two (Real.rpow_nonneg hR.le γ),
    ← Real.rpow_mul hR.le, show γ * (1 / a) = γ / a by ring] at h_t_cs
  have h1 := hholder.2
  rw [Measure.volume_eq_prod, setIntegral_prod_swap_eq hH_S] at h1
  refine h1.trans (holder_rhs_combine_rpow hk hR ha hγ hC₂.le (Real.rpow_nonneg zero_le_two _)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (setIntegral_nonneg
    (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦ mul_nonneg (Real.rpow_nonneg
    (scaledSpaceTimeTest_nonneg ϱ hϱ κ hκ1 R γ hR pt) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (by dsimp only [ψ, A, φ] at h_t_cs ⊢; exact h_t_cs) (hcap R hR).2)

/-- Combined RHS capacity bound: bounds `∫ |u| (|∂_t^k φ_R| + |Δ^m φ_R|)` on `ℝ^N × (0, ∞)` in
terms of `(∫_0^{2 R^γ} (localizedMass u φ_R a t)^2 dt)^{1/a}`. -/
theorem exists_integral_rhs_le_localizedMass {N m k κ : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hk : 1 ≤ k) {a γ : ℝ} (ha : 2 < a) (hγ : γ = (2 * m : ℝ) / k)
    (hκ : (max (2 * m) k : ℝ) * (a / (a - 2)) ≤ κ) {ϱ : ℝ → ℝ} (hϱ : IsStandardRadialCutoff ϱ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_loc : LocallyIntegrableOn u (Set.univ ×ˢ Set.Ici (0 : ℝ)) (volume.prod volume))
    (hu_mass_int : ∀ (R : ℝ) (hR : 0 < R), IntegrableOn (fun t ↦ (localizedMass u
      (scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
        ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
        (sub_le_self a zero_le_two))).trans hκ)) R γ hR) a t) ^ 2)
      (Set.Ioo 0 (2 * R ^ γ)) volume)
    (hu_slice_int : ∀ (R : ℝ) (hR : 0 < R), ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Integrable (fun x ↦ |u (x, t)| ^ (a / 2) * scaledSpaceTimeTest ϱ hϱ κ
        (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
          (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
          (sub_le_self a zero_le_two))).trans hκ)) R γ hR (x, t)) volume) :
    ∃ C > 0, ∀ (R : ℝ) (hR : 0 < R),
      IntegrableOn (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦ |u pt| *
        (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp
          ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _))
            ((one_le_div (sub_pos.mpr ha)).mpr (sub_le_self a zero_le_two))).trans hκ))
          R γ hR (pt.1, s)) pt.2| +
         |InnerProductSpace.iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
           (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
             (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
             (sub_le_self a zero_le_two))).trans hκ)) R γ hR (y, pt.2)) pt.1|))
        (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) ∧
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| *
        (|iteratedDeriv k (fun s ↦ scaledSpaceTimeTest ϱ hϱ κ (Nat.one_le_cast.mp
          ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _))
            ((one_le_div (sub_pos.mpr ha)).mpr (sub_le_self a zero_le_two))).trans hκ))
          R γ hR (pt.1, s)) pt.2| +
         |InnerProductSpace.iteratedLaplacian m (fun y ↦ scaledSpaceTimeTest ϱ hϱ κ
           (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
             (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
             (sub_le_self a zero_le_two))).trans hκ)) R γ hR (y, pt.2)) pt.1|) ≤
        C * R ^ ((N : ℝ) - 2 * m * (1 - 1 / (k : ℝ)) - (2 * N + 2 * m / (k : ℝ)) / a) *
          (∫ t in Set.Ioo 0 (2 * R ^ γ), (localizedMass u (scaledSpaceTimeTest ϱ hϱ κ
            (Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le ((Nat.one_le_cast.mpr hk).trans
              (le_max_right _ _)) ((one_le_div (sub_pos.mpr ha)).mpr
              (sub_le_self a zero_le_two))).trans hκ)) R γ hR) a t) ^ 2) ^ (1 / a) := by
  obtain ⟨C₁, hC₁, h_dt⟩ := exists_integral_abs_mul_iteratedDeriv_le hN hm hk ha hγ hκ hϱ
    hu_loc hu_mass_int hu_slice_int
  obtain ⟨C₂, hC₂, h_lap⟩ := exists_integral_abs_mul_iteratedLaplacian_le hN hm hk ha hγ hκ hϱ
    hu_loc hu_mass_int hu_slice_int
  have hκ1 : 1 ≤ κ := Nat.one_le_cast.mp ((one_le_mul_of_one_le_of_one_le
    ((Nat.one_le_cast.mpr hk).trans (le_max_right _ _))
    ((one_le_div (sub_pos.mpr ha)).mpr (sub_le_self a zero_le_two))).trans hκ)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun R hR ↦ ?_⟩
  obtain ⟨h1_int, h1_le⟩ := h_dt R hR; obtain ⟨h2_int, h2_le⟩ := h_lap R hR
  let φ := scaledSpaceTimeTest (N := N) ϱ hϱ κ hκ1 R γ hR
  refine ⟨(h1_int.add h2_int).congr_fun (fun pt _ ↦ by simp only [Pi.add_apply]; ring)
    (MeasurableSet.univ.prod measurableSet_Ioi), ?_⟩
  have hsplit : ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
      |u pt| * (|iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2| +
        |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1|) =
      (∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ), |u pt| * |iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2|) +
      ∫ pt in Set.univ ×ˢ Set.Ioi (0 : ℝ),
        |u pt| * |InnerProductSpace.iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1| := by
    dsimp only [φ]; rw [Measure.volume_eq_prod, ← integral_add h1_int h2_int]
    exact setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun _ _ ↦ by ring
  have h_le1 := setIntegral_mono_set (hu_mass_int R hR) (Filter.Eventually.of_forall fun _ ↦
    sq_nonneg _) (show Set.Ioo (R ^ γ) (2 * R ^ γ) ⊆ Set.Ioo 0 (2 * R ^ γ) from
      fun _ ht ↦ ⟨lt_trans (Real.rpow_pos_of_pos hR γ) ht.1, ht.2⟩).eventuallySubset
  have hu_meas : AEStronglyMeasurable u ((volume.prod volume).restrict (Set.univ ×ˢ Set.Ioi 0)) :=
    (hu_loc.mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)).aestronglyMeasurable
  have h_le2 := (integrableOn_annulus_sq_le_localizedMass hκ1 hR hϱ hu_meas
    (A := closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R)
    (measurableSet_closedBall.diff measurableSet_ball) (hu_mass_int R hR) (hu_slice_int R hR)).2
  have hnn : 0 ≤ ∫ t in Set.Ioo (R ^ γ) (2 * R ^ γ), (localizedMass u φ a t) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ t in Set.Ioo 0 (2 * R ^ γ), (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin N))
      (2 * R) \ ball 0 R, |u (x, t)| ^ (a / 2) * φ (x, t)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  rw [hsplit]
  refine (add_le_add h1_le h2_le).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn h_le1 (by positivity))
      (mul_nonneg hC₁.le (Real.rpow_pos_of_pos hR _).le))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn2 h_le2 (by positivity))
      (mul_nonneg hC₂.le (Real.rpow_pos_of_pos hR _).le))).trans_eq (by ring))

end HolderRHS

end Papers.arxiv_2203_10911

end
