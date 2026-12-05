module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Radial ODE Profile Existence on `[1, ∞)`

Constructs the global radial ODE profile `W(r, α)` solving `W'(r) = (g(W(r)) - W(r)) / r` on
`[1, ∞)` with `W(1) = α ≥ γ₀` via separable primitives on `(γ₀, c_*)` and `(c_*, ∞)`
(Lemma 2.3 of `arXiv:2206.09095`).

## Main declarations

- `Papers.arxiv_2206_09095.IsRadialProfileGenerator`: structural properties of the implicit
  eigenvalue curve `g : (γ₀, ∞) → ℝ` (`\eqref{f-g}`–`\eqref{j1}`).
- `Papers.arxiv_2206_09095.leftPrimitive` and
  `Papers.arxiv_2206_09095.rightPrimitive`: separable primitives `∫ (g(w) - w)⁻¹ dw` on
  `[γ₀, c_*)` and `∫ (w - g(w))⁻¹ dw` on `(c_*, ∞)`.
- `Papers.arxiv_2206_09095.radialOdeProfile`: explicit separable-integral radial ODE profile
  `W(r, α)`.
- `Papers.arxiv_2206_09095.isRadialOdeSol_radialOdeProfile`: global existence on `[1, ∞)`
  (Lemma 2.3).

## Source correspondence

- `main.tex`: Lemma 2.3 (`\label{lemW}`, lines 198–216),
  equations `\eqref{W}` and `\eqref{Wboun}`.
-/

public section

namespace Papers.arxiv_2206_09095

open Filter
open scoped Topology

/-- Structural properties of the implicit eigenvalue curve `g` on `(γ₀, ∞)` established in
Lemma 2.1 and Lemma 2.2 (`\eqref{f-g}`–`\eqref{j1}`). -/
@[expose] def IsRadialProfileGenerator (n : ℕ) (g : ℝ → ℝ) (γ₀ cStar : ℝ) : Prop :=
  0 ≤ γ₀ ∧
  γ₀ < cStar ∧
  ContDiffOn ℝ 2 g (Set.Ioi γ₀) ∧
  g cStar = cStar ∧
  (∀ γ > γ₀, deriv g γ < 0) ∧
  deriv g cStar = 1 - (n : ℝ) ∧
  ConvexOn ℝ (Set.Ioi γ₀) g ∧
  (∀ γ > γ₀, (1 - (n : ℝ)) * γ < g γ) ∧
  Tendsto g (𝓝[>] γ₀) atTop

/-- Definitional unfolding of `IsRadialProfileGenerator`. -/
theorem isRadialProfileGenerator_def (n : ℕ) (g : ℝ → ℝ) (γ₀ cStar : ℝ) :
    IsRadialProfileGenerator n g γ₀ cStar =
      (0 ≤ γ₀ ∧
      γ₀ < cStar ∧
      ContDiffOn ℝ 2 g (Set.Ioi γ₀) ∧
      g cStar = cStar ∧
      (∀ γ > γ₀, deriv g γ < 0) ∧
      deriv g cStar = 1 - (n : ℝ) ∧
      ConvexOn ℝ (Set.Ioi γ₀) g ∧
      (∀ γ > γ₀, (1 - (n : ℝ)) * γ < g γ) ∧
      Tendsto g (𝓝[>] γ₀) atTop) := rfl

section Helpers

private lemma two_le_of_generator {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : 2 ≤ n := by
  rcases hg with ⟨_, hγc, _, _, hderiv_neg, hderiv_c, _, _, _⟩
  have h1 : deriv g cStar < 0 := hderiv_neg cStar hγc
  rw [hderiv_c] at h1
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast hn1

private lemma continuousOn_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : ContinuousOn g (Set.Ioi γ₀) :=
  hg.2.2.1.continuousOn

private lemma differentiableOn_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : DifferentiableOn ℝ g (Set.Ioi γ₀) :=
  hg.2.2.1.differentiableOn (by norm_num)

private lemma strictAntiOn_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : StrictAntiOn g (Set.Ioi γ₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi γ₀) (continuousOn_g hg) ?_
  rw [interior_Ioi]
  exact hg.2.2.2.2.1

private lemma g_sub_id_pos {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioo γ₀ cStar) :
    0 < g w - w := by
  have hc : cStar ∈ Set.Ioi γ₀ := hg.2.1
  have hgt : g cStar < g w := strictAntiOn_g hg hw.1 hc hw.2
  rw [hg.2.2.2.1] at hgt
  linarith [hw.2]

private lemma id_sub_g_pos {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioi cStar) :
    0 < w - g w := by
  have hc : cStar ∈ Set.Ioi γ₀ := hg.2.1
  have hlt : g w < g cStar := strictAntiOn_g hg hc (lt_trans hg.2.1 hw) hw
  rw [hg.2.2.2.1] at hlt
  linarith [show cStar < w from hw]

private lemma monotoneOn_deriv_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) : MonotoneOn (deriv g) (Set.Ioi γ₀) :=
  hg.2.2.2.2.2.2.1.monotoneOn_deriv fun _ hx ↦
    (differentiableOn_g hg).differentiableAt (Ioi_mem_nhds hx)

private lemma id_sub_g_lt_n_mul_id {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : w ∈ Set.Ioi cStar) :
    w - g w < (n : ℝ) * w := by
  have h1 := hg.2.2.2.2.2.2.2.1 w (lt_trans hg.2.1 hw)
  linarith

private lemma exists_delta_g_sub_id_ge_one {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ∃ δ > 0, γ₀ + δ < cStar ∧ ∀ w ∈ Set.Ioo γ₀ (γ₀ + δ), 1 ≤ g w - w := by
  have htend := hg.2.2.2.2.2.2.2.2
  have hev : ∀ᶠ w in 𝓝[>] γ₀, cStar + 1 ≤ g w :=
    htend.eventually (eventually_ge_atTop (cStar + 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀, hball⟩ := hev
  have hpos : 0 < min (δ₀ / 2) ((cStar - γ₀) / 2) :=
    lt_min (by positivity) (half_pos (sub_pos.mpr hg.2.1))
  refine ⟨min (δ₀ / 2) ((cStar - γ₀) / 2), hpos, ?_, ?_⟩
  · have : min (δ₀ / 2) ((cStar - γ₀) / 2) ≤ (cStar - γ₀) / 2 := min_le_right _ _
    linarith [hg.2.1]
  · intro w hw
    have hdist : dist w γ₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw.1)]
      have : min (δ₀ / 2) ((cStar - γ₀) / 2) ≤ δ₀ / 2 := min_le_left _ _
      linarith [hw.2]
    have hgw := hball hdist hw.1
    have hwc : w < cStar := by
      have : min (δ₀ / 2) ((cStar - γ₀) / 2) ≤ (cStar - γ₀) / 2 := min_le_right _ _
      linarith [hw.2, hg.2.1]
    linarith

private lemma continuousAt_deriv_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {w : ℝ} (hw : γ₀ < w) :
    ContinuousAt (deriv g) w := by
  have h1 : ContDiffOn ℝ 1 (deriv g) (Set.Ioi γ₀) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hg.2.2.1).2.2
  exact h1.continuousOn.continuousAt (Ioi_mem_nhds hw)

private lemma exists_delta_deriv_g_ge_neg_n {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ∃ δ > 0, γ₀ < cStar - δ ∧ ∀ w ∈ Set.Icc (cStar - δ) (cStar + δ), -(n : ℝ) ≤ deriv g w := by
  have hcont : ContinuousAt (deriv g) cStar := continuousAt_deriv_g hg hg.2.1
  have hlt : -(n : ℝ) < deriv g cStar := by linarith [hg.2.2.2.2.2.1]
  have hev : ∀ᶠ w in nhds cStar, -(n : ℝ) ≤ deriv g w :=
    (hcont.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀, hball⟩ := hev
  have hpos : 0 < min (δ₀ / 2) ((cStar - γ₀) / 2) :=
    lt_min (by positivity) (half_pos (sub_pos.mpr hg.2.1))
  refine ⟨min (δ₀ / 2) ((cStar - γ₀) / 2), hpos, ?_, ?_⟩
  · have : min (δ₀ / 2) ((cStar - γ₀) / 2) ≤ (cStar - γ₀) / 2 := min_le_right _ _
    linarith [hg.2.1]
  · intro w hw
    apply hball
    rw [Real.dist_eq, abs_lt]
    have hle : min (δ₀ / 2) ((cStar - γ₀) / 2) ≤ δ₀ / 2 := min_le_left _ _
    constructor <;> linarith [hw.1, hw.2]

end Helpers

/-- Left separable primitive `F_-(γ) = ∫_{γ₀}^γ (g(w) - w)⁻¹ dw` on `[γ₀, c_*)`. -/
noncomputable def leftPrimitive (g : ℝ → ℝ) (γ₀ γ : ℝ) : ℝ :=
  ∫ w in γ₀..γ, (g w - w)⁻¹

/-- Right separable primitive `F_+(γ) = ∫_{c_*+1}^γ (w - g(w))⁻¹ dw` on `(c_*, ∞)`. -/
noncomputable def rightPrimitive (g : ℝ → ℝ) (cStar γ : ℝ) : ℝ :=
  ∫ w in (cStar + 1)..γ, (w - g w)⁻¹

/-- `leftPrimitive g γ₀ γ₀ = 0`. -/
@[simp]
theorem leftPrimitive_self (g : ℝ → ℝ) (γ₀ : ℝ) : leftPrimitive g γ₀ γ₀ = 0 :=
  intervalIntegral.integral_same

section Primitives

private lemma integrableOn_inv_g_sub_id {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {b : ℝ} (hb : b < cStar) :
    MeasureTheory.IntegrableOn (fun w ↦ (g w - w)⁻¹) (Set.Ioc γ₀ b) := by
  by_cases hγb : b ≤ γ₀
  · rw [Set.Ioc_eq_empty_of_le hγb]
    exact MeasureTheory.integrableOn_empty
  · push Not at hγb
    obtain ⟨δ, hδ, _, hge1⟩ := exists_delta_g_sub_id_ge_one hg
    let δ' := min (δ / 2) ((b - γ₀) / 2)
    have hδ' : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hγb))
    have hδ'b : γ₀ + δ' < b := by
      have : δ' ≤ (b - γ₀) / 2 := min_le_right _ _
      linarith
    have hcont1 : ContinuousOn (fun w ↦ (g w - w)⁻¹) (Set.Ioc γ₀ (γ₀ + δ')) := by
      intro w hw
      have hw' : w ∈ Set.Ioo γ₀ cStar := ⟨hw.1, lt_trans (lt_of_le_of_lt hw.2 hδ'b) hb⟩
      exact (((continuousOn_g hg).continuousAt (Ioi_mem_nhds hw'.1)).sub
        continuousAt_id).inv₀ (g_sub_id_pos hg hw').ne' |>.continuousWithinAt
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun w ↦ (g w - w)⁻¹)
        (MeasureTheory.volume.restrict (Set.Ioc γ₀ (γ₀ + δ'))) :=
      hcont1.aestronglyMeasurable measurableSet_Ioc
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc γ₀ (γ₀ + δ')) :=
      MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioc])
    have hbdd : MeasureTheory.IntegrableOn (fun w ↦ (g w - w)⁻¹) (Set.Ioc γ₀ (γ₀ + δ')) := by
      refine hconst.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with w hw
      have hδ'_lt : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hw_le : w ≤ γ₀ + δ' := hw.2
      have hw_lt : w < γ₀ + δ := by linarith [hw_le, hδ'_lt]
      have hw' : w ∈ Set.Ioo γ₀ (γ₀ + δ) := ⟨hw.1, hw_lt⟩
      have hpos : 0 < g w - w := g_sub_id_pos hg ⟨hw.1, lt_trans (lt_of_le_of_lt hw.2 hδ'b) hb⟩
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ (hge1 w hw')
    have hcont2 : ContinuousOn (fun w ↦ (g w - w)⁻¹) (Set.Icc (γ₀ + δ') b) := by
      intro w hw
      have hw' : w ∈ Set.Ioo γ₀ cStar := ⟨by linarith [hw.1], lt_of_le_of_lt hw.2 hb⟩
      exact (((continuousOn_g hg).continuousAt (Ioi_mem_nhds hw'.1)).sub
        continuousAt_id).inv₀ (g_sub_id_pos hg hw').ne' |>.continuousWithinAt
    have hint2 : MeasureTheory.IntegrableOn (fun w ↦ (g w - w)⁻¹) (Set.Ioc (γ₀ + δ') b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ'b.le).mp
        (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hδ'b.le]))
    have hunion : Set.Ioc γ₀ b = Set.Ioc γ₀ (γ₀ + δ') ∪ Set.Ioc (γ₀ + δ') b :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hδ'b.le).symm
    rw [hunion]
    exact hbdd.union hint2

private lemma intervalIntegrable_inv_g_sub_id {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {γ : ℝ} (hγ : γ ∈ Set.Ico γ₀ cStar) :
    IntervalIntegrable (fun w ↦ (g w - w)⁻¹) MeasureTheory.volume γ₀ γ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.1).mpr (integrableOn_inv_g_sub_id hg hγ.2)

/-- Continuity of `leftPrimitive g γ₀` on `[γ₀, c_*)`. -/
theorem continuousOn_leftPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ContinuousOn (leftPrimitive g γ₀) (Set.Ico γ₀ cStar) := by
  intro γ hγ
  let b := (γ + cStar) / 2
  have hb_eq : b = (γ + cStar) / 2 := rfl
  have hγb : γ < b := by linarith [hb_eq, hγ.1, hγ.2]
  have hbc : b < cStar := by linarith [hb_eq, hγ.1, hγ.2]
  have hint_icc : MeasureTheory.IntegrableOn (fun w ↦ (g w - w)⁻¹) (Set.Icc γ₀ b) :=
    (integrableOn_inv_g_sub_id hg hbc).congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
  have hcont := intervalIntegral.continuousOn_primitive hint_icc
  have hsub : Set.Ico γ₀ b ⊆ Set.Icc γ₀ b := Set.Ico_subset_Icc_self
  have hmem : Set.Ico γ₀ b ∈ nhdsWithin γ (Set.Ico γ₀ cStar) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio b, isOpen_Iio, hγb, fun x hx ↦ ⟨hx.2.1, hx.1⟩⟩
  have hcw : ContinuousWithinAt (leftPrimitive g γ₀) (Set.Ico γ₀ b) γ :=
    ((hcont γ ⟨hγ.1, hγb.le⟩).mono hsub).congr
      (fun x hx ↦ intervalIntegral.integral_of_le hx.1)
      (intervalIntegral.integral_of_le hγ.1)
  exact hcw.mono_of_mem_nhdsWithin hmem

/-- Derivative `F_-'(γ) = (g(γ) - γ)⁻¹` on `(γ₀, c_*)`. -/
theorem hasDerivAt_leftPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {γ : ℝ} (hγ : γ ∈ Set.Ioo γ₀ cStar) :
    HasDerivAt (leftPrimitive g γ₀) ((g γ - γ)⁻¹) γ := by
  have hcontOn : ContinuousOn (fun w ↦ (g w - w)⁻¹) (Set.Ioo γ₀ cStar) := fun w hw ↦
    (((continuousOn_g hg).continuousAt (Ioi_mem_nhds hw.1)).sub continuousAt_id).inv₀
      (g_sub_id_pos hg hw).ne' |>.continuousWithinAt
  have hcont : ContinuousAt (fun w ↦ (g w - w)⁻¹) γ :=
    hcontOn.continuousAt (isOpen_Ioo.mem_nhds hγ)
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_inv_g_sub_id hg ⟨hγ.1.le, hγ.2⟩)
    (hcontOn.stronglyMeasurableAtFilter isOpen_Ioo γ hγ) hcont

/-- Strict monotonicity of `leftPrimitive g γ₀` on `[γ₀, c_*)`. -/
theorem strictMonoOn_leftPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    StrictMonoOn (leftPrimitive g γ₀) (Set.Ico γ₀ cStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico γ₀ cStar) (continuousOn_leftPrimitive hg) ?_
  rw [interior_Ico]
  intro γ hγ
  rw [(hasDerivAt_leftPrimitive hg hγ).deriv]
  exact inv_pos.mpr (g_sub_id_pos hg hγ)

/-- Blow-up `lim_{γ → c_*⁻} F_-(γ) = +∞`. -/
theorem tendsto_leftPrimitive_nhdsLT_cStar {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    Tendsto (leftPrimitive g γ₀) (𝓝[<] cStar) atTop := by
  obtain ⟨δ, hδ, hγδ, hderiv_ge⟩ := exists_delta_deriv_g_ge_neg_n hg
  let a := cStar - δ
  have ha_mem : a ∈ Set.Ioo γ₀ cStar := ⟨hγδ, by linarith⟩
  have hbound : ∀ w ∈ Set.Ioo a cStar, ((n + 1 : ℝ) * (cStar - w))⁻¹ ≤ (g w - w)⁻¹ := by
    intro w hw
    have hdiff : ∀ x ∈ Set.Icc w cStar, HasDerivAt g (deriv g x) x := fun x hx ↦
      ((differentiableOn_g hg).differentiableAt
        (Ioi_mem_nhds (lt_of_lt_of_le (lt_trans ha_mem.1 hw.1) hx.1))).hasDerivAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hw.2
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
    have hξ_ge : -(n : ℝ) ≤ deriv g ξ :=
      hderiv_ge ξ ⟨le_trans hw.1.le hξ.1.le, le_trans hξ.2.le (by linarith)⟩
    have hcw : 0 < cStar - w := sub_pos.mpr hw.2
    have h1 : g cStar - g w = deriv g ξ * (cStar - w) := (div_eq_iff hcw.ne').mp hslope.symm
    rw [hg.2.2.2.1] at h1
    have h2 : -(n : ℝ) * (cStar - w) ≤ deriv g ξ * (cStar - w) :=
      mul_le_mul_of_nonneg_right hξ_ge hcw.le
    have hpos : 0 < g w - w := g_sub_id_pos hg ⟨lt_trans ha_mem.1 hw.1, hw.2⟩
    exact inv_anti₀ hpos (by linarith)
  have hlog : Tendsto
      (fun γ ↦ leftPrimitive g γ₀ a + ((n : ℝ) + 1)⁻¹ * (Real.log δ - Real.log (cStar - γ)))
      (𝓝[<] cStar) atTop := by
    have hsub : Tendsto (fun γ : ℝ ↦ cStar - γ) (𝓝[<] cStar) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hlim : Tendsto (fun γ : ℝ ↦ cStar - γ) (𝓝 cStar) (𝓝 (cStar - cStar)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact sub_pos.mpr hγ
    have hneg_log : Tendsto (fun γ ↦ Real.log δ - Real.log (cStar - γ)) (𝓝[<] cStar) atTop := by
      have hsub_eq : (fun γ : ℝ ↦ Real.log δ - Real.log (cStar - γ)) =
          fun γ ↦ Real.log δ + (-Real.log (cStar - γ)) := by ext γ; ring
      rw [hsub_eq]
      exact tendsto_atTop_add_const_left (𝓝[<] cStar) (Real.log δ)
        (Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub))
    exact tendsto_atTop_add_const_left (𝓝[<] cStar) (leftPrimitive g γ₀ a)
      (hneg_log.const_mul_atTop (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity))
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT ha_mem.2] with γ hγ
  have hsub_uicc : Set.uIcc a γ ⊆ Set.uIcc γ₀ γ := by
    rw [Set.uIcc_of_le hγ.1.le, Set.uIcc_of_le (le_trans ha_mem.1.le hγ.1.le)]
    exact Set.Icc_subset_Icc_left ha_mem.1.le
  have hsplit : leftPrimitive g γ₀ γ = leftPrimitive g γ₀ a + ∫ w in a..γ, (g w - w)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_g_sub_id hg ⟨ha_mem.1.le, ha_mem.2⟩)
      ((intervalIntegrable_inv_g_sub_id hg ⟨le_trans ha_mem.1.le hγ.1.le, hγ.2⟩).mono_set
        hsub_uicc)).symm
  rw [hsplit]
  gcongr
  have hint_log : ∫ w in a..γ, ((n + 1 : ℝ) * (cStar - w))⁻¹ =
      ((n : ℝ) + 1)⁻¹ * (Real.log δ - Real.log (cStar - γ)) := by
    have hderiv : ∀ w ∈ Set.uIcc a γ,
        HasDerivAt (fun x ↦ -((n : ℝ) + 1)⁻¹ * Real.log (cStar - x))
          (((n + 1 : ℝ) * (cStar - w))⁻¹) w := by
      intro w hw
      rw [Set.uIcc_of_le hγ.1.le] at hw
      have hcw : cStar - w ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt hw.2 hγ.2)).ne'
      have hd : HasDerivAt (fun x ↦ cStar - x) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub cStar
      convert ((Real.hasDerivAt_log hcw).comp w hd).const_mul (-((n : ℝ) + 1)⁻¹) using 1
      · ext x; simp [Function.comp_apply]
      · field_simp [hcw, show (n : ℝ) + 1 ≠ 0 by positivity]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · have ha_sub : cStar - a = δ := by simp [a]
      rw [ha_sub]
      ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hγ.1.le]
      intro w hw
      have hcw : 0 < (n + 1 : ℝ) * (cStar - w) :=
        mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_lt hw.2 hγ.2))
      exact (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id)).inv₀
        hcw.ne'
  rw [← hint_log]
  refine intervalIntegral.integral_mono_on hγ.1.le ?_ ?_ fun w hw ↦ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hγ.1.le]
    intro w hw
    have hcw : 0 < (n + 1 : ℝ) * (cStar - w) :=
      mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_lt hw.2 hγ.2))
    exact (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id)).inv₀
      hcw.ne'
  · exact (intervalIntegrable_inv_g_sub_id hg ⟨le_trans ha_mem.1.le hγ.1.le, hγ.2⟩).mono_set
      hsub_uicc
  · rcases eq_or_lt_of_le hw.1 with rfl | hlt
    · have hpos : 0 < g a - a := g_sub_id_pos hg ha_mem
      have hdiff : ∀ x ∈ Set.Icc a cStar, HasDerivAt g (deriv g x) x := fun x hx ↦
        ((differentiableOn_g hg).differentiableAt
          (Ioi_mem_nhds (lt_of_lt_of_le ha_mem.1 hx.1))).hasDerivAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) ha_mem.2
        (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
      have hξ_ge := hderiv_ge ξ ⟨hξ.1.le, le_trans hξ.2.le (by linarith)⟩
      have hca : 0 < cStar - a := sub_pos.mpr ha_mem.2
      have hslope' : g cStar - g a = deriv g ξ * (cStar - a) := (div_eq_iff hca.ne').mp hslope.symm
      rw [hg.2.2.2.1] at hslope'
      exact inv_anti₀ hpos (by nlinarith)
    · exact hbound w ⟨hlt, lt_of_le_of_lt hw.2 hγ.2⟩

private lemma exists_unique_leftPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {y : ℝ} (hy : 0 ≤ y) :
    ∃! γ ∈ Set.Ico γ₀ cStar, leftPrimitive g γ₀ γ = y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · refine ⟨γ₀, ⟨⟨le_rfl, hg.2.1⟩, leftPrimitive_self g γ₀⟩, ?_⟩
    rintro γ ⟨hγ, heq⟩
    exact (strictMonoOn_leftPrimitive hg).injOn hγ ⟨le_rfl, hg.2.1⟩
      (heq.trans (leftPrimitive_self g γ₀).symm)
  · have htend := tendsto_leftPrimitive_nhdsLT_cStar hg
    have hev1 : ∀ᶠ x in 𝓝[<] cStar, y < leftPrimitive g γ₀ x :=
      htend.eventually (eventually_gt_atTop y)
    have hev2 : ∀ᶠ x in 𝓝[<] cStar, x ∈ Set.Ioo γ₀ cStar := Ioo_mem_nhdsLT hg.2.1
    obtain ⟨b, hb_gt, hb_mem⟩ := (hev1.and hev2).exists
    have hcont : ContinuousOn (leftPrimitive g γ₀) (Set.Icc γ₀ b) :=
      (continuousOn_leftPrimitive hg).mono (Set.Icc_subset_Ico_right hb_mem.2)
    have hy_mem : y ∈ Set.Icc (leftPrimitive g γ₀ γ₀) (leftPrimitive g γ₀ b) := by
      rw [leftPrimitive_self]
      exact ⟨hy_pos.le, hb_gt.le⟩
    obtain ⟨γ, hγ_icc, hγ_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont hy_mem
    have hγ_ico : γ ∈ Set.Ico γ₀ cStar := ⟨hγ_icc.1, lt_of_le_of_lt hγ_icc.2 hb_mem.2⟩
    refine ⟨γ, ⟨hγ_ico, hγ_eq⟩, ?_⟩
    rintro γ' ⟨hγ', hγ'_eq⟩
    exact (strictMonoOn_leftPrimitive hg).injOn hγ' hγ_ico (hγ'_eq.trans hγ_eq.symm)

private lemma continuousOn_inv_id_sub_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ContinuousOn (fun w ↦ (w - g w)⁻¹) (Set.Ioi cStar) := by
  intro w hw
  exact (continuousWithinAt_id.sub
    ((continuousOn_g hg).mono (Set.Ioi_subset_Ioi hg.2.1.le) w hw)).inv₀
    (id_sub_g_pos hg hw).ne'

private lemma intervalIntegrable_inv_id_sub_g {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {a b : ℝ} (ha : cStar < a) (hb : cStar < b) :
    IntervalIntegrable (fun w ↦ (w - g w)⁻¹) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_inv_id_sub_g hg).mono ?_)
  rintro x hx
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hx
    exact lt_of_lt_of_le ha hx.1
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba] at hx
    exact lt_of_lt_of_le hb hx.1

/-- Derivative `F_+'(γ) = (γ - g(γ))⁻¹` on `(c_*, ∞)`. -/
theorem hasDerivAt_rightPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) {γ : ℝ} (hγ : cStar < γ) :
    HasDerivAt (rightPrimitive g cStar) ((γ - g γ)⁻¹) γ := by
  have hcont : ContinuousAt (fun w ↦ (w - g w)⁻¹) γ :=
    (continuousOn_inv_id_sub_g hg).continuousAt (Ioi_mem_nhds hγ)
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_inv_id_sub_g hg (by linarith) hγ)
    ((continuousOn_inv_id_sub_g hg).stronglyMeasurableAtFilter isOpen_Ioi γ hγ)
    hcont

/-- Continuity of `rightPrimitive g cStar` on `(c_*, ∞)`. -/
theorem continuousOn_rightPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    ContinuousOn (rightPrimitive g cStar) (Set.Ioi cStar) := fun _ hγ ↦
  (hasDerivAt_rightPrimitive hg hγ).continuousAt.continuousWithinAt

/-- Strict monotonicity of `rightPrimitive g cStar` on `(c_*, ∞)`. -/
theorem strictMonoOn_rightPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    StrictMonoOn (rightPrimitive g cStar) (Set.Ioi cStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi cStar) (continuousOn_rightPrimitive hg) ?_
  rw [interior_Ioi]
  intro γ hγ
  rw [(hasDerivAt_rightPrimitive hg hγ).deriv]
  exact inv_pos.mpr (id_sub_g_pos hg hγ)

/-- Blow-down `lim_{γ → c_*⁺} F_+(γ) = -∞`. -/
theorem tendsto_rightPrimitive_nhdsGT_cStar {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    Tendsto (rightPrimitive g cStar) (𝓝[>] cStar) atBot := by
  obtain ⟨δ, hδ, _, hderiv_ge⟩ := exists_delta_deriv_g_ge_neg_n hg
  let δ₁ := min δ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ zero_lt_one
  let b := cStar + δ₁
  have hb_eq : b = cStar + δ₁ := rfl
  have hb_gt : cStar < b := by linarith
  have hbound : ∀ w ∈ Set.Ioo cStar b, ((n + 1 : ℝ) * (w - cStar))⁻¹ ≤ (w - g w)⁻¹ := by
    intro w hw
    have hdiff : ∀ x ∈ Set.Icc cStar w, HasDerivAt g (deriv g x) x := fun x hx ↦
      ((differentiableOn_g hg).differentiableAt
        (Ioi_mem_nhds (lt_of_lt_of_le hg.2.1 hx.1))).hasDerivAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hw.1
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
    have hδ₁_le : δ₁ ≤ δ := min_le_left δ 1
    have hξ_lt : ξ < w := hξ.2
    have hw_lt : w < b := hw.2
    have hξ_ge : -(n : ℝ) ≤ deriv g ξ :=
      hderiv_ge ξ ⟨by linarith [hξ.1], by linarith⟩
    have hwc : 0 < w - cStar := sub_pos.mpr hw.1
    have h1 : g w - g cStar = deriv g ξ * (w - cStar) := (div_eq_iff hwc.ne').mp hslope.symm
    rw [hg.2.2.2.1] at h1
    have h2 : -(n : ℝ) * (w - cStar) ≤ deriv g ξ * (w - cStar) :=
      mul_le_mul_of_nonneg_right hξ_ge hwc.le
    have hpos : 0 < w - g w := id_sub_g_pos hg hw.1
    exact inv_anti₀ hpos (by linarith)
  have hlog : Tendsto
      (fun γ ↦ rightPrimitive g cStar b - ((n : ℝ) + 1)⁻¹ * (Real.log δ₁ - Real.log (γ - cStar)))
      (𝓝[>] cStar) atBot := by
    have hsub : Tendsto (fun γ : ℝ ↦ γ - cStar) (𝓝[>] cStar) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hlim : Tendsto (fun γ : ℝ ↦ γ - cStar) (𝓝 cStar) (𝓝 (cStar - cStar)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact sub_pos.mpr hγ
    have hneg_log : Tendsto (fun γ ↦ Real.log δ₁ - Real.log (γ - cStar)) (𝓝[>] cStar) atTop := by
      have hsub_eq : (fun γ : ℝ ↦ Real.log δ₁ - Real.log (γ - cStar)) =
          fun γ ↦ Real.log δ₁ + (-Real.log (γ - cStar)) := by ext γ; ring
      rw [hsub_eq]
      exact tendsto_atTop_add_const_left (𝓝[>] cStar) (Real.log δ₁)
        (Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub))
    have hpos_log : Tendsto (fun γ ↦ ((n : ℝ) + 1)⁻¹ * (Real.log δ₁ - Real.log (γ - cStar)))
        (𝓝[>] cStar) atTop :=
      hneg_log.const_mul_atTop (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity)
    have hsub_eq2 : (fun γ : ℝ ↦
        rightPrimitive g cStar b - ((n : ℝ) + 1)⁻¹ * (Real.log δ₁ - Real.log (γ - cStar))) =
        fun γ ↦ rightPrimitive g cStar b +
          (-(((n : ℝ) + 1)⁻¹ * (Real.log δ₁ - Real.log (γ - cStar)))) := by ext γ; ring
    rw [hsub_eq2]
    exact tendsto_atBot_add_const_left (𝓝[>] cStar) (rightPrimitive g cStar b)
      (Filter.tendsto_neg_atTop_atBot.comp hpos_log)
  refine tendsto_atBot_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT hb_gt] with γ hγ
  have hγ_gt : cStar < γ := hγ.1
  have hγ_lt : γ < b := hγ.2
  have hsplit : rightPrimitive g cStar γ = rightPrimitive g cStar b - ∫ w in γ..b, (w - g w)⁻¹ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_id_sub_g hg (by linarith : cStar < cStar + 1) hγ_gt)
      (intervalIntegrable_inv_id_sub_g hg hγ_gt hb_gt)
    dsimp only [rightPrimitive]
    linarith [hadj]
  rw [hsplit]
  gcongr
  have hint_log : ∫ w in γ..b, ((n + 1 : ℝ) * (w - cStar))⁻¹ =
      ((n : ℝ) + 1)⁻¹ * (Real.log δ₁ - Real.log (γ - cStar)) := by
    have hderiv : ∀ w ∈ Set.uIcc γ b,
        HasDerivAt (fun x ↦ ((n : ℝ) + 1)⁻¹ * Real.log (x - cStar))
          (((n + 1 : ℝ) * (w - cStar))⁻¹) w := by
      intro w hw
      rw [Set.uIcc_of_le hγ_lt.le] at hw
      have hcw : w - cStar ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hγ_gt hw.1)).ne'
      have hd : HasDerivAt (fun x ↦ x - cStar) 1 w := by
        simpa using (hasDerivAt_id w).sub_const cStar
      convert ((Real.hasDerivAt_log hcw).comp w hd).const_mul ((n : ℝ) + 1)⁻¹ using 1
      · ext x; simp [Function.comp_apply]
      · field_simp [hcw, show (n : ℝ) + 1 ≠ 0 by positivity]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · have hb_sub : b - cStar = δ₁ := by simp [b]
      rw [hb_sub]
      ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hγ_lt.le]
      intro w hw
      have hcw : 0 < (n + 1 : ℝ) * (w - cStar) :=
        mul_pos (by positivity) (sub_pos.mpr (lt_of_lt_of_le hγ_gt hw.1))
      exact (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const)).inv₀
        hcw.ne'
  rw [← hint_log]
  refine intervalIntegral.integral_mono_on hγ_lt.le ?_ ?_ fun w hw ↦ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hγ_lt.le]
    intro w hw
    have hcw : 0 < (n + 1 : ℝ) * (w - cStar) :=
      mul_pos (by positivity) (sub_pos.mpr (lt_of_lt_of_le hγ_gt hw.1))
    exact (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const)).inv₀
      hcw.ne'
  · exact intervalIntegrable_inv_id_sub_g hg hγ_gt hb_gt
  · rcases eq_or_lt_of_le hw.2 with rfl | hlt
    · have hpos : 0 < b - g b := id_sub_g_pos hg hb_gt
      have hdiff : ∀ x ∈ Set.Icc cStar b, HasDerivAt g (deriv g x) x := fun x hx ↦
        ((differentiableOn_g hg).differentiableAt
          (Ioi_mem_nhds (lt_of_lt_of_le hg.2.1 hx.1))).hasDerivAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hb_gt
        (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hdiff x (Set.Ioo_subset_Icc_self hx))
      have hξ_ge := hderiv_ge ξ ⟨by linarith [hξ.1], by linarith [hξ.2, min_le_left δ 1]⟩
      have hbc : 0 < b - cStar := sub_pos.mpr hb_gt
      have hslope' : g b - g cStar = deriv g ξ * (b - cStar) := (div_eq_iff hbc.ne').mp hslope.symm
      rw [hg.2.2.2.1] at hslope'
      exact inv_anti₀ hpos (by nlinarith)
    · exact hbound w ⟨lt_of_lt_of_le hγ_gt hw.1, hlt⟩

/-- Blow-up `lim_{γ → +∞} F_+(γ) = +∞`. -/
theorem tendsto_rightPrimitive_atTop {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) :
    Tendsto (rightPrimitive g cStar) atTop atTop := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_le_of_generator hg
    positivity
  have hlog : Tendsto
      (fun γ ↦ (n : ℝ)⁻¹ * (Real.log γ - Real.log (cStar + 1))) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-Real.log (cStar + 1))
      Real.tendsto_log_atTop).const_mul_atTop (inv_pos.mpr hn_pos)
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [eventually_gt_atTop (cStar + 1)] with γ hγ
  have hint_log : ∫ w in (cStar + 1)..γ, ((n : ℝ) * w)⁻¹ =
      (n : ℝ)⁻¹ * (Real.log γ - Real.log (cStar + 1)) := by
    have hderiv : ∀ w ∈ Set.uIcc (cStar + 1) γ,
        HasDerivAt (fun x ↦ (n : ℝ)⁻¹ * Real.log x) (((n : ℝ) * w)⁻¹) w := by
      intro w hw
      rw [Set.uIcc_of_le hγ.le] at hw
      have hw1 : cStar + 1 ≤ w := hw.1
      have hw_pos : w ≠ 0 := (by linarith [hg.1, hg.2.1, hw1] : 0 < w).ne'
      convert (Real.hasDerivAt_log hw_pos).const_mul (n : ℝ)⁻¹ using 1
      field_simp [hw_pos, hn_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hγ.le]
      intro w hw
      have hw1 : cStar + 1 ≤ w := hw.1
      have hw_pos : 0 < (n : ℝ) * w := mul_pos hn_pos (by linarith [hg.1, hg.2.1, hw1])
      exact (continuousWithinAt_const.mul continuousWithinAt_id).inv₀ hw_pos.ne'
  rw [← hint_log]
  refine intervalIntegral.integral_mono_on hγ.le ?_
    (intervalIntegrable_inv_id_sub_g hg (by linarith) (by linarith)) fun w hw ↦ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hγ.le]
    intro w hw
    have hw1 : cStar + 1 ≤ w := hw.1
    have hw_pos : 0 < (n : ℝ) * w := mul_pos hn_pos (by linarith [hg.1, hg.2.1, hw1])
    exact (continuousWithinAt_const.mul continuousWithinAt_id).inv₀ hw_pos.ne'
  · have hw_gt : cStar < w := by linarith [hw.1]
    exact inv_anti₀ (id_sub_g_pos hg hw_gt) (id_sub_g_lt_n_mul_id hg hw_gt).le

private lemma exists_unique_rightPrimitive {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (y : ℝ) :
    ∃! γ ∈ Set.Ioi cStar, rightPrimitive g cStar γ = y := by
  have htend_bot := tendsto_rightPrimitive_nhdsGT_cStar hg
  have htend_top := tendsto_rightPrimitive_atTop hg
  obtain ⟨a, ha_lt, ha_gt⟩ := ((htend_bot.eventually (eventually_lt_atBot y)).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hb_ab⟩ := ((htend_top.eventually (eventually_gt_atTop y)).and
    (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (rightPrimitive g cStar) (Set.Icc a b) :=
    (continuousOn_rightPrimitive hg).mono fun x hx ↦ lt_of_lt_of_le ha_gt hx.1
  obtain ⟨γ, hγ_icc, hγ_eq⟩ := intermediate_value_Icc hb_ab.le hcont ⟨ha_lt.le, hb_gt.le⟩
  have hγ_ioi : γ ∈ Set.Ioi cStar := lt_of_lt_of_le ha_gt hγ_icc.1
  refine ⟨γ, ⟨hγ_ioi, hγ_eq⟩, ?_⟩
  rintro γ' ⟨hγ', hγ'_eq⟩
  exact (strictMonoOn_rightPrimitive hg).injOn hγ' hγ_ioi (hγ'_eq.trans hγ_eq.symm)

end Primitives

/-- Explicit separable-integral construction of the radial ODE profile `W(r, α)` solving
`W'(r) = (g(W(r)) - W(r)) / r` on `[1, ∞)` with `W(1) = α` (`\eqref{W}`, `\eqref{Wboun}`). -/
noncomputable def radialOdeProfile (g : ℝ → ℝ) (γ₀ cStar α : ℝ) (r : ℝ) : ℝ := by
  classical
  exact if α < cStar then
    if h : ∃ γ ∈ Set.Ico γ₀ cStar,
        leftPrimitive g γ₀ γ = leftPrimitive g γ₀ α + Real.log r then
      Classical.choose h
    else cStar
  else if cStar < α then
    if h : ∃ γ ∈ Set.Ioi cStar,
        rightPrimitive g cStar γ = rightPrimitive g cStar α - Real.log r then
      Classical.choose h
    else cStar
  else cStar

section Existence

/-- Characterization of `radialOdeProfile` in the subcritical regime `γ₀ ≤ α < c_*`. -/
theorem radialOdeProfile_of_lt_cStar {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α r : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hγ₀ : γ₀ ≤ α) (hα : α < cStar) (hr : 1 ≤ r) :
    radialOdeProfile g γ₀ cStar α r ∈ Set.Ico γ₀ cStar ∧
      leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α r) =
        leftPrimitive g γ₀ α + Real.log r := by
  classical
  have hy : 0 ≤ leftPrimitive g γ₀ α + Real.log r := by
    have h1 : 0 ≤ leftPrimitive g γ₀ α := by
      rw [← leftPrimitive_self g γ₀]
      exact (strictMonoOn_leftPrimitive hg).monotoneOn ⟨le_rfl, hg.2.1⟩ ⟨hγ₀, hα⟩ hγ₀
    exact add_nonneg h1 (Real.log_nonneg hr)
  have hex : ∃ γ ∈ Set.Ico γ₀ cStar,
      leftPrimitive g γ₀ γ = leftPrimitive g γ₀ α + Real.log r :=
    (exists_unique_leftPrimitive hg hy).exists
  simp only [radialOdeProfile, hα, ↓reduceIte, hex, dite_eq_left]
  exact Classical.choose_spec hex

/-- Constant equilibrium `W(r, c_*) = c_*`. -/
@[simp]
theorem radialOdeProfile_of_eq_cStar (g : ℝ → ℝ) (γ₀ cStar r : ℝ) :
    radialOdeProfile g γ₀ cStar cStar r = cStar := by
  simp [radialOdeProfile]

/-- Characterization of `radialOdeProfile` in the supercritical regime `α > c_*`. -/
theorem radialOdeProfile_of_gt_cStar {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α r : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : cStar < α) :
    radialOdeProfile g γ₀ cStar α r ∈ Set.Ioi cStar ∧
      rightPrimitive g cStar (radialOdeProfile g γ₀ cStar α r) =
        rightPrimitive g cStar α - Real.log r := by
  classical
  have hex : ∃ γ ∈ Set.Ioi cStar,
      rightPrimitive g cStar γ = rightPrimitive g cStar α - Real.log r :=
    (exists_unique_rightPrimitive hg _).exists
  have hnotlt : ¬ α < cStar := not_lt.mpr hα.le
  simp only [radialOdeProfile, hnotlt, hα, ↓reduceIte, hex, dite_eq_left]
  exact Classical.choose_spec hex

private lemma continuousOn_radialOdeProfile {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) :
    ContinuousOn (radialOdeProfile g γ₀ cStar α) (Set.Ici 1) := by
  by_cases hlt : α < cStar
  · intro r₀ hr₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨hw₀_mem, hw₀_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hlt hr₀
    set w₀ : ℝ := radialOdeProfile g γ₀ cStar α r₀
    rcases eq_or_lt_of_le hw₀_mem.1 with hγ₀_eq | hw₀_gt
    · have hw₀_eq' : w₀ = γ₀ := hγ₀_eq.symm
      set b : ℝ := min (γ₀ + ε / 2) ((γ₀ + cStar) / 2)
      have hb_gt : γ₀ < b := lt_min (by linarith) (by linarith [hg.2.1])
      have hb_lt : b < cStar := lt_of_le_of_lt (min_le_right _ _) (by linarith [hg.2.1])
      have hFb_pos : 0 < leftPrimitive g γ₀ b := by
        rw [← leftPrimitive_self g γ₀]
        exact strictMonoOn_leftPrimitive hg ⟨le_rfl, hg.2.1⟩ ⟨hb_gt.le, hb_lt⟩ hb_gt
      have hcont_rhs : ContinuousAt (fun r : ℝ ↦ leftPrimitive g γ₀ α + Real.log r) r₀ :=
        continuousAt_const.add (Real.continuousAt_log (by linarith [show (1 : ℝ) ≤ r₀ from hr₀]))
      have hev : ∀ᶠ r in nhds r₀, leftPrimitive g γ₀ α + Real.log r < leftPrimitive g γ₀ b := by
        apply hcont_rhs.eventually (Iio_mem_nhds _)
        change leftPrimitive g γ₀ α + Real.log r₀ < leftPrimitive g γ₀ b
        rw [← hw₀_eq, hw₀_eq', leftPrimitive_self g γ₀]
        exact hFb_pos
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hlt hr
      have hlt_F : leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α r) < leftPrimitive g γ₀ b := by
        rw [hw_eq]; exact hball hdist
      have hlt_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge
        push Not at hge
        have hle := (strictMonoOn_leftPrimitive hg).monotoneOn
          ⟨hb_gt.le, hb_lt⟩ hw_mem hge
        linarith
      rw [Real.dist_eq, hw₀_eq', abs_of_nonneg (sub_nonneg.mpr hw_mem.1)]
      have hb_le : b ≤ γ₀ + ε / 2 := min_le_left _ _
      linarith
    · set a : ℝ := max ((γ₀ + w₀) / 2) (w₀ - ε / 2)
      set b : ℝ := min ((w₀ + cStar) / 2) (w₀ + ε / 2)
      have ha_gt : γ₀ < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt : a < w₀ := max_lt (by linarith) (by linarith)
      have hb_gt : w₀ < b := lt_min (by linarith [hw₀_mem.2]) (by linarith)
      have hb_lt : b < cStar := lt_of_le_of_lt (min_le_left _ _) (by linarith [hw₀_mem.2])
      have hFa : leftPrimitive g γ₀ a < leftPrimitive g γ₀ w₀ :=
        strictMonoOn_leftPrimitive hg ⟨ha_gt.le, ha_lt.trans hw₀_mem.2⟩ hw₀_mem ha_lt
      have hFb : leftPrimitive g γ₀ w₀ < leftPrimitive g γ₀ b :=
        strictMonoOn_leftPrimitive hg hw₀_mem ⟨(hw₀_gt.trans hb_gt).le, hb_lt⟩ hb_gt
      have hcont_rhs : ContinuousAt (fun r : ℝ ↦ leftPrimitive g γ₀ α + Real.log r) r₀ :=
        continuousAt_const.add (Real.continuousAt_log (by linarith [show (1 : ℝ) ≤ r₀ from hr₀]))
      have hev : ∀ᶠ r in nhds r₀,
          leftPrimitive g γ₀ a < leftPrimitive g γ₀ α + Real.log r ∧
            leftPrimitive g γ₀ α + Real.log r < leftPrimitive g γ₀ b :=
        (hcont_rhs.eventually (Ioi_mem_nhds (by linarith [hw₀_eq]))).and
          (hcont_rhs.eventually (Iio_mem_nhds (by linarith [hw₀_eq])))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hlt hr
      obtain ⟨h1, h2⟩ := hball hdist
      have ha_w : a < radialOdeProfile g γ₀ cStar α r := by
        by_contra hle; push Not at hle
        have := (strictMonoOn_leftPrimitive hg).monotoneOn
          hw_mem ⟨ha_gt.le, ha_lt.trans hw₀_mem.2⟩ hle
        linarith
      have hw_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge; push Not at hge
        have := (strictMonoOn_leftPrimitive hg).monotoneOn
          ⟨(hw₀_gt.trans hb_gt).le, hb_lt⟩ hw_mem hge
        linarith
      rw [Real.dist_eq, abs_lt]
      have ha_ge : w₀ - ε / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ w₀ + ε / 2 := min_le_right _ _
      constructor <;> linarith
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with h_eq_c | hgt
    · subst h_eq_c
      have heq : Set.EqOn (radialOdeProfile g γ₀ cStar cStar) (fun _ ↦ cStar) (Set.Ici 1) :=
        fun r _ ↦ radialOdeProfile_of_eq_cStar g γ₀ cStar r
      exact continuousOn_const.congr heq
    · intro r₀ hr₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨hw₀_mem, hw₀_eq⟩ := radialOdeProfile_of_gt_cStar (r := r₀) hg hgt
      set w₀ : ℝ := radialOdeProfile g γ₀ cStar α r₀
      have hw₀_gt : cStar < w₀ := hw₀_mem
      set a : ℝ := max ((cStar + w₀) / 2) (w₀ - ε / 2)
      set b : ℝ := w₀ + ε / 2
      have hb_eq : b = w₀ + ε / 2 := rfl
      have ha_gt : cStar < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have ha_lt : a < w₀ := max_lt (by linarith) (by linarith)
      have hb_gt : w₀ < b := by linarith [hb_eq, hε]
      have hFa : rightPrimitive g cStar a < rightPrimitive g cStar w₀ :=
        strictMonoOn_rightPrimitive hg ha_gt hw₀_gt ha_lt
      have hFb : rightPrimitive g cStar w₀ < rightPrimitive g cStar b :=
        strictMonoOn_rightPrimitive hg hw₀_gt (ha_gt.trans (ha_lt.trans hb_gt)) hb_gt
      have hcont_rhs : ContinuousAt (fun r : ℝ ↦ rightPrimitive g cStar α - Real.log r) r₀ :=
        continuousAt_const.sub (Real.continuousAt_log (by linarith [show (1 : ℝ) ≤ r₀ from hr₀]))
      have hev : ∀ᶠ r in nhds r₀,
          rightPrimitive g cStar a < rightPrimitive g cStar α - Real.log r ∧
            rightPrimitive g cStar α - Real.log r < rightPrimitive g cStar b :=
        (hcont_rhs.eventually (Ioi_mem_nhds (by linarith [hw₀_eq]))).and
          (hcont_rhs.eventually (Iio_mem_nhds (by linarith [hw₀_eq])))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun r _ hdist ↦ ?_⟩
      obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg hgt
      obtain ⟨h1, h2⟩ := hball hdist
      have ha_w : a < radialOdeProfile g γ₀ cStar α r := by
        by_contra hle; push Not at hle
        have := (strictMonoOn_rightPrimitive hg).monotoneOn hw_mem ha_gt hle
        linarith
      have hw_b : radialOdeProfile g γ₀ cStar α r < b := by
        by_contra hge; push Not at hge
        have := (strictMonoOn_rightPrimitive hg).monotoneOn
          (ha_gt.trans (ha_lt.trans hb_gt)) hw_mem hge
        linarith
      rw [Real.dist_eq, abs_lt]
      have ha_ge : w₀ - ε / 2 ≤ a := le_max_right _ _
      constructor <;> linarith [hb_eq]

private lemma hasDerivAt_of_left_inv_at {F W H : ℝ → ℝ} {r₀ F' H' : ℝ}
    (hW_cont : ContinuousAt W r₀)
    (hF_deriv : HasDerivAt F F' (W r₀)) (hF' : F' ≠ 0)
    (hH_deriv : HasDerivAt H H' r₀) (hH' : H' ≠ 0)
    (heq : ∀ᶠ r in nhds r₀, F (W r) = H r) :
    HasDerivAt W (F'⁻¹ * H') r₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hF_inj : ∀ᶠ w in nhds (W r₀), w ≠ W r₀ → F w ≠ F (W r₀) := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp hF_deriv
    have hpos : 0 < ‖F'‖ / 2 := half_pos (norm_pos_iff.mpr hF')
    have hev := hlim.eventually (Metric.ball_mem_nhds F' hpos)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw hne hFeq
    have hb := hw hne
    rw [dist_eq_norm, slope_def_field, hFeq, sub_self, zero_div, zero_sub, norm_neg] at hb
    linarith
  have hH_inj : ∀ᶠ r in nhds r₀, r ≠ r₀ → H r ≠ H r₀ := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp hH_deriv
    have hev := hlim.eventually (Metric.ball_mem_nhds H' (half_pos (norm_pos_iff.mpr hH')))
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with r hr hne hHeq
    have hb := hr hne
    rw [dist_eq_norm, slope_def_field, hHeq, sub_self, zero_div, zero_sub, norm_neg] at hb
    linarith [norm_pos_iff.mpr hH']
  have hW_inj : ∀ᶠ r in nhds r₀, r ≠ r₀ → W r ≠ W r₀ := by
    filter_upwards [heq, hW_cont.eventually hF_inj, hH_inj] with r hr_eq hFi hHi hne hWeq
    have hFeq : F (W r) = F (W r₀) := congrArg F hWeq
    rw [hr_eq, heq.self_of_nhds] at hFeq
    exact hHi hne hFeq
  have hF_slope : Tendsto (fun r ↦ slope F (W r₀) (W r))
      (nhdsWithin r₀ {r₀}ᶜ) (nhds F') := by
    have hlim := hasDerivAt_iff_tendsto_slope.mp hF_deriv
    refine hlim.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hW_cont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hW_inj] with r hr hne
    exact hne hr
  have hH_slope : Tendsto (fun r ↦ slope H r₀ r) (nhdsWithin r₀ {r₀}ᶜ) (nhds H') :=
    hasDerivAt_iff_tendsto_slope.mp hH_deriv
  have hdiv := (hF_slope.inv₀ hF').mul hH_slope
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hW_inj,
    nhdsWithin_le_nhds hH_inj] with r hr hr_eq hW_ne_fn hH_ne_fn
  have hW_ne : W r ≠ W r₀ := hW_ne_fn hr
  have hH_ne : H r ≠ H r₀ := hH_ne_fn hr
  have hr_ne : r ≠ r₀ := hr
  simp only [slope_def_field, hr_eq, heq.self_of_nhds]
  field_simp [sub_ne_zero.mpr hW_ne, sub_ne_zero.mpr hr_ne, sub_ne_zero.mpr hH_ne]

/-- Global existence: for every `α ≥ γ₀`, `radialOdeProfile g γ₀ cStar α` solves
`\eqref{W}`–`\eqref{Wboun}` on `[1, ∞)`. -/
theorem isRadialOdeSol_radialOdeProfile {n : ℕ} {g : ℝ → ℝ} {γ₀ cStar α : ℝ}
    (hg : IsRadialProfileGenerator n g γ₀ cStar) (hα : γ₀ ≤ α) :
    IsRadialOdeSol g γ₀ α (radialOdeProfile g γ₀ cStar α) := by
  refine ⟨continuousOn_radialOdeProfile hg hα, ?_, ?_⟩
  · by_cases hlt : α < cStar
    · obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hlt le_rfl
      rw [Real.log_one, add_zero] at hw_eq
      exact (strictMonoOn_leftPrimitive hg).injOn hw_mem ⟨hα, hlt⟩ hw_eq
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with h_eq_c | hgt
      · subst h_eq_c
        exact radialOdeProfile_of_eq_cStar g γ₀ cStar 1
      · obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_gt_cStar (r := 1) hg hgt
        rw [Real.log_one, sub_zero] at hw_eq
        exact (strictMonoOn_rightPrimitive hg).injOn hw_mem hgt hw_eq
  · intro r hr
    have hr1 : (1 : ℝ) < r := hr
    have hr0 : r ≠ 0 := by linarith
    have hW_cont_at : ContinuousAt (radialOdeProfile g γ₀ cStar α) r :=
      (continuousOn_radialOdeProfile hg hα).continuousAt (Ici_mem_nhds hr1)
    by_cases hlt : α < cStar
    · obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_lt_cStar hg hα hlt hr1.le
      have hF_pos : 0 < leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α r) := by
        rw [hw_eq]
        have h1 : 0 ≤ leftPrimitive g γ₀ α := by
          rw [← leftPrimitive_self g γ₀]
          exact (strictMonoOn_leftPrimitive hg).monotoneOn ⟨le_rfl, hg.2.1⟩ ⟨hα, hlt⟩ hα
        exact add_pos_of_nonneg_of_pos h1 (Real.log_pos hr1)
      have hw_gt : γ₀ < radialOdeProfile g γ₀ cStar α r := by
        by_contra hle; push Not at hle
        have h_eq : radialOdeProfile g γ₀ cStar α r = γ₀ := le_antisymm hle hw_mem.1
        rw [h_eq, leftPrimitive_self] at hF_pos
        exact lt_irrefl 0 hF_pos
      have hw_ioo : radialOdeProfile g γ₀ cStar α r ∈ Set.Ioo γ₀ cStar := ⟨hw_gt, hw_mem.2⟩
      have hF_deriv := hasDerivAt_leftPrimitive hg hw_ioo
      have hF'_ne :
          (g (radialOdeProfile g γ₀ cStar α r) - radialOdeProfile g γ₀ cStar α r)⁻¹ ≠ 0 :=
        (inv_pos.mpr (g_sub_id_pos hg hw_ioo)).ne'
      have hH_deriv : HasDerivAt (fun t : ℝ ↦ leftPrimitive g γ₀ α + Real.log t) r⁻¹ r :=
        (Real.hasDerivAt_log hr0).const_add _
      have hev : ∀ᶠ t in nhds r,
          leftPrimitive g γ₀ (radialOdeProfile g γ₀ cStar α t) =
            leftPrimitive g γ₀ α + Real.log t := by
        filter_upwards [Ioi_mem_nhds hr1] with t ht
        exact (radialOdeProfile_of_lt_cStar hg hα hlt ht.le).2
      have hW_deriv := hasDerivAt_of_left_inv_at hW_cont_at hF_deriv hF'_ne hH_deriv
        (inv_ne_zero hr0) hev
      refine ⟨hw_gt, hW_deriv.differentiableAt, ?_⟩
      rw [hW_deriv.deriv, inv_inv, div_eq_mul_inv]
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with h_eq_c | hgt
      · subst h_eq_c
        have hev : radialOdeProfile g γ₀ cStar cStar =ᶠ[nhds r] fun _ ↦ cStar := by
          filter_upwards [Ioi_mem_nhds hr1] with t _
          exact radialOdeProfile_of_eq_cStar g γ₀ cStar t
        rw [radialOdeProfile_of_eq_cStar]
        refine ⟨hg.2.1, (differentiableAt_const cStar).congr_of_eventuallyEq hev, ?_⟩
        rw [hev.deriv_eq, deriv_const, hg.2.2.2.1, sub_self, zero_div]
      · obtain ⟨hw_mem, hw_eq⟩ := radialOdeProfile_of_gt_cStar (r := r) hg hgt
        have hF_deriv := hasDerivAt_rightPrimitive hg hw_mem
        have hF'_ne :
            (radialOdeProfile g γ₀ cStar α r - g (radialOdeProfile g γ₀ cStar α r))⁻¹ ≠ 0 :=
          (inv_pos.mpr (id_sub_g_pos hg hw_mem)).ne'
        have hH_deriv :
            HasDerivAt (fun t : ℝ ↦ rightPrimitive g cStar α - Real.log t) (-r⁻¹) r :=
          ((hasDerivAt_const r (rightPrimitive g cStar α)).sub
            (Real.hasDerivAt_log hr0)).congr_deriv (by ring)
        have hev : ∀ᶠ t in nhds r,
            rightPrimitive g cStar (radialOdeProfile g γ₀ cStar α t) =
              rightPrimitive g cStar α - Real.log t :=
          Eventually.of_forall fun t ↦ (radialOdeProfile_of_gt_cStar (r := t) hg hgt).2
        have hW_deriv := hasDerivAt_of_left_inv_at hW_cont_at hF_deriv hF'_ne hH_deriv
          (neg_ne_zero.mpr (inv_ne_zero hr0)) hev
        refine ⟨lt_trans hg.2.1 hw_mem, hW_deriv.differentiableAt, ?_⟩
        rw [hW_deriv.deriv, inv_inv]
        ring

end Existence

end Papers.arxiv_2206_09095
