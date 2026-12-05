module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2207_07865.RedundancyAndTraditional
import Papers.arxiv_2207_07865.SectionTopology
import Papers.arxiv_2207_07865.HorizontalLine
import Mathlib.Tactic.FinCases

/-!
# Section 6.4: Traditional Two-Foci Taxicab Ellipses and Focus-Directrix Similarity

This module formalizes the Section 6.4 focus-directrix similarity theorem (and translation
sharpness counterexample) and the general non-realizability of non-circle two-foci taxicab
ellipses from *A new perspective on taxicab conic sections* (`arXiv:2207.07865`) under standard
Lean axioms.

## Main declarations

* `twoFociEllipse`, `twoFociHyperbola`, `twoFociEllipse_eq_sphere_of_eq`: traditional two-foci
  taxicab ellipses and hyperbolas in `S`.
* `exists_taxicabCone_homothety_focusDirectrixConic`,
  `exists_areSimilarSections_focusDirectrixConic`,
  `not_exists_taxicabCone_translate_focusDirectrixConic_of_large_offset`: unrestricted similarity
  realization of focus-directrix taxicab conic sections and pure-translation impossibility at
  large offset.
* `sliceCoordMap`, `IsExtremePoint`, `openSegment_of_mem_segment_ne`, `not_extreme_of_ray`:
  signed coordinate-permutation isometries and extreme-point lemmas for conic sections in `S`.
* `twoFociEllipse_ne_taxicabCone`, `twoFociEllipse_and_focusDirectrix_witness`: general
  non-realizability of non-circle two-foci taxicab ellipses as nondegenerate cone slices and joint
  non-vacuity witness.
-/
public section
namespace Papers.arxiv_2207_07865
open Metric Set
section Definitions

/-- Traditional two-foci taxicab ellipse `{x ∈ S | dist x f₁ + dist x f₂ = c}`. -/
noncomputable def twoFociEllipse (f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ slicingPlane | dist x f₁ + dist x f₂ = c}

/-- Definitional unfolding for `twoFociEllipse`. -/
theorem twoFociEllipse_def (f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ) :
    twoFociEllipse f₁ f₂ c = {x ∈ slicingPlane | dist x f₁ + dist x f₂ = c} := by rfl

/-- Membership characterization for `twoFociEllipse`. -/
@[simp]
theorem mem_twoFociEllipse_iff {f₁ f₂ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c : ℝ} :
    x ∈ twoFociEllipse f₁ f₂ c ↔ x ∈ slicingPlane ∧ dist x f₁ + dist x f₂ = c := by rfl

/-- Traditional two-foci taxicab hyperbola `{x ∈ S | |dist x f₁ - dist x f₂| = c}`. -/
noncomputable def twoFociHyperbola (f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x ∈ slicingPlane | |dist x f₁ - dist x f₂| = c}

/-- Definitional unfolding for `twoFociHyperbola`. -/
theorem twoFociHyperbola_def (f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ) :
    twoFociHyperbola f₁ f₂ c = {x ∈ slicingPlane | |dist x f₁ - dist x f₂| = c} := by rfl

/-- Membership characterization for `twoFociHyperbola`. -/
@[simp]
theorem mem_twoFociHyperbola_iff {f₁ f₂ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c : ℝ} :
    x ∈ twoFociHyperbola f₁ f₂ c ↔ x ∈ slicingPlane ∧ |dist x f₁ - dist x f₂| = c := by rfl

/-- When the two foci coincide, the two-foci taxicab ellipse is a taxicab circle in `S`. -/
theorem twoFociEllipse_eq_sphere_of_eq (f₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    twoFociEllipse f₁ f₁ (2 * κ) = Metric.sphere f₁ κ ∩ slicingPlane := by
  ext x; simp only [mem_twoFociEllipse_iff, mem_inter_iff, Metric.mem_sphere]
  exact ⟨fun ⟨hxS, h⟩ ↦ ⟨by linarith, hxS⟩, fun ⟨h, hxS⟩ ↦ ⟨hxS, by linarith⟩⟩

end Definitions
section FocusDirectrixSimilarity

/-- Unrestricted Section 6.4 focus-directrix realization up to translation and homothety:
for any focus `f ∈ S`, any line `L = sliceAffineLine B₀ B₁ c` (`(B₀, B₁) ≠ (0, 0)`, `f ∉ L`), and
any eccentricity `κ`, `focusDirectrixConic f L κ` is obtained from a steep-line, steep-plane
nondegenerate cone slice by a translation followed by a homothety. -/
theorem exists_taxicabCone_homothety_focusDirectrixConic
    {f : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hfS : f ∈ slicingPlane)
    {B₀ B₁ c : ℝ} (hB : (B₀, B₁) ≠ (0, 0))
    (hfL : f ∉ sliceAffineLine B₀ B₁ c) (κ : ℝ) :
    ∃ (r : ℝ) (hr : r ≠ 0) (v a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
      a 2 = 1 ∧ IsSteepLine a ∧ IsSteepPlane A ∧ IsNondegenerateCone A a ∧
      (homothetyEquiv f f r hr) '' ((translateEquiv v) '' (taxicabCone a A κ ∩ slicingPlane)) =
        focusDirectrixConic f (sliceAffineLine B₀ B₁ c) κ := by
  have hB01 : B₀ ≠ 0 ∨ B₁ ≠ 0 := by by_contra h; push Not at h; exact hB (Prod.ext h.1 h.2)
  have hMpos : 0 < max (|B₀|) (|B₁|) := hB01.elim
    (fun h0 ↦ lt_of_lt_of_le (abs_pos.mpr h0) (le_max_left _ _))
    (fun h1 ↦ lt_of_lt_of_le (abs_pos.mpr h1) (le_max_right _ _))
  let c0 : ℝ := B₀ * f 0 + B₁ * f 1 + c
  have hc0 : c0 ≠ 0 := fun h0 ↦ hfL (mem_sliceAffineLine_iff.mpr ⟨hfS, h0⟩)
  let r : ℝ := 2 * |c0| / max (|B₀|) (|B₁|)
  have hrpos : 0 < r := div_pos (mul_pos zero_lt_two (abs_pos.mpr hc0)) hMpos
  let c' : ℝ := c0 / r - (B₀ * f 0 + B₁ * f 1)
  have hlin0 : B₀ * f 0 + B₁ * f 1 + c' = c0 / r := by dsimp [c']; ring
  have hc' : |B₀ * f 0 + B₁ * f 1 + c'| < max (|B₀|) (|B₁|) := by
    rw [hlin0, abs_div, abs_of_pos hrpos]
    have : |c0| / r = max (|B₀|) (|B₁|) / 2 := by
      dsimp [r]; field_simp [hMpos.ne', (abs_pos.mpr hc0).ne']
    linarith
  have hfL' : f ∉ sliceAffineLine B₀ B₁ c' := fun hmem ↦
    (div_ne_zero hc0 hrpos.ne') (hlin0 ▸ (mem_sliceAffineLine_iff.mp hmem).2)
  obtain ⟨v, a, A, ha2, has, hAs, hdeg, himg⟩ :=
    exists_taxicabCone_translate_focusDirectrixConic hfS hB hc' hfL' κ
  refine ⟨r, hrpos.ne', v, a, A, ha2, has, hAs, hdeg, ?_⟩
  rw [himg]
  have hf2 : f 2 = 1 := mem_slicingPlane_iff.mp hfS
  have hmapS : ∀ y, y ∈ slicingPlane → f + r • (y - f) ∈ slicingPlane := fun y hyS ↦ by
    simp [mem_slicingPlane_iff, mem_slicingPlane_iff.mp hyS, hf2]
  have hdist_sc : ∀ y, dist (f + r • (y - f)) f = r * dist y f := fun y ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
      ← dist_eq_norm]
  have hinf_sc : ∀ y, y ∈ slicingPlane →
      Metric.infDist (f + r • (y - f)) (sliceAffineLine B₀ B₁ c) =
        r * Metric.infDist y (sliceAffineLine B₀ B₁ c') := fun y hyS ↦ by
    rw [infDist_sliceAffineLine hB01 (hmapS y hyS), infDist_sliceAffineLine hB01 hyS]
    have hlin : B₀ * (f + r • (y - f)) 0 + B₁ * (f + r • (y - f)) 1 + c =
        r * (B₀ * y 0 + B₁ * y 1 + c') := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c', c0]
      field_simp [hrpos.ne']; ring
    rw [hlin, abs_mul, abs_of_pos hrpos, mul_div_assoc]
  ext x; simp only [mem_image, mem_focusDirectrixConic_iff, homothetyEquiv_apply]
  refine ⟨fun ⟨y, ⟨hyS, hyF⟩, h⟩ ↦ h ▸ ⟨hmapS y hyS, by rw [hdist_sc y, hinf_sc y hyS, hyF]; ring⟩,
    fun ⟨hxS, hxF⟩ ↦ ?_⟩
  let y := f + r⁻¹ • (x - f)
  have hyS : y ∈ slicingPlane := by simp [y, mem_slicingPlane_iff, mem_slicingPlane_iff.mp hxS, hf2]
  have hfy : f + r • (y - f) = x := by
    dsimp [y]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul,
      add_sub_cancel]
  refine ⟨y, ⟨hyS, ?_⟩, hfy⟩
  have h1 := hdist_sc y; have h2 := hinf_sc y hyS; rw [hfy] at h1 h2
  rw [h1, h2, mul_left_comm κ r] at hxF; exact mul_left_cancel₀ hrpos.ne' hxF

/-- Unrestricted Section 6.4 similarity corollary: every focus-directrix taxicab conic section is
similar to a steep-line, steep-plane nondegenerate cone slice. -/
theorem exists_areSimilarSections_focusDirectrixConic
    {f : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hfS : f ∈ slicingPlane)
    {B₀ B₁ c : ℝ} (hB : (B₀, B₁) ≠ (0, 0))
    (hfL : f ∉ sliceAffineLine B₀ B₁ c) (κ : ℝ) :
    ∃ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      a 2 = 1 ∧ IsSteepLine a ∧ IsSteepPlane A ∧ IsNondegenerateCone A a ∧
      AreSimilarSections (taxicabCone a A κ ∩ slicingPlane)
        (focusDirectrixConic f (sliceAffineLine B₀ B₁ c) κ) := by
  obtain ⟨r, hr, v, a, A, ha2, has, hAs, hdeg, himg⟩ :=
    exists_taxicabCone_homothety_focusDirectrixConic hfS hB hfL κ
  refine ⟨a, A, ha2, has, hAs, hdeg, (areSimilarSections_of_translate v
    (S₂ := (translateEquiv v) '' (taxicabCone a A κ ∩ slicingPlane))
    fun x ↦ by simp [translateEquiv_apply]).trans ?_⟩
  rw [← himg]
  exact areSimilarSections_of_homothety f f hr
    (fun x ↦ by simp [homothetyEquiv_apply, smul_right_inj hr])

private lemma mem_largeOffset_parabola_iff {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    x ∈ focusDirectrixConic (mkVec3 0 0 1) (sliceAffineLine 1 0 10) 1 ↔
      x 2 = 1 ∧ |x 0| + |x 1| = |x 0 + 10| := by
  rw [mem_focusDirectrixConic_iff, mem_slicingPlane_iff]
  exact and_congr_right fun hx2 ↦ by
    rw [one_mul, dist_taxicab_fin3, infDist_sliceAffineLine (Or.inl one_ne_zero) hx2]; simp [hx2]

private lemma largeOffset_parabola_real_absurd {a0 a1 v0 v1 A0 A1 A2 : ℝ}
    (ha_abs : |a0| + |a1| < 1) (hAs : |A2| < max (|A0|) (|A1|))
    (hdeg : A0 * a0 + A1 * a1 + A2 ≠ 0)
    (hcone : ∀ x0 x1 : ℝ, |x0| + |x1| = |x0 + 10| →
      |x0 - v0 - a0| + |x1 - v1 - a1| =
        |A0 * (x0 - v0) + A1 * (x1 - v1) + A2| / max (|A0|) (|A1|)) : False := by
  set M : ℝ := max (|A0|) (|A1|)
  have hMpos : 0 < M := lt_of_le_of_lt (abs_nonneg A2) hAs
  have hA0_abs : M = |A0| := by
    by_contra hne
    have hlt : |A0| < M := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)
    have hden : 0 < 1 - |A0| / M := sub_pos.mpr ((div_lt_one hMpos).mpr hlt)
    let R : ℝ := |A1 * (10 - v1) + A2| / M + |v0 + a0| + |10 - v1 - a1| + |A0| * |v0| / M + 1
    let T1 : ℝ := max (|v0 + a0| + 1) (R / (1 - |A0| / M))
    have hT1 : 0 ≤ T1 := le_trans (by positivity) (le_max_left _ _)
    have heq := hcone T1 10 (by rw [abs_of_nonneg hT1, show |(10 : ℝ)| = 10 by norm_num,
      abs_of_nonneg (by linarith)])
    have hT1_ge0 : 0 ≤ T1 - v0 - a0 := by
      linarith [le_max_left (|v0 + a0| + 1) (R / (1 - |A0| / M)), le_abs_self (v0 + a0)]
    rw [abs_of_nonneg hT1_ge0] at heq
    have htri2 := abs_add_le (-(A0 * v0)) (A1 * (10 - v1) + A2)
    rw [abs_neg, abs_mul] at htri2
    have htri : |A0 * (T1 - v0) + A1 * (10 - v1) + A2| ≤
        |A0| * T1 + (|A0| * |v0| + |A1 * (10 - v1) + A2|) := by
      calc |A0 * (T1 - v0) + A1 * (10 - v1) + A2|
        _ = |A0 * T1 + (-(A0 * v0) + (A1 * (10 - v1) + A2))| := by ring_nf
        _ ≤ |A0 * T1| + |-(A0 * v0) + (A1 * (10 - v1) + A2)| := abs_add_le _ _
        _ ≤ |A0| * T1 + (|A0| * |v0| + |A1 * (10 - v1) + A2|) := by
          rw [abs_mul, abs_of_nonneg hT1]; exact add_le_add (le_refl _) htri2
    have hdiv : |A0 * (T1 - v0) + A1 * (10 - v1) + A2| / M ≤
        |A0| / M * T1 + |A0| * |v0| / M + |A1 * (10 - v1) + A2| / M := by
      rw [div_le_iff₀ hMpos, add_mul, add_mul, mul_right_comm _ T1,
        div_mul_cancel₀ _ hMpos.ne', div_mul_cancel₀ _ hMpos.ne', div_mul_cancel₀ _ hMpos.ne']
      linarith
    have hT1_ge : R ≤ T1 - (|A0| / M) * T1 := by
      have hmax : R / (1 - |A0| / M) ≤ T1 := le_max_right (|v0 + a0| + 1) (R / (1 - |A0| / M))
      rw [div_le_iff₀ hden] at hmax
      linarith
    have hle1 : T1 - v0 - a0 + |10 - v1 - a1| ≤
        |A0| / M * T1 + |A0| * |v0| / M + |A1 * (10 - v1) + A2| / M := heq ▸ hdiv
    dsimp [R] at hT1_ge
    linarith [hle1, hT1_ge, le_abs_self (v0 + a0), abs_nonneg (10 - v1 - a1)]
  have hA0 : A0 ≠ 0 := abs_pos.mp (hA0_abs ▸ hMpos)
  let m := A1 / A0; let b := A2 / A0
  let yv := -v1 - a1; let u0 := -v0 - a0; let C := a0 + m * a1 + b
  have hm_le : |m| ≤ 1 := by
    dsimp [m]; rw [abs_div, div_le_one (hA0_abs ▸ hMpos), ← hA0_abs]; exact le_max_right _ _
  have hb_lt : |b| < 1 := by
    dsimp [b]; rw [abs_div, div_lt_one (hA0_abs ▸ hMpos), ← hA0_abs]; exact hAs
  have hC_lt : |C| < 2 := (abs_add_le _ _).trans_lt (by
    have : |m * a1| ≤ |a1| := by rw [abs_mul]; nlinarith [abs_nonneg a1]
    linarith [abs_add_le a0 (m * a1)])
  have hC_ne : C ≠ 0 := fun h0 ↦ hdeg (by
    have hmul : A0 * C = A0 * a0 + A1 * a1 + A2 := by dsimp [C, m, b]; field_simp [hA0]
    rw [h0, mul_zero] at hmul; exact hmul.symm)
  have hcone_div : ∀ x0 x1 : ℝ, |x0| + |x1| = |x0 + 10| →
      |x0 - v0 - a0| + |x1 - v1 - a1| = |(x0 - v0) + m * (x1 - v1) + b| := fun x0 x1 hx ↦ by
    have heq := hcone x0 x1 hx
    have hid : A0 * (x0 - v0) + A1 * (x1 - v1) + A2 = A0 * ((x0 - v0) + m * (x1 - v1) + b) := by
      dsimp [m, b]; field_simp [hA0]
    rwa [hA0_abs, hid, abs_mul, mul_div_cancel_left₀ _ (abs_pos.mpr hA0).ne'] at heq
  have hasym : ∀ y0 : ℝ, |y0| = 10 → |y0 + yv| - m * (y0 + yv) = C := fun y0 hy0 ↦ by
    let t := max 0 (max (-u0 + 1) (|m * (y0 - v1) + b| + |v0| + 1))
    have ht0 : 0 ≤ t := le_max_left _ _
    have heq := hcone_div t y0 (by rw [abs_of_nonneg ht0, hy0, abs_of_nonneg (by linarith)])
    have hu_le : -u0 + 1 ≤ t :=
      (le_max_left (-u0 + 1) (|m * (y0 - v1) + b| + |v0| + 1)).trans (le_max_right 0 _)
    have hm_le_t : |m * (y0 - v1) + b| + |v0| + 1 ≤ t :=
      (le_max_right (-u0 + 1) (|m * (y0 - v1) + b| + |v0| + 1)).trans (le_max_right 0 _)
    have h1 : 0 ≤ t - v0 - a0 := by dsimp [u0] at hu_le; linarith
    have h2 : 0 ≤ t - v0 + m * (y0 - v1) + b := by
      linarith [hm_le_t, neg_abs_le (m * (y0 - v1) + b), le_abs_self v0]
    rw [abs_of_nonneg h1, abs_of_nonneg h2, show y0 - v1 - a1 = y0 + yv by dsimp [yv]; ring,
      add_assoc (t - v0) (m * (y0 - v1)) b,
      show m * (y0 - v1) + b = m * (y0 + yv) + (C - a0) by dsimp [yv, C]; ring] at heq
    linarith
  have hpos10 := hasym 10 (by norm_num); have hneg10 := hasym (-10) (by norm_num)
  have hm_lt1 : |m| < 1 := lt_of_le_of_ne hm_le fun hm1 ↦ by
    rcases (abs_eq zero_le_one).mp hm1 with h | h <;> rw [h] at hpos10 hneg10
    · rcases le_total 0 (10 + yv) with h1 | h1
      · rw [abs_of_nonneg h1] at hpos10; exact hC_ne (by linarith)
      · rw [abs_of_nonpos h1] at hpos10; rw [abs_of_nonpos (by linarith)] at hneg10; linarith
    · rcases le_total 0 (-10 + yv) with h2 | h2
      · rw [abs_of_nonneg h2] at hneg10; rw [abs_of_nonneg (by linarith)] at hpos10; linarith
      · rw [abs_of_nonpos h2] at hneg10; exact hC_ne (by linarith)
  have hz1 : 0 < 10 + yv := by
    by_contra hle; push Not at hle
    rw [abs_of_nonpos hle] at hpos10; rw [abs_of_nonpos (by linarith)] at hneg10
    linarith [abs_lt.mp hm_lt1]
  have hz2 : -10 + yv < 0 := by
    by_contra hge; push Not at hge
    rw [abs_of_pos hz1] at hpos10; rw [abs_of_nonneg hge] at hneg10
    linarith [abs_lt.mp hm_lt1]
  rw [abs_of_pos hz1] at hpos10; rw [abs_of_neg hz2] at hneg10
  have hy_val : yv = 10 * m := by
    have : 2 * (yv - 10 * m) = (10 + yv - m * (10 + yv)) - (-(-10 + yv) - m * (-10 + yv)) := by
      ring
    linarith
  have hmC : m * yv + C = 10 := by
    have : (1 - m) * (10 + 10 * m) = 10 * (1 - m ^ 2) := by ring
    rw [hy_val] at hpos10 ⊢; linarith
  have hm_sq : 4 / 5 < m ^ 2 := by
    have : C < 2 := (le_abs_self C).trans_lt hC_lt; rw [hy_val] at hmC; nlinarith
  have hm10_val : m * (-v1) + b = 10 - a0 := by
    have hCm : C = 10 - m * yv := by linarith
    dsimp [C, yv] at hCm; linarith
  have hu0_nn : 0 ≤ u0 := by
    have heq0 := hcone_div 0 10 (by norm_num)
    have hid0 : (0 - v0) + m * (10 - v1) + b = u0 + (10 + yv) := by
      calc (0 - v0) + m * (10 - v1) + b = (-v0) + (m * (-v1) + b) + 10 * m := by ring
        _ = u0 + (10 + yv) := by rw [hm10_val, hy_val]; dsimp [u0]; ring
    rw [hid0, show 0 - v0 - a0 = u0 by dsimp [u0]; ring,
      show 10 - v1 - a1 = 10 + yv by dsimp [yv]; ring, abs_of_pos hz1] at heq0
    rcases le_total 0 u0 with hu | hu
    · exact hu
    · rcases le_total 0 (u0 + (10 + yv)) with hz | hz <;>
        [rw [abs_of_nonpos hu, abs_of_nonneg hz] at heq0;
         rw [abs_of_nonpos hu, abs_of_nonpos hz] at heq0] <;> linarith
  have h8_eq : ∀ y8 : ℝ, |y8| = 8 → |-1 + u0| + |y8 + yv| = u0 + 9 + m * y8 := fun y8 hy8 ↦ by
    have heq := hcone_div (-1) y8 (by
      rw [show (-1 : ℝ) + 10 = 9 by norm_num, abs_of_neg (by norm_num),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9), hy8]; norm_num)
    have hid8 : (-1 - v0) + m * (y8 - v1) + b = u0 + 9 + m * y8 := by
      calc (-1 - v0) + m * (y8 - v1) + b = (-v0 - 1) + (m * (-v1) + b) + m * y8 := by ring
        _ = u0 + 9 + m * y8 := by rw [hm10_val]; dsimp [u0]; ring
    have hpos_r : 0 ≤ u0 + 9 + m * y8 := by
      have : |m * y8| ≤ 8 := by rw [abs_mul, hy8]; nlinarith [abs_lt.mp hm_lt1]
      linarith [neg_abs_le (m * y8)]
    rwa [hid8, abs_of_nonneg hpos_r, show -1 - v0 - a0 = -1 + u0 by dsimp [u0]; ring,
      show y8 - v1 - a1 = y8 + yv by dsimp [yv]; ring] at heq
  have hp8 := h8_eq 8 (by norm_num); have hm8 := h8_eq (-8) (by norm_num)
  have hy_big : 8 < |yv| := by
    rw [← sq_abs m] at hm_sq; rw [hy_val, abs_mul, show |(10 : ℝ)| = 10 by norm_num]
    nlinarith [abs_nonneg m]
  have hm_abs := abs_lt.mp hm_lt1
  rcases le_total 0 yv with hy_p | hy_n
  · have : 8 < yv := by rwa [abs_of_nonneg hy_p] at hy_big
    rw [abs_of_pos (by linarith : 0 < 8 + yv)] at hp8
    rw [abs_of_pos (by linarith : 0 < -8 + yv)] at hm8
    linarith [hm_abs.1, hm_abs.2]
  · have : yv < -8 := by linarith [abs_of_nonpos hy_n]
    rw [abs_of_neg (by linarith : 8 + yv < 0)] at hp8
    rw [abs_of_neg (by linarith : -8 + yv < 0)] at hm8
    linarith [hm_abs.1, hm_abs.2]

/-- Sharpness of the focus-directrix offset condition for pure translation: for `f = (0, 0, 1)`
and `L = sliceAffineLine 1 0 10` (`κ = 1`), no steep-line, steep-plane nondegenerate cone slice
translates onto `focusDirectrixConic f L 1`. -/
theorem not_exists_taxicabCone_translate_focusDirectrixConic_of_large_offset :
    ¬ ∃ v a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      a 2 = 1 ∧ IsSteepLine a ∧ IsSteepPlane A ∧ IsNondegenerateCone A a ∧
      (translateEquiv v) '' (taxicabCone a A 1 ∩ slicingPlane) =
        focusDirectrixConic (mkVec3 0 0 1) (sliceAffineLine 1 0 10) 1 := by
  rintro ⟨v, a, A, ha2, has, hAs, hdeg, himg⟩
  have ha_abs : |a 0| + |a 1| < 1 := (isSteepLine_iff_of_z_eq_one ha2).mp has
  have hMxy : planeMaxNorm A = max (|A 0|) (|A 1|) := by
    rw [planeMaxNorm_def]; have h2 := hAs.2
    rcases le_total (|A 0|) (|A 1|) with h | h
    · rw [max_eq_right h] at h2 ⊢; rw [max_eq_left h2.le, max_eq_right h]
    · rw [max_eq_left h] at h2 ⊢; rw [max_eq_left (max_le h h2.le)]
  have hdeg' : A 0 * a 0 + A 1 * a 1 + A 2 ≠ 0 := by
    have h0 := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
    rwa [coneLinearVal_def, ha2, mul_one] at h0
  refine largeOffset_parabola_real_absurd (v0 := v 0) (v1 := v 1) ha_abs hAs.2 hdeg'
    fun x0 x1 hx ↦ ?_
  have hx_mem : mkVec3 x0 x1 1 ∈ focusDirectrixConic (mkVec3 0 0 1) (sliceAffineLine 1 0 10) 1 :=
    mem_largeOffset_parabola_iff.mpr ⟨rfl, by simpa using hx⟩
  obtain ⟨y, hy, hyx⟩ := himg.symm ▸ hx_mem
  have hm : mkVec3 x0 x1 1 - v ∈ taxicabCone a A 1 ∩ slicingPlane := by
    simpa [translateEquiv_apply, ← hyx] using hy
  have h1 := mem_taxicabCone_iff.mp hm.1
  rw [infDist_taxicabLine_eq_dist_of_steepOrTrans ha2 ha_abs.le hm.2,
    infDist_taxicabPlane_eq_div_planeMaxNorm hAs.1, one_mul, dist_taxicab_fin3,
    mem_slicingPlane_iff.mp hm.2, ha2, sub_self, abs_zero, add_zero] at h1
  simpa [coneLinearVal_def, mem_slicingPlane_iff.mp hm.2, hMxy, PiLp.sub_apply,
    mkVec3_zero, mkVec3_one] using h1

end FocusDirectrixSimilarity
section SymmetryHelpers

/-- Signed coordinate-permutation linear isometry of `(ℝ³, d)` on the slicing plane. -/
noncomputable def sliceCoordMap (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  signedPermLinearIsometryEquiv σ ε

/-- Definitional unfolding for `sliceCoordMap`. -/
theorem sliceCoordMap_def (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) :
    sliceCoordMap σ ε = signedPermLinearIsometryEquiv σ ε := by rfl

/-- Coordinate evaluation of `sliceCoordMap`. -/
@[simp]
theorem sliceCoordMap_apply (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (i : Fin 3) :
    sliceCoordMap σ ε x i = (ε (σ.symm i) : ℝ) * x (σ.symm i) := by
  rw [sliceCoordMap_def, signedPermLinearIsometryEquiv_apply]

/-- A signed coordinate permutation fixing coordinate `2` with sign `+1` preserves `slicingPlane`.
-/
theorem sliceCoordMap_slicingPlane {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ}
    (hσ : σ 2 = 2) (hε : ε 2 = 1) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    sliceCoordMap σ ε x ∈ slicingPlane ↔ x ∈ slicingPlane := by
  rw [mem_slicingPlane_iff, mem_slicingPlane_iff, sliceCoordMap_apply,
    σ.symm_apply_eq.mpr hσ.symm, hε]; simp

/-- `coneLinearVal` is invariant under simultaneous action of `sliceCoordMap σ ε`. -/
theorem coneLinearVal_sliceCoordMap (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ)
    (A x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    coneLinearVal (sliceCoordMap σ ε A) (sliceCoordMap σ ε x) = coneLinearVal A x := by
  rw [coneLinearVal_def, coneLinearVal_def, ← Fin.sum_univ_three (fun i ↦ _ * _),
    ← Fin.sum_univ_three (fun i ↦ A i * x i)]
  refine Finset.sum_equiv σ.symm (fun _ ↦ by simp) fun j _ ↦ ?_
  simp only [sliceCoordMap_apply]
  have hsq : (ε (σ.symm j) : ℝ) * (ε (σ.symm j) : ℝ) = 1 := by
    cases Int.units_eq_one_or (ε (σ.symm j)) <;> simp_all
  calc (ε (σ.symm j) : ℝ) * A (σ.symm j) * ((ε (σ.symm j) : ℝ) * x (σ.symm j))
    _ = ((ε (σ.symm j) : ℝ) * (ε (σ.symm j) : ℝ)) * (A (σ.symm j) * x (σ.symm j)) := by ring
    _ = A (σ.symm j) * x (σ.symm j) := by rw [hsq, one_mul]

/-- Linear isometry equivalences preserve `Metric.infDist` to any set. -/
theorem infDist_image_linearIsometryEquiv
    (Φ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    Metric.infDist (Φ x) (Φ '' T) = Metric.infDist x T := by
  have hed : Metric.infEDist (Φ x) (Φ '' T) = Metric.infEDist x T := by
    refine le_antisymm ?_ ?_ <;> rw [Metric.le_infEDist]
    · intro y hy; exact (Metric.infEDist_le_edist_of_mem (mem_image_of_mem Φ hy)).trans_eq
        (by rw [edist_dist, edist_dist, Φ.dist_map])
    · rintro _ ⟨y, hy, rfl⟩; exact (Metric.infEDist_le_edist_of_mem hy).trans_eq
        (by rw [edist_dist, edist_dist, Φ.dist_map])
  rw [Metric.infDist, Metric.infDist, hed]

/-- Equivariance of `taxicabCone` under `sliceCoordMap`. -/
theorem sliceCoordMap_taxicabCone (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ)
    (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    sliceCoordMap σ ε x ∈ taxicabCone (sliceCoordMap σ ε a) (sliceCoordMap σ ε A) κ ↔
      x ∈ taxicabCone a A κ := by
  let Φ := sliceCoordMap σ ε
  have hline : Φ '' taxicabLine a = taxicabLine (Φ a) := by
    ext y; simp only [mem_image, mem_taxicabLine_iff, linePoint_def]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, map_smul Φ t a⟩
    · rintro ⟨t, rfl⟩; exact ⟨t • a, ⟨t, rfl⟩, map_smul Φ t a⟩
  have hplane : Φ '' taxicabPlane A = taxicabPlane (Φ A) := by
    ext y; simp only [mem_image, mem_taxicabPlane_iff, ← coneLinearVal_def]
    constructor
    · rintro ⟨z, hz, rfl⟩; rwa [coneLinearVal_sliceCoordMap]
    · intro hy; refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      rw [← coneLinearVal_sliceCoordMap σ ε A (Φ.symm y), Φ.apply_symm_apply]; exact hy
  rw [mem_taxicabCone_iff, mem_taxicabCone_iff, ← hline, ← hplane,
    infDist_image_linearIsometryEquiv, infDist_image_linearIsometryEquiv]

/-- Image of a cone slice `taxicabCone a A κ ∩ slicingPlane` under `sliceCoordMap`. -/
theorem sliceCoordMap_taxicabCone_inter (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ)
    (hσ : σ 2 = 2) (hε : ε 2 = 1) (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) :
    taxicabCone (sliceCoordMap σ ε a) (sliceCoordMap σ ε A) κ ∩ slicingPlane =
      (sliceCoordMap σ ε) '' (taxicabCone a A κ ∩ slicingPlane) := by
  let Φ := sliceCoordMap σ ε
  ext x; simp only [mem_inter_iff, mem_image]
  refine ⟨fun ⟨hxC, hxS⟩ ↦ ⟨Φ.symm x, ⟨?_, ?_⟩, Φ.apply_symm_apply x⟩,
    fun ⟨y, ⟨hyC, hyS⟩, h⟩ ↦ h ▸ ⟨(sliceCoordMap_taxicabCone _ _ _ _ _ _).mpr hyC,
      (sliceCoordMap_slicingPlane hσ hε y).mpr hyS⟩⟩
  · rw [← sliceCoordMap_taxicabCone σ ε a A κ, Φ.apply_symm_apply]; exact hxC
  · rw [← sliceCoordMap_slicingPlane hσ hε (Φ.symm x), Φ.apply_symm_apply]; exact hxS

/-- `sliceCoordMap` preserves `IsNondegenerateCone`. -/
theorem sliceCoordMap_nondeg (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ)
    (A a : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsNondegenerateCone (sliceCoordMap σ ε A) (sliceCoordMap σ ε a) ↔ IsNondegenerateCone A a := by
  rw [isNondegenerateCone_iff_coneLinearVal_ne_zero,
    isNondegenerateCone_iff_coneLinearVal_ne_zero, coneLinearVal_sliceCoordMap]

end SymmetryHelpers
section TwoFociEllipse

/-- A point `p ∈ T` is an extreme point of `T` if it does not lie on any open line segment
between two distinct points of `T`. -/
def IsExtremePoint (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)))
    (p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : Prop :=
  p ∈ T ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → p ∉ openSegment ℝ u v

/-- Definitional unfolding for `IsExtremePoint`. -/
theorem isExtremePoint_def (T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)))
    (p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    IsExtremePoint T p ↔ p ∈ T ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → p ∉ openSegment ℝ u v := by rfl

/-- A point on `segment ℝ u v` distinct from both endpoints lies in `openSegment ℝ u v`. -/
theorem openSegment_of_mem_segment_ne {p u v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hp : p ∈ segment ℝ u v) (hpu : p ≠ u) (hpv : p ≠ v) :
    p ∈ openSegment ℝ u v := by
  rcases (segment_eq_image ℝ u v ▸ hp) with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  refine ⟨1 - θ, θ, sub_pos.mpr (lt_of_le_of_ne hθ1 fun h1 ↦ hpv (by simp [h1])),
    lt_of_le_of_ne hθ0 fun h0 ↦ hpu (by simp [← h0]), by ring, by module⟩

/-- An extreme point `p = u + t • d` (`0 ≤ t`) lying on a closed ray contained in `T` must
either sit at the base point (`t = 0`) or have zero ray direction (`d = 0`). -/
theorem not_extreme_of_ray {T : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))}
    {p u d : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (hp : IsExtremePoint T p)
    {t : ℝ} (ht0 : 0 ≤ t) (hpt : p = u + t • d) (hsub : ∀ s : ℝ, 0 ≤ s → u + s • d ∈ T) :
    t = 0 ∨ d = 0 := by
  by_contra h; push Not at h
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h.1)
  have hu' : u + (t / 2) • d ∈ T := hsub (t / 2) (by linarith)
  have hv' : u + (2 * t) • d ∈ T := hsub (2 * t) (by linarith)
  have huv' : u + (t / 2) • d ≠ u + (2 * t) • d := fun heq ↦ by
    have hsm : (3 * t / 2 : ℝ) • d = 0 := by
      have : (u + (2 * t) • d) - (u + (t / 2) • d) = 0 := sub_eq_zero.mpr heq.symm
      rwa [show (u + (2 * t) • d) - (u + (t / 2) • d) = (3 * t / 2 : ℝ) • d by module] at this
    rcases smul_eq_zero.mp hsm with h0 | h0
    · linarith
    · exact h.2 h0
  exact absurd ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by rw [hpt]; module⟩
    (hp.2 _ hu' _ hv' huv')

private lemma exists_extreme_eq_nonhorizontalVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hp : IsExtremePoint (taxicabCone a A κ ∩ slicingPlane) p) :
    ∃ (i : Fin 3) (s : Bool), IsActiveRefLine a i ∧ IsFiniteVertex a A κ i s ∧
      p = nonhorizontalVertex a A κ i s := by
  have hp_mem := hp.1
  rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg] at hp_mem
  rcases hp_mem with ((⟨i, s, hact, hfin, rfl⟩ | hseg) | hcomp) | hray
  · exact ⟨i, s, hact, hfin, rfl⟩
  · simp only [mem_iUnion] at hseg; obtain ⟨⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩, hadj, hp_seg⟩ := hseg
    obtain ⟨hf1, hf2, _, _, _, hadj_r, _⟩ := hadj
    have hv1 : nonhorizontalVertex a A κ i₁ s₁ ∈ taxicabCone a A κ ∩ slicingPlane :=
      ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj_r.1 hdeg hf1,
        nonhorizontalVertex_mem_slicingPlane ha2 κ i₁ s₁⟩
    have hv2 : nonhorizontalVertex a A κ i₂ s₂ ∈ taxicabCone a A κ ∩ slicingPlane :=
      ⟨nonhorizontalVertex_mem_taxicabCone ha2 hA hκ hadj_r.2.1 hdeg hf2,
        nonhorizontalVertex_mem_slicingPlane ha2 κ i₂ s₂⟩
    by_cases hp1 : p = nonhorizontalVertex a A κ i₁ s₁
    · exact ⟨i₁, s₁, hadj_r.1, hf1, hp1⟩
    by_cases hp2 : p = nonhorizontalVertex a A κ i₂ s₂
    · exact ⟨i₂, s₂, hadj_r.2.1, hf2, hp2⟩
    have hne : nonhorizontalVertex a A κ i₁ s₁ ≠ nonhorizontalVertex a A κ i₂ s₂ := fun heq ↦ by
      rw [heq, segment_same, mem_singleton_iff] at hp_seg; exact hp2 hp_seg
    exact absurd (openSegment_of_mem_segment_ne hp_seg hp1 hp2) (hp.2 _ hv1 _ hv2 hne)
  · simp only [mem_iUnion] at hcomp; obtain ⟨⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩, hanti, hp_comp⟩ := hcomp
    obtain ⟨d₁, d₂, hadj_r, _⟩ := hanti.2.2.2
    rw [complementaryRays_def, mem_union, mem_closedRay_iff, mem_closedRay_iff] at hp_comp
    rcases hp_comp with ⟨t, ht0, hpt⟩ | ⟨t, ht0, hpt⟩
    · have h0 := not_extreme_of_ray hp ht0 hpt fun s hs0 ↦ by
        rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hanti, Or.inl ⟨s, hs0, rfl⟩⟩⟩))
      rcases h0 with rfl | hd0 <;> [rw [zero_smul, add_zero] at hpt; rw [hd0, smul_zero,
        add_zero] at hpt] <;> exact ⟨i₁, s₁, hadj_r.1, hanti.1, hpt⟩
    · have h0 := not_extreme_of_ray hp ht0 hpt fun s hs0 ↦ by
        rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hanti, Or.inr ⟨s, hs0, rfl⟩⟩⟩))
      rcases h0 with rfl | hd0 <;> [rw [zero_smul, add_zero] at hpt; rw [hd0, smul_zero,
        add_zero] at hpt] <;> exact ⟨i₂, s₂, hadj_r.2.1, hanti.2.1, hpt⟩
  · simp only [mem_iUnion] at hray
    obtain ⟨⟨⟨i₁, s₁, d₁⟩, ⟨j₂, d₂⟩⟩, hinf_r, hp_ray⟩ := hray
    rw [mem_closedRay_iff] at hp_ray; obtain ⟨t, ht0, hpt⟩ := hp_ray
    have h0 := not_extreme_of_ray hp ht0 hpt fun s hs0 ↦ by
      rw [taxicabCone_inter_slicingPlane_eq ha2 hA hκ hdeg]
      exact Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hinf_r, s, hs0, rfl⟩⟩)
    rcases h0 with rfl | hd0 <;> [rw [zero_smul, add_zero] at hpt; rw [hd0, smul_zero,
      add_zero] at hpt] <;> exact ⟨i₁, s₁, hinf_r.2.2.1.1, hinf_r.1, hpt⟩

private lemma openSegment_coord_eq_of_le {a b u v f p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpf : p = f) (hle : a * |u - f| + b * |v - f| ≤ |p - f|) : u = f ∧ v = f := by
  rw [hpf, sub_self, abs_zero] at hle
  have hz : a * |u - f| + b * |v - f| = 0 := le_antisymm hle (by positivity)
  have ha0 : |u - f| = 0 := by nlinarith [abs_nonneg (u - f), abs_nonneg (v - f)]
  have hb0 : |v - f| = 0 := by nlinarith [abs_nonneg (u - f), abs_nonneg (v - f)]
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ha0), sub_eq_zero.mp (abs_eq_zero.mp hb0)⟩
private lemma ellipse_openSegment_coord_eq {f₁ f₂ p u v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c : ℝ}
    (hp : p ∈ twoFociEllipse f₁ f₂ c) (hu : u ∈ twoFociEllipse f₁ f₂ c)
    (hv : v ∈ twoFociEllipse f₁ f₂ c) (hseg : p ∈ openSegment ℝ u v) :
    (p 0 = f₁ 0 → u 0 = f₁ 0 ∧ v 0 = f₁ 0) ∧
    (p 0 = f₂ 0 → u 0 = f₂ 0 ∧ v 0 = f₂ 0) ∧
    (p 1 = f₁ 1 → u 1 = f₁ 1 ∧ v 1 = f₁ 1) ∧
    (p 1 = f₂ 1 → u 1 = f₂ 1 ∧ v 1 = f₂ 1) := by
  obtain ⟨a, b, ha0, hb0, hab, hcomb⟩ := hseg
  have h_le : ∀ (f_i : ℝ) (k : Fin 3), |p k - f_i| ≤ a * |u k - f_i| + b * |v k - f_i| :=
    fun f_i k ↦ by
      have hk : p k = a * u k + b * v k := by rw [← hcomb]; simp [PiLp.add_apply, PiLp.smul_apply]
      calc |p k - f_i| = |a * (u k - f_i) + b * (v k - f_i)| := by
            rw [hk, show a * u k + b * v k - f_i = a * u k + b * v k - (a + b) * f_i by
              rw [hab, one_mul]]; ring_nf
        _ ≤ |a * (u k - f_i)| + |b * (v k - f_i)| := abs_add_le _ _
        _ = a * |u k - f_i| + b * |v k - f_i| := by
            rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hb0]
  have hp_eq := hp.2; have hu_eq := hu.2; have hv_eq := hv.2
  simp only [dist_taxicab_fin3, mem_slicingPlane_iff.mp hp.1, mem_slicingPlane_iff.mp hu.1,
    mem_slicingPlane_iff.mp hv.1] at hp_eq hu_eq hv_eq
  have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have h2_1 : |1 - f₁ 2| = a * |1 - f₁ 2| + b * |1 - f₁ 2| := by rw [← add_mul, hab, one_mul]
  have h2_2 : |1 - f₂ 2| = a * |1 - f₂ 2| + b * |1 - f₂ 2| := by rw [← add_mul, hab, one_mul]
  have htot : a * (|u 0 - f₁ 0| + |u 1 - f₁ 1| + |1 - f₁ 2| +
      (|u 0 - f₂ 0| + |u 1 - f₂ 1| + |1 - f₂ 2|)) +
      b * (|v 0 - f₁ 0| + |v 1 - f₁ 1| + |1 - f₁ 2| +
      (|v 0 - f₂ 0| + |v 1 - f₂ 1| + |1 - f₂ 2|)) =
      |p 0 - f₁ 0| + |p 1 - f₁ 1| + |1 - f₁ 2| +
      (|p 0 - f₂ 0| + |p 1 - f₂ 1| + |1 - f₂ 2|) := by rw [hu_eq, hv_eq, hp_eq, hsum]
  exact ⟨
    fun h ↦ openSegment_coord_eq_of_le ha0 hb0 h
      (by linarith [htot, h2_1, h2_2, h_le (f₁ 1) 1, h_le (f₂ 0) 0, h_le (f₂ 1) 1]),
    fun h ↦ openSegment_coord_eq_of_le ha0 hb0 h
      (by linarith [htot, h2_1, h2_2, h_le (f₁ 0) 0, h_le (f₁ 1) 1, h_le (f₂ 1) 1]),
    fun h ↦ openSegment_coord_eq_of_le ha0 hb0 h
      (by linarith [htot, h2_1, h2_2, h_le (f₁ 0) 0, h_le (f₂ 0) 0, h_le (f₂ 1) 1]),
    fun h ↦ openSegment_coord_eq_of_le ha0 hb0 h
      (by linarith [htot, h2_1, h2_2, h_le (f₁ 0) 0, h_le (f₁ 1) 1, h_le (f₂ 0) 0])⟩
private lemma sum_two_abs_eq_iff {x₁ x₂ D y : ℝ} (hD : |x₁ - x₂| < D) :
    |y - x₁| + |y - x₂| = D ↔
      y = min x₁ x₂ - (D - |x₁ - x₂|) / 2 ∨ y = max x₁ x₂ + (D - |x₁ - x₂|) / 2 := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [add_comm, min_comm, max_comm, abs_sub_comm x₁ x₂]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hD ⊢
  rw [min_eq_left hle, max_eq_right hle]
  have he : 0 < (D - -(x₁ - x₂)) / 2 := by linarith
  rcases le_total y x₁ with hy1 | hy1 <;> rcases le_total y x₂ with hy2 | hy2
  · rw [abs_of_nonpos (sub_nonpos.mpr hy1), abs_of_nonpos (sub_nonpos.mpr hy2)]
    exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hy1), abs_of_nonneg (sub_nonneg.mpr hy2)]
    exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ by rcases h with h | h <;> exfalso <;> linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonpos (sub_nonpos.mpr hy2)]
    exact ⟨fun h ↦ by exfalso; linarith, fun h ↦ by rcases h with h | h <;> exfalso <;> linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonneg (sub_nonneg.mpr hy2)]
    exact ⟨fun h ↦ Or.inr (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
private lemma openSegment_two_point_absurd {u v p lo hi : ℝ} (hlo : lo < hi)
    (hu : u = lo ∨ u = hi) (hv : v = lo ∨ v = hi) (hp : p = lo ∨ p = hi)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hcomb : a * u + b * v = p) :
    u = v := by
  have hsub : ∀ x y z : ℝ, a * x + b * y = z → a * (x - z) + b * (y - z) = 0 := fun x y z h ↦ by
    calc a * (x - z) + b * (y - z) = (a * x + b * y) - (a + b) * z := by ring
      _ = z - 1 * z := by rw [h, hab]
      _ = 0 := by ring
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hp with rfl | rfl <;>
    first | rfl | exact False.elim (by
      have := hsub _ _ _ hcomb
      nlinarith [mul_pos ha (sub_pos.mpr hlo), mul_pos hb (sub_pos.mpr hlo)])
private lemma twoFociEllipse_extreme_of_eq_coord {f₁ f₂ p : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane) (hc : dist f₁ f₂ < c)
    (hp : p ∈ twoFociEllipse f₁ f₂ c)
    (hcoord : p 0 = f₁ 0 ∨ p 0 = f₂ 0 ∨ p 1 = f₁ 1 ∨ p 1 = f₂ 1) :
    IsExtremePoint (twoFociEllipse f₁ f₂ c) p := by
  refine ⟨hp, fun u hu v hv huv hseg ↦ huv ?_⟩
  have hce := ellipse_openSegment_coord_eq hp hu hv hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hf12 : f₁ 2 = 1 := mem_slicingPlane_iff.mp hf₁
  have hf22 : f₂ 2 = 1 := mem_slicingPlane_iff.mp hf₂
  have hdist : dist f₁ f₂ = |f₁ 0 - f₂ 0| + |f₁ 1 - f₂ 1| := by
    rw [dist_taxicab_fin3, hf12, hf22, sub_self, abs_zero, add_zero]
  have solve_const : ∀ (k : Fin 3) (hk01 : k = 0 ∨ k = 1) (x₀ : ℝ) (hu_k : u k = x₀)
      (hv_k : v k = x₀) (hD : |f₁ (1 - k) - f₂ (1 - k)| < c - |f₁ k - f₂ k|)
      (hs : ∀ w ∈ twoFociEllipse f₁ f₂ c, w k = x₀ →
        |w (1 - k) - f₁ (1 - k)| + |w (1 - k) - f₂ (1 - k)| = c - |f₁ k - f₂ k|),
      u = v := fun k hk01 x₀ hu_k hv_k hD hs ↦ by
    have hcomb_k : ∀ j : Fin 3, a * u j + b * v j = p j := fun j ↦ by
      rw [← hcomb]; simp [PiLp.add_apply, PiLp.smul_apply]
    have hp_k : p k = x₀ := by rw [← hcomb_k k, hu_k, hv_k, ← add_mul, hab, one_mul]
    have hlt : min (f₁ (1 - k)) (f₂ (1 - k)) -
        (c - |f₁ k - f₂ k| - |f₁ (1 - k) - f₂ (1 - k)|) / 2 <
        max (f₁ (1 - k)) (f₂ (1 - k)) +
        (c - |f₁ k - f₂ k| - |f₁ (1 - k) - f₂ (1 - k)|) / 2 := by
      linarith [min_le_left (f₁ (1 - k)) (f₂ (1 - k)), le_max_left (f₁ (1 - k)) (f₂ (1 - k))]
    have hk' : u (1 - k) = v (1 - k) := openSegment_two_point_absurd hlt
      ((sum_two_abs_eq_iff hD).mp (hs u hu hu_k)) ((sum_two_abs_eq_iff hD).mp (hs v hv hv_k))
      ((sum_two_abs_eq_iff hD).mp (hs p hp hp_k)) ha hb hab (hcomb_k (1 - k))
    rcases hk01 with rfl | rfl <;> ext i <;> fin_cases i <;>
      first | exact hu_k.trans hv_k.symm | exact hk' |
        exact (mem_slicingPlane_iff.mp hu.1).trans (mem_slicingPlane_iff.mp hv.1).symm
  have h0_sum : ∀ {w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {x₀ : ℝ},
      w ∈ twoFociEllipse f₁ f₂ c → (x₀ = f₁ 0 ∨ x₀ = f₂ 0) → w 0 = x₀ →
      |w 1 - f₁ 1| + |w 1 - f₂ 1| = c - |f₁ 0 - f₂ 0| := fun hw hx₀ hw0 ↦ by
    have h2 := hw.2
    rw [dist_taxicab_fin3, dist_taxicab_fin3, mem_slicingPlane_iff.mp hw.1, hf12, hf22, sub_self,
      abs_zero, add_zero, hw0] at h2
    rcases hx₀ with rfl | rfl <;> simp only [sub_self, abs_zero, zero_add, add_zero] at h2 <;>
      linarith [abs_sub_comm (f₁ 0) (f₂ 0)]
  have h1_sum : ∀ {w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {y₀ : ℝ},
      w ∈ twoFociEllipse f₁ f₂ c → (y₀ = f₁ 1 ∨ y₀ = f₂ 1) → w 1 = y₀ →
      |w 0 - f₁ 0| + |w 0 - f₂ 0| = c - |f₁ 1 - f₂ 1| := fun hw hy₀ hw1 ↦ by
    have h2 := hw.2
    rw [dist_taxicab_fin3, dist_taxicab_fin3, mem_slicingPlane_iff.mp hw.1, hf12, hf22, sub_self,
      abs_zero, add_zero, hw1] at h2
    rcases hy₀ with rfl | rfl <;> simp only [sub_self, abs_zero, add_zero] at h2 <;>
      linarith [abs_sub_comm (f₁ 1) (f₂ 1)]
  rcases hcoord with hp0 | hp0 | hp1 | hp1
  · obtain ⟨hu0, hv0⟩ := hce.1 hp0
    exact solve_const 0 (Or.inl rfl) (f₁ 0) hu0 hv0 (by simpa using by linarith)
      fun w hw hw0 ↦ by simpa using h0_sum hw (Or.inl rfl) hw0
  · obtain ⟨hu0, hv0⟩ := hce.2.1 hp0
    exact solve_const 0 (Or.inl rfl) (f₂ 0) hu0 hv0 (by simpa using by linarith)
      fun w hw hw0 ↦ by simpa using h0_sum hw (Or.inr rfl) hw0
  · obtain ⟨hu1, hv1⟩ := hce.2.2.1 hp1
    exact solve_const 1 (Or.inr rfl) (f₁ 1) hu1 hv1 (by simpa using by linarith)
      fun w hw hw1 ↦ by simpa using h1_sum hw (Or.inl rfl) hw1
  · obtain ⟨hu1, hv1⟩ := hce.2.2.2 hp1
    exact solve_const 1 (Or.inr rfl) (f₂ 1) hu1 hv1 (by simpa using by linarith)
      fun w hw hw1 ↦ by simpa using h1_sum hw (Or.inr rfl) hw1
private lemma twoFociEllipse_ne_of_z_eq_one_generic {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c κ : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxne : f₁ 0 ≠ f₂ 0) (hyne : f₁ 1 ≠ f₂ 1) (hc : dist f₁ f₂ < c)
    (ha2 : a 2 = 1) (hA : A ≠ 0) (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    twoFociEllipse f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  intro heq
  have hf12 : f₁ 2 = 1 := mem_slicingPlane_iff.mp hf₁
  have hf22 : f₂ 2 = 1 := mem_slicingPlane_iff.mp hf₂
  have hdist : dist f₁ f₂ = |f₁ 0 - f₂ 0| + |f₁ 1 - f₂ 1| := by
    rw [dist_taxicab_fin3, hf12, hf22, sub_self, abs_zero, add_zero]
  let ex : ℝ := (c - dist f₁ f₂) / 2
  have hex : 0 < ex := by dsimp [ex]; linarith
  let ym := min (f₁ 1) (f₂ 1) - ex; let yM := max (f₁ 1) (f₂ 1) + ex
  let xm := min (f₁ 0) (f₂ 0) - ex; let xM := max (f₁ 0) (f₂ 0) + ex
  let P : Fin 8 → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
    | 0 => mkVec3 (f₁ 0) yM 1 | 1 => mkVec3 (f₁ 0) ym 1
    | 2 => mkVec3 (f₂ 0) yM 1 | 3 => mkVec3 (f₂ 0) ym 1
    | 4 => mkVec3 xM (f₁ 1) 1 | 5 => mkVec3 xm (f₁ 1) 1
    | 6 => mkVec3 xM (f₂ 1) 1 | 7 => mkVec3 xm (f₂ 1) 1
  have hPy : ∀ y0 ∈ ({yM, ym} : Set ℝ), |y0 - f₁ 1| + |y0 - f₂ 1| = c - |f₁ 0 - f₂ 0| := by
    intro y0 hy0; rw [sum_two_abs_eq_iff (by linarith : |f₁ 1 - f₂ 1| < c - |f₁ 0 - f₂ 0|)]
    rcases hy0 with rfl | rfl <;> [right; left] <;> [dsimp [yM, ex]; dsimp [ym, ex]] <;> linarith
  have hPx : ∀ x0 ∈ ({xM, xm} : Set ℝ), |x0 - f₁ 0| + |x0 - f₂ 0| = c - |f₁ 1 - f₂ 1| := by
    intro x0 hx0; rw [sum_two_abs_eq_iff (by linarith : |f₁ 0 - f₂ 0| < c - |f₁ 1 - f₂ 1|)]
    rcases hx0 with rfl | rfl <;> [right; left] <;> [dsimp [xM, ex]; dsimp [xm, ex]] <;> linarith
  have hP_ext : ∀ k : Fin 8, IsExtremePoint (twoFociEllipse f₁ f₂ c) (P k) := fun k ↦ by
    refine twoFociEllipse_extreme_of_eq_coord hf₁ hf₂ hc ⟨by fin_cases k <;> rfl, ?_⟩
      (by fin_cases k <;> simp [P])
    fin_cases k <;> simp only [P, dist_taxicab_fin3, mkVec3_zero, mkVec3_one, mkVec3_two,
      hf12, hf22, sub_self, abs_zero, add_zero, zero_add] <;>
      first
      | linarith [hPy yM (Or.inl rfl), abs_sub_comm (f₂ 0) (f₁ 0)]
      | linarith [hPy ym (Or.inr rfl), abs_sub_comm (f₂ 0) (f₁ 0)]
      | linarith [hPx xM (Or.inl rfl), abs_sub_comm (f₂ 1) (f₁ 1)]
      | linarith [hPx xm (Or.inr rfl), abs_sub_comm (f₂ 1) (f₁ 1)]
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    have h0 := congrArg (· 0) hij; have h1 := congrArg (· 1) hij
    fin_cases i <;> fin_cases j <;> simp only [P, mkVec3_zero, mkVec3_one] at h0 h1 <;>
      first | rfl | exact absurd h0 hxne | exact absurd h0.symm hxne |
        exact absurd h1 hyne | exact absurd h1.symm hyne |
        (exfalso; dsimp [xm, xM, ym, yM] at h0 h1;
          linarith [min_le_left (f₁ 0) (f₂ 0), min_le_right (f₁ 0) (f₂ 0),
            le_max_left (f₁ 0) (f₂ 0), le_max_right (f₁ 0) (f₂ 0), min_le_left (f₁ 1) (f₂ 1),
            min_le_right (f₁ 1) (f₂ 1), le_max_left (f₁ 1) (f₂ 1), le_max_right (f₁ 1) (f₂ 1)])
  have hmap : ∀ k : Fin 8, ∃ q : Fin 3 × Bool, nonhorizontalVertex a A κ q.1 q.2 = P k := fun k ↦ by
    have hex_k := hP_ext k; rw [heq] at hex_k
    obtain ⟨i, s, _, _, hpk⟩ := exists_extreme_eq_nonhorizontalVertex ha2 hA hκ hdeg hex_k
    exact ⟨(i, s), hpk.symm⟩
  choose g hg using hmap
  have hcard := Fintype.card_le_of_injective g fun i j hij ↦
    hP_inj ((hg i).symm.trans (by rw [hij]; exact hg j))
  simp at hcard

private def alignedHexX (x0 x1 r : ℝ) : Fin 6 → ℝ
  | 0 => x0 | 1 => x1 | 2 => x1 + r | 3 => x1 | 4 => x0 | 5 => x0 - r
private def alignedHexY (y0 r : ℝ) : Fin 6 → ℝ
  | 0 => y0 + r | 1 => y0 + r | 2 => y0 | 3 => y0 - r | 4 => y0 - r | 5 => y0
private lemma alignedHex_x_pair {x0 x1 r : ℝ} (hx : x0 < x1) (hr : 0 < r) {i j : Fin 6}
    (hij : i ≠ j) (heq : alignedHexX x0 x1 r i = alignedHexX x0 x1 r j) :
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> simp only [alignedHexX] at heq <;>
    first | exact absurd rfl hij | (exfalso; linarith) | decide
private lemma alignedHex_y_pair {y0 r : ℝ} (hr : 0 < r) {i j : Fin 6}
    (hij : i ≠ j) (heq : alignedHexY y0 r i = alignedHexY y0 r j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 5) ∨
    (i = 5 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> simp only [alignedHexY] at heq <;>
    first | exact absurd rfl hij | (exfalso; linarith) | decide
private lemma alignedHex_match_false {x0 x1 y0 r : ℝ} (hx : x0 < x1) (hr : 0 < r)
    {ψ : Fin 3 × Bool → Fin 6} (hψ : Function.Injective ψ)
    (hy01 : alignedHexY y0 r (ψ (0, true)) = alignedHexY y0 r (ψ (0, false)))
    (hx23 : alignedHexX x0 x1 r (ψ (1, true)) = alignedHexX x0 x1 r (ψ (1, false)))
    {a0 a1 tT tF : ℝ} (ha0 : a0 = alignedHexX x0 x1 r (ψ (1, true)))
    (ht0 : alignedHexX x0 x1 r (ψ (2, true)) = a0 + tT * a0)
    (ht1 : alignedHexY y0 r (ψ (2, true)) = a1 + tT * a1)
    (hf0 : alignedHexX x0 x1 r (ψ (2, false)) = a0 + tF * a0)
    (hf1 : alignedHexY y0 r (ψ (2, false)) = a1 + tF * a1) : False := by
  obtain ⟨k0, hk0⟩ : ∃ k, ψ (0, true) = k := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k, ψ (0, false) = k := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, ψ (1, true) = k := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ k, ψ (1, false) = k := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ k, ψ (2, true) = k := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ k, ψ (2, false) = k := ⟨_, rfl⟩
  have hne : ∀ {q₁ q₂ : Fin 3 × Bool} {u v : Fin 6},
      q₁ ≠ q₂ → ψ q₁ = u → ψ q₂ = v → u ≠ v := fun hq hu hv ↦ hu ▸ hv ▸ hψ.ne hq
  rw [hk0, hk1] at hy01; rw [hk2, hk3] at hx23
  rw [hk2] at ha0; rw [hk4] at ht0 ht1; rw [hk5] at hf0 hf1
  have h23 := alignedHex_x_pair hx hr (hne (by decide) hk2 hk3) hx23
  have h01_raw := alignedHex_y_pair hr (hne (by decide) hk0 hk1) hy01
  have h01 : (k0 = 2 ∧ k1 = 5) ∨ (k0 = 5 ∧ k1 = 2) := by
    rcases h01_raw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ |
        (rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact absurd rfl (hne (by decide) hk0 hk2) |
            exact absurd rfl (hne (by decide) hk0 hk3) |
            exact absurd rfl (hne (by decide) hk1 hk2) |
            exact absurd rfl (hne (by decide) hk1 hk3))
  have h_diff : alignedHexX x0 x1 r k2 ≠ alignedHexX x0 x1 r k4 := by
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k4 <;>
      first | exact absurd rfl (hne (by decide) hk0 hk4) |
        exact absurd rfl (hne (by decide) hk1 hk4) |
        exact absurd rfl (hne (by decide) hk2 hk4) |
        exact absurd rfl (hne (by decide) hk3 hk4) | (simp [alignedHexX]; linarith)
  have h45 : (k4 = 1 ∧ k5 = 3) ∨ (k4 = 3 ∧ k5 = 1) ∨ (k4 = 0 ∧ k5 = 4) ∨ (k4 = 4 ∧ k5 = 0) := by
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases k4 <;> fin_cases k5 <;>
      first | exact absurd rfl (hne (by decide) hk0 hk4) |
        exact absurd rfl (hne (by decide) hk1 hk4) |
        exact absurd rfl (hne (by decide) hk2 hk4) |
        exact absurd rfl (hne (by decide) hk3 hk4) |
        exact absurd rfl (hne (by decide) hk4 hk5) |
        exact absurd rfl (hne (by decide) hk0 hk5) |
        exact absurd rfl (hne (by decide) hk1 hk5) |
        exact absurd rfl (hne (by decide) hk2 hk5) |
        exact absurd rfl (hne (by decide) hk3 hk5) | decide
  have h45x : alignedHexX x0 x1 r k4 = alignedHexX x0 x1 r k5 := by
    rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h45y : alignedHexY y0 r k4 ≠ alignedHexY y0 r k5 := by
    rcases h45 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [alignedHexY] <;> linarith
  have ha0_eq0 : a0 = 0 := (mul_eq_zero.mp (by linarith : (tT - tF) * a0 = 0)).resolve_left
    (sub_ne_zero.mpr fun h ↦ h45y (by rw [ht1, hf1, h]))
  exact h_diff (by rw [← ha0, ht0, ha0_eq0]; ring)

private lemma twoFociEllipse_ne_of_z_eq_one_aligned {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c κ : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hy : f₁ 1 = f₂ 1) (hx : f₁ 0 < f₂ 0) (hc : dist f₁ f₂ < c)
    (ha2 : a 2 = 1) (hA : A ≠ 0) (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    twoFociEllipse f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  intro heq
  have hf12 : f₁ 2 = 1 := mem_slicingPlane_iff.mp hf₁
  have hf22 : f₂ 2 = 1 := mem_slicingPlane_iff.mp hf₂
  have hdist : dist f₁ f₂ = f₂ 0 - f₁ 0 := by
    simp only [dist_taxicab_fin3, hf12, hf22, hy, sub_self, abs_zero, add_zero]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]
  let y0 := f₁ 1; let r : ℝ := (c - (f₂ 0 - f₁ 0)) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let P : Fin 6 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
    fun k ↦ mkVec3 (alignedHexX (f₁ 0) (f₂ 0) r k) (alignedHexY y0 r k) 1
  have hP_ext : ∀ k : Fin 6, IsExtremePoint (twoFociEllipse f₁ f₂ c) (P k) := fun k ↦ by
    refine twoFociEllipse_extreme_of_eq_coord hf₁ hf₂ hc ⟨by fin_cases k <;> rfl, ?_⟩
      (by fin_cases k <;> simp [P, alignedHexX, alignedHexY, y0, hy])
    fin_cases k <;> simp only [P, alignedHexX, alignedHexY, y0, dist_taxicab_fin3, mkVec3_zero,
      mkVec3_one, mkVec3_two, hf12, hf22, hy, sub_self, abs_zero, add_zero, zero_add] <;>
      first
      | (rw [add_sub_cancel_left, abs_of_pos hr, abs_sub_comm (f₁ 0) (f₂ 0),
          abs_of_pos (sub_pos.mpr hx)]; dsimp [r]; linarith)
      | (rw [add_sub_cancel_left, abs_of_pos hr, abs_of_pos (sub_pos.mpr hx)]; dsimp [r]; linarith)
      | (rw [show f₂ 0 + r - f₁ 0 = (f₂ 0 - f₁ 0) + r by ring, show f₂ 0 + r - f₂ 0 = r by ring,
          abs_of_pos (by linarith), abs_of_pos hr]; dsimp [r]; linarith)
      | (rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr, abs_of_pos (sub_pos.mpr hx)];
          dsimp [r]; linarith)
      | (rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr, abs_sub_comm (f₁ 0) (f₂ 0),
          abs_of_pos (sub_pos.mpr hx)]; dsimp [r]; linarith)
      | (rw [show f₁ 0 - r - f₁ 0 = -r by ring,
          show f₁ 0 - r - f₂ 0 = -(f₂ 0 - f₁ 0 + r) by ring, abs_of_neg (neg_neg_of_pos hr),
          abs_neg, abs_of_pos (by linarith)]; dsimp [r]; linarith)
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    by_contra hne
    rcases alignedHex_x_pair hx hr hne (congrArg (· 0) hij) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have hyij := congrArg (· 1) hij <;> simp [P, alignedHexY] at hyij <;> linarith
  have hmap : ∀ k : Fin 6, ∃ q : Fin 3 × Bool, nonhorizontalVertex a A κ q.1 q.2 = P k := fun k ↦ by
    have hex_k := hP_ext k; rw [heq] at hex_k
    obtain ⟨i, s, _, _, hpk⟩ := exists_extreme_eq_nonhorizontalVertex ha2 hA hκ hdeg hex_k
    exact ⟨(i, s), hpk.symm⟩
  choose g hg using hmap
  have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun i j hij ↦ hP_inj ((hg i).symm.trans (by rw [hij]; exact hg j)), by simp⟩
  let inv := Equiv.ofBijective g hg_bij
  have hvert : ∀ q : Fin 3 × Bool, nonhorizontalVertex a A κ q.1 q.2 = P (inv.symm q) := fun q ↦ by
    have h1 := hg (inv.symm q); rw [show g (inv.symm q) = q from inv.apply_symm_apply q] at h1
    exact h1
  have hy01 : alignedHexY y0 r (inv.symm (0, true)) = alignedHexY y0 r (inv.symm (0, false)) := by
    have hm1 := ((mem_refLine_zero_iff_of_z_eq_one ha2).mp
      (nonhorizontalVertex_mem_refLine (A := A) ha2 κ 0 true)).1
    have hm2 := ((mem_refLine_zero_iff_of_z_eq_one ha2).mp
      (nonhorizontalVertex_mem_refLine (A := A) ha2 κ 0 false)).1
    rw [hvert (0, true)] at hm1; rw [hvert (0, false)] at hm2; exact hm1.trans hm2.symm
  have hx23 : alignedHexX (f₁ 0) (f₂ 0) r (inv.symm (1, true)) =
      alignedHexX (f₁ 0) (f₂ 0) r (inv.symm (1, false)) ∧
      a 0 = alignedHexX (f₁ 0) (f₂ 0) r (inv.symm (1, true)) := by
    have hm1 := ((mem_refLine_one_iff_of_z_eq_one ha2).mp
      (nonhorizontalVertex_mem_refLine (A := A) ha2 κ 1 true)).1
    have hm2 := ((mem_refLine_one_iff_of_z_eq_one ha2).mp
      (nonhorizontalVertex_mem_refLine (A := A) ha2 κ 1 false)).1
    rw [hvert (1, true)] at hm1; rw [hvert (1, false)] at hm2; exact ⟨hm1.trans hm2.symm, hm1.symm⟩
  let tT := coneLinearVal A a / vertexDenom a A κ 2 true
  let tF := coneLinearVal A a / vertexDenom a A κ 2 false
  have htT : P (inv.symm (2, true)) = a + tT • mkVec3 (a 0) (a 1) 0 := by
    rw [← hvert (2, true), nonhorizontalVertex_def, refDirection_def]
  have htF : P (inv.symm (2, false)) = a + tF • mkVec3 (a 0) (a 1) 0 := by
    rw [← hvert (2, false), nonhorizontalVertex_def, refDirection_def]
  exact alignedHex_match_false hx hr inv.symm.injective hy01 hx23.1 hx23.2
    (by simpa [P] using congrArg (· 0) htT) (by simpa [P] using congrArg (· 1) htT)
    (by simpa [P] using congrArg (· 0) htF) (by simpa [P] using congrArg (· 1) htF)

private lemma twoFociEllipse_ne_of_z_eq_one_aligned_ne {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c κ : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hy : f₁ 1 = f₂ 1) (hx : f₁ 0 ≠ f₂ 0) (hc : dist f₁ f₂ < c)
    (ha2 : a 2 = 1) (hA : A ≠ 0) (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) :
    twoFociEllipse f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact twoFociEllipse_ne_of_z_eq_one_aligned hf₁ hf₂ hy hlt hc ha2 hA hκ hdeg
  · rw [show twoFociEllipse f₁ f₂ c = twoFociEllipse f₂ f₁ c by ext x; simp [add_comm]]
    exact twoFociEllipse_ne_of_z_eq_one_aligned hf₂ hf₁ hy.symm hgt (by rwa [dist_comm])
      ha2 hA hκ hdeg

/-- Section 6.4 general non-realizability of two-foci taxicab ellipses: no non-circle two-foci
taxicab ellipse (`f₁ ≠ f₂`, `dist f₁ f₂ < c`) equals a nondegenerate cone slice
`taxicabCone a A κ ∩ slicingPlane`. -/
theorem twoFociEllipse_ne_taxicabCone {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c κ : ℝ}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane) (hfne : f₁ ≠ f₂)
    (hc : dist f₁ f₂ < c) (ha : a ≠ 0) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    twoFociEllipse f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  by_cases ha2 : a 2 = 0
  · intro heq; have hh : IsHorizontalLine a := ⟨ha, ha2⟩
    let v := horizontalVertex a A κ true; let d := v - horizActiveAuxPoint a A true
    have hd : d ≠ 0 := horizontalVertex_sub_horizActiveAuxPoint_ne_zero hh hA hκ hdeg true true
    have hc_pos : 0 < c := lt_of_le_of_lt dist_nonneg hc
    let t := (2 * c + dist v f₁ + 1) / ‖d‖
    have ht0 : 0 ≤ t := div_nonneg (by positivity) (norm_nonneg _)
    have htv : v + t • d ∈ twoFociEllipse f₁ f₂ c := by
      rw [heq, taxicabCone_inter_slicingPlane_eq_horizontal hh hA hκ hdeg]
      exact mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨true, t, ht0, rfl⟩⟩
    have h1 : dist (v + t • d) f₁ ≤ c := by linarith [htv.2, dist_nonneg (x := v + t • d) (y := f₂)]
    have h2 : t * ‖d‖ - dist v f₁ ≤ dist (v + t • d) f₁ := by
      have := dist_triangle_right (v + t • d) v f₁
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at this
      linarith [dist_comm v f₁]
    have hmul : t * ‖d‖ = 2 * c + dist v f₁ + 1 := by
      dsimp [t]; field_simp [(norm_pos_iff.mpr hd).ne']
    linarith
  · let a' := (a 2)⁻¹ • a
    have ha2' : a' 2 = 1 := by simp [a', inv_mul_cancel₀ ha2]
    have hdeg' : IsNondegenerateCone A a' := by
      rw [isNondegenerateCone_iff_coneLinearVal_ne_zero, coneLinearVal_smul]
      exact mul_ne_zero (inv_ne_zero ha2)
        ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg)
    rw [← taxicabCone_smul_line κ (inv_ne_zero ha2)]
    by_cases hgen : f₁ 0 ≠ f₂ 0 ∧ f₁ 1 ≠ f₂ 1
    · exact twoFociEllipse_ne_of_z_eq_one_generic hf₁ hf₂ hgen.1 hgen.2 hc ha2' hA hκ hdeg'
    · by_cases hy : f₁ 1 = f₂ 1
      · exact twoFociEllipse_ne_of_z_eq_one_aligned_ne hf₁ hf₂ hy (fun hx0 ↦ hfne (by
          ext i; fin_cases i <;> [exact hx0; exact hy;
            exact (mem_slicingPlane_iff.mp hf₁).trans (mem_slicingPlane_iff.mp hf₂).symm]))
          hc ha2' hA hκ hdeg'
      · have hx : f₁ 0 = f₂ 0 := by by_contra hnx; exact hgen ⟨hnx, hy⟩
        let Φ := sliceCoordMap (Equiv.swap (0 : Fin 3) 1) (fun _ ↦ 1)
        have hΦ_S := sliceCoordMap_slicingPlane (σ := Equiv.swap (0 : Fin 3) 1) (ε := fun _ ↦ 1)
          (by decide) rfl
        have hΦ_E : ∀ g₁ g₂, twoFociEllipse (Φ g₁) (Φ g₂) c = Φ '' twoFociEllipse g₁ g₂ c := by
          intro g₁ g₂; ext x; simp only [mem_twoFociEllipse_iff, mem_image]
          refine ⟨fun ⟨hxS, hxd⟩ ↦ ⟨Φ.symm x, ⟨(hΦ_S _).mp (by rwa [Φ.apply_symm_apply]), ?_⟩,
            Φ.apply_symm_apply x⟩, fun ⟨y, ⟨hyS, hyd⟩, h⟩ ↦ h ▸ ⟨(hΦ_S y).mpr hyS,
            by simpa [Φ.dist_map] using hyd⟩⟩
          simpa [← Φ.dist_map (Φ.symm x) g₁, ← Φ.dist_map (Φ.symm x) g₂] using hxd
        intro heq
        have heqΦ : twoFociEllipse (Φ f₁) (Φ f₂) c = taxicabCone (Φ a') (Φ A) κ ∩ slicingPlane := by
          rw [hΦ_E, sliceCoordMap_taxicabCone_inter _ _ (by decide) rfl, heq]
        exact twoFociEllipse_ne_of_z_eq_one_aligned_ne ((hΦ_S _).mpr hf₁) ((hΦ_S _).mpr hf₂)
          (by simp [hx]) (by simpa [Φ] using hy) (by simpa [Φ.dist_map] using hc)
          (by simp [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, ha2'])
          (fun hz ↦ hA (Φ.injective (by simpa using hz))) hκ
          ((sliceCoordMap_nondeg _ _ _ _).mpr hdeg') heqΦ

/-- Concrete non-vacuity witness verifying the joint hypotheses and conclusions of
`exists_areSimilarSections_focusDirectrixConic` and `twoFociEllipse_ne_taxicabCone`. -/
theorem twoFociEllipse_and_focusDirectrix_witness :
    let f₁ := mkVec3 0 0 1; let f₂ := mkVec3 2 0 1
    let a := mkVec3 0 0 1; let A := mkVec3 0 0 1
    let κ : ℝ := 1; let c_ell : ℝ := 4; let B₀ : ℝ := 1; let B₁ : ℝ := 0; let c_dir : ℝ := 1
    f₁ ∈ slicingPlane ∧ f₂ ∈ slicingPlane ∧ f₁ ≠ f₂ ∧ dist f₁ f₂ < c_ell ∧
      (B₀, B₁) ≠ (0, 0) ∧ f₁ ∉ sliceAffineLine B₀ B₁ c_dir ∧
      a ≠ 0 ∧ A ≠ 0 ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      (∃ a' A' : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
        a' 2 = 1 ∧ IsSteepLine a' ∧ IsSteepPlane A' ∧ IsNondegenerateCone A' a' ∧
        AreSimilarSections (taxicabCone a' A' κ ∩ slicingPlane)
          (focusDirectrixConic f₁ (sliceAffineLine B₀ B₁ c_dir) κ)) ∧
      twoFociEllipse f₁ f₂ c_ell ≠ taxicabCone a A κ ∩ slicingPlane := by
  dsimp only
  have hf₁ : mkVec3 0 0 1 ∈ slicingPlane := rfl; have hf₂ : mkVec3 2 0 1 ∈ slicingPlane := rfl
  have hfne : mkVec3 0 0 1 ≠ mkVec3 2 0 1 := fun h ↦ by simpa using congrArg (· 0) h
  have hdist : dist (mkVec3 0 0 1) (mkVec3 2 0 1) < 4 := by rw [dist_taxicab_fin3]; norm_num
  have hB : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hfL : mkVec3 0 0 1 ∉ sliceAffineLine 1 0 1 := by rw [mem_sliceAffineLine_iff]; norm_num
  have ha : mkVec3 0 0 1 ≠ 0 := fun h ↦ by simpa using congrArg (· 2) h
  have hdeg : IsNondegenerateCone (mkVec3 0 0 1) (mkVec3 0 0 1) := by
    rw [isNondegenerateCone_def]; norm_num
  exact ⟨hf₁, hf₂, hfne, hdist, hB, hfL, ha, ha, zero_lt_one, hdeg,
    exists_areSimilarSections_focusDirectrixConic hf₁ hB hfL 1,
    twoFociEllipse_ne_taxicabCone hf₁ hf₂ hfne hdist ha ha zero_lt_one hdeg⟩

end TwoFociEllipse
end Papers.arxiv_2207_07865
