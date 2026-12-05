module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope

/-!
# Triangle Entropy Monotonicity for the Diatomic ES-BGK Model

Formalizes the constant-density entropy function `h(θ_{rot}, θ_{vib})` and the triangular
convexity monotonicity argument (`h(0, 0) ≤ h(θ_{rot}, θ_{vib})`) from Section 4.4 (`sec: entropy`)
of Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

## Main declarations

- `entropyAlongParams`, `concaveOn_entropyAlongParams`,
  `entropyAlongParams_zero_le_zero_right`, `entropyAlongParams_zero_le_left_zero`,
  `entropyAlongParams_zero_le_of_triangle`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , , ,
  , ,  (lines 930–1063).

## Formalization notes

None.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2202_10906

/-! ### 1. Five-Step Triangle Monotonicity for `entropyAlongParams` -/

private lemma eVib_sub_le_cvVib_mul {R T₀ T₁ T₂ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    eVib R T₀ T₁ - eVib R T₀ T₂ ≤ cvVib R T₀ T₁ * T₁ := by
  rcases le_or_gt T₁ T₂ with hle | hlt
  · have hmono : MonotoneOn (eVib R T₀) (Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx ↦ (hasDerivAt_eVib hT₀ hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx
          exact (hasDerivAt_eVib hT₀ hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx
          rw [(hasDerivAt_eVib hT₀ hx).deriv]
          exact (cvVib_pos hR hT₀ hx).le)
    have hev : eVib R T₀ T₁ ≤ eVib R T₀ T₂ := hmono hT₁ hT₂ hle
    have hcv : 0 < cvVib R T₀ T₁ := cvVib_pos hR hT₀ hT₁
    nlinarith
  · have hsl := (strictConvexOn_eVib hR hT₀).convexOn.slope_le_of_hasDerivAt
      hT₂ hT₁ hlt (hasDerivAt_eVib hT₀ hT₁)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    have hcv : 0 < cvVib R T₀ T₁ := cvVib_pos hR hT₀ hT₁
    nlinarith

/-- Constant-density entropy `h(θ_{rot}, θ_{vib}) = 𝒮(e_{tr}(T_{tr}^{rel}), e_{rot}(T_{rot}^{rel}),
e_{vib}(T_{vib}^{rel}))` parametrized by the dimensionless relaxation ratios `θ_{rot}` and
`θ_{vib}`. -/
def entropyAlongParams (δ R T₀ Ttr Trot Tvib θrot θvib : ℝ) : ℝ :=
  totalEntropyConstDensity δ R T₀
    (eTr R Ttr + θrot * (eRot δ R Trot - eRot δ R Ttr) +
      θvib * (eVib R T₀ Tvib - eVib R T₀ Ttr))
    (θrot * eRot δ R Ttr + (1 - θrot) * eRot δ R Trot)
    (θvib * eVib R T₀ Ttr + (1 - θvib) * eVib R T₀ Tvib)

theorem entropyAlongParams_def (δ R T₀ Ttr Trot Tvib θrot θvib : ℝ) :
    entropyAlongParams δ R T₀ Ttr Trot Tvib θrot θvib =
      totalEntropyConstDensity δ R T₀
        (eTr R Ttr + θrot * (eRot δ R Trot - eRot δ R Ttr) +
          θvib * (eVib R T₀ Tvib - eVib R T₀ Ttr))
        (θrot * eRot δ R Ttr + (1 - θrot) * eRot δ R Trot)
        (θvib * eVib R T₀ Ttr + (1 - θvib) * eVib R T₀ Tvib) :=
  by rfl

@[simp, grind =]
theorem entropyAlongParams_apply (δ R T₀ Ttr Trot Tvib θrot θvib : ℝ) :
    entropyAlongParams δ R T₀ Ttr Trot Tvib θrot θvib =
      totalEntropyConstDensity δ R T₀
        (eTr R Ttr + θrot * (eRot δ R Trot - eRot δ R Ttr) +
          θvib * (eVib R T₀ Tvib - eVib R T₀ Ttr))
        (θrot * eRot δ R Ttr + (1 - θrot) * eRot δ R Trot)
        (θvib * eVib R T₀ Ttr + (1 - θvib) * eVib R T₀ Tvib) :=
  by rfl

/-- Concavity of `entropyAlongParams` on any convex domain where all three relaxation energies
are strictly positive. -/
theorem concaveOn_entropyAlongParams {δ R T₀ Ttr Trot Tvib : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hT₀ : 0 < T₀) {S : Set (ℝ × ℝ)} (hS_conv : Convex ℝ S)
    (hS_pos : ∀ p ∈ S,
      0 < eTr R Ttr + p.1 * (eRot δ R Trot - eRot δ R Ttr) +
        p.2 * (eVib R T₀ Tvib - eVib R T₀ Ttr) ∧
      0 < p.1 * eRot δ R Ttr + (1 - p.1) * eRot δ R Trot ∧
      0 < p.2 * eVib R T₀ Ttr + (1 - p.2) * eVib R T₀ Tvib) :
    ConcaveOn ℝ S (fun p : ℝ × ℝ ↦ entropyAlongParams δ R T₀ Ttr Trot Tvib p.1 p.2) := by
  refine ⟨hS_conv, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hS_pos x hx
  obtain ⟨hy1, hy2, hy3⟩ := hS_pos y hy
  have h1 := (strictConcaveOn_sTr hR).concaveOn.2 hx1 hy1 ha hb hab
  have h2 := (strictConcaveOn_sRot hδ hR).concaveOn.2 hx2 hy2 ha hb hab
  have h3 := (strictConcaveOn_sVib hR hT₀).concaveOn.2 hx3 hy3 ha hb hab
  simp only [smul_eq_mul, entropyAlongParams_apply, totalEntropyConstDensity_apply,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at h1 h2 h3 ⊢
  have he1 : eTr R Ttr + (a * x.1 + b * y.1) * (eRot δ R Trot - eRot δ R Ttr) +
      (a * x.2 + b * y.2) * (eVib R T₀ Tvib - eVib R T₀ Ttr) =
      a * (eTr R Ttr + x.1 * (eRot δ R Trot - eRot δ R Ttr) +
        x.2 * (eVib R T₀ Tvib - eVib R T₀ Ttr)) +
      b * (eTr R Ttr + y.1 * (eRot δ R Trot - eRot δ R Ttr) +
        y.2 * (eVib R T₀ Tvib - eVib R T₀ Ttr)) := by
    linear_combination -eTr R Ttr * hab
  have he2 : (a * x.1 + b * y.1) * eRot δ R Ttr + (1 - (a * x.1 + b * y.1)) * eRot δ R Trot =
      a * (x.1 * eRot δ R Ttr + (1 - x.1) * eRot δ R Trot) +
      b * (y.1 * eRot δ R Ttr + (1 - y.1) * eRot δ R Trot) := by
    linear_combination -eRot δ R Trot * hab
  have he3 : (a * x.2 + b * y.2) * eVib R T₀ Ttr + (1 - (a * x.2 + b * y.2)) * eVib R T₀ Tvib =
      a * (x.2 * eVib R T₀ Ttr + (1 - x.2) * eVib R T₀ Tvib) +
      b * (y.2 * eVib R T₀ Ttr + (1 - y.2) * eVib R T₀ Tvib) := by
    linear_combination -eVib R T₀ Tvib * hab
  rw [he1, he2, he3]
  linarith

private lemma vib_slice_energies_pos {R T₀ Ttr Tvib θ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTtr : 0 < Ttr) (hTvib : 0 < Tvib) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 3 / 5) :
    0 < eTr R Ttr + θ * (eVib R T₀ Tvib - eVib R T₀ Ttr) ∧
    0 < θ * eVib R T₀ Ttr + (1 - θ) * eVib R T₀ Tvib := by
  have hev1 : 0 < eVib R T₀ Ttr := eVib_pos hR hT₀ hTtr
  have hev2 : 0 < eVib R T₀ Tvib := eVib_pos hR hT₀ hTvib
  have hub : eVib R T₀ Ttr - eVib R T₀ Tvib ≤ R * Ttr := by
    have h1 := eVib_sub_le_cvVib_mul hR hT₀ hTtr hTvib
    have h2 : cvVib R T₀ Ttr * Ttr ≤ R * Ttr :=
      mul_le_mul_of_nonneg_right (cvVib_lt_gasConst hR hT₀ hTtr).le hTtr.le
    linarith
  refine ⟨?_, ?_⟩
  · rw [eTr_apply]
    have hmul : θ * (eVib R T₀ Ttr - eVib R T₀ Tvib) ≤ (3 / 5) * (R * Ttr) := by
      rcases le_or_gt (eVib R T₀ Ttr - eVib R T₀ Tvib) 0 with hle | hgt
      · have : θ * (eVib R T₀ Ttr - eVib R T₀ Tvib) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ0 hle
        linarith [mul_pos hR hTtr]
      · exact mul_le_mul hθ1 hub hgt.le (by norm_num)
    linarith [mul_pos hR hTtr]
  · have : 0 < 1 - θ := by linarith
    positivity

/-- Vibrational vertex inequality `h(0, 0) ≤ h(0, θ_{vib})` for `0 ≤ θ_{vib} ≤ 3 / 5`. -/
theorem entropyAlongParams_zero_le_zero_right {δ R T₀ Ttr Trot Tvib θvib : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < Ttr) (hTrot : 0 < Trot)
    (hTvib : 0 < Tvib) (hθ0 : 0 ≤ θvib) (hθ1 : θvib ≤ 3 / 5) :
    entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 ≤
      entropyAlongParams δ R T₀ Ttr Trot Tvib 0 θvib := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · exact le_rfl
  let g : ℝ → ℝ := fun θ ↦ entropyAlongParams δ R T₀ Ttr Trot Tvib 0 θ
  have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) (3 / 5)) g := by
    refine ⟨convex_Icc 0 (3 / 5), ?_⟩
    intro x hx y hy a b ha hb hab
    have hpair := (concaveOn_entropyAlongParams (Ttr := Ttr) (Trot := Trot) (Tvib := Tvib)
      hδ hR hT₀ (S := {0} ×ˢ Icc (0 : ℝ) (3 / 5))
      ((convex_singleton 0).prod (convex_Icc 0 (3 / 5))) ?_).2
      (show ((0 : ℝ), x) ∈ {0} ×ˢ Icc (0 : ℝ) (3 / 5) from ⟨rfl, hx⟩)
      (show ((0 : ℝ), y) ∈ {0} ×ˢ Icc (0 : ℝ) (3 / 5) from ⟨rfl, hy⟩) ha hb hab
    · simpa [g, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        add_mul, mul_zero, zero_add] using hpair
    · intro p hp
      obtain ⟨hp0, hp1, hp2⟩ := hp
      rw [mem_singleton_iff] at hp0
      obtain ⟨he1, he2⟩ := vib_slice_energies_pos hR hT₀ hTtr hTvib hp1 hp2
      have herot : 0 < eRot δ R Trot := eRot_pos hδ hR hTrot
      refine ⟨?_, ?_, he2⟩
      · simpa [hp0] using he1
      · simpa [hp0] using herot
  set E1 : ℝ := eTr R Ttr + θvib * (eVib R T₀ Tvib - eVib R T₀ Ttr)
  set E3 : ℝ := θvib * eVib R T₀ Ttr + (1 - θvib) * eVib R T₀ Tvib
  obtain ⟨hE1_pos, hE3_pos⟩ := vib_slice_energies_pos hR hT₀ hTtr hTvib hθ0 hθ1
  set TtrRel0 : ℝ := eTrInv R E1
  set TvibRel : ℝ := eVibInv R T₀ E3
  have hTtrRel0_pos : 0 < TtrRel0 := by
    dsimp only [TtrRel0]; rw [eTrInv_apply]; positivity
  have hTvibRel_pos : 0 < TvibRel := eVibInv_pos hR hT₀ hE3_pos
  have hd_g :
      HasDerivAt g ((1 / TtrRel0 - 1 / TvibRel) * (eVib R T₀ Tvib - eVib R T₀ Ttr)) θvib := by
    have hd1 : HasDerivAt (fun θ ↦ eTr R Ttr + θ * (eVib R T₀ Tvib - eVib R T₀ Ttr))
        (eVib R T₀ Tvib - eVib R T₀ Ttr) θvib := by
      simpa using ((hasDerivAt_id θvib).mul_const (eVib R T₀ Tvib - eVib R T₀ Ttr)).const_add
        (eTr R Ttr)
    have hd3 : HasDerivAt (fun θ ↦ θ * eVib R T₀ Ttr + (1 - θ) * eVib R T₀ Tvib)
        (eVib R T₀ Ttr - eVib R T₀ Tvib) θvib := by
      have ha := (hasDerivAt_id θvib).mul_const (eVib R T₀ Ttr)
      have hb := ((hasDerivAt_const θvib (1 : ℝ)).sub (hasDerivAt_id θvib)).mul_const
        (eVib R T₀ Tvib)
      refine (ha.add hb).congr_deriv ?_; ring
    have hs1 := (hasDerivAt_sTr hR.ne' hE1_pos).comp θvib hd1
    have hs3 := (hasDerivAt_sVib hR hT₀ hE3_pos).comp θvib hd3
    have htot := (hs1.add_const (sRot δ R (eRot δ R Trot))).add hs3
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
    · simp only [g, entropyAlongParams_apply, totalEntropyConstDensity_apply,
        Pi.add_apply, Function.comp_apply, zero_mul, add_zero, sub_zero, one_mul, zero_add]
    · dsimp only [TtrRel0, TvibRel, E1, E3]; ring
  have hsl := hg_conc.le_slope_of_hasDerivAt ⟨le_rfl, by norm_num⟩ ⟨hθ0, hθ1⟩ hθ_pos hd_g
  rw [slope_def_field, sub_zero, le_div_iff₀ hθ_pos] at hsl
  have hderiv_nonneg :
      0 ≤ (1 / TtrRel0 - 1 / TvibRel) * (eVib R T₀ Tvib - eVib R T₀ Ttr) := by
    have hevib_mono : StrictMonoOn (eVib R T₀) (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun x hx ↦ (hasDerivAt_eVib hT₀ hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioi] at hx
          rw [(hasDerivAt_eVib hT₀ hx).deriv]
          exact cvVib_pos hR hT₀ hx)
    have hev_rel : eVib R T₀ TvibRel = E3 := eVib_eVibInv hR hT₀ hE3_pos
    have het_rel : eTr R TtrRel0 = E1 := eTr_eTrInv hR.ne'
    rcases lt_trichotomy Ttr Tvib with hlt | rfl | hgt
    · have hev_lt : eVib R T₀ Ttr < eVib R T₀ Tvib := hevib_mono hTtr hTvib hlt
      have he3_gt : eVib R T₀ Ttr < E3 := by dsimp only [E3]; nlinarith
      have he3_lt : E3 < eVib R T₀ Tvib := by dsimp only [E3]; nlinarith
      have hrel_gt : Ttr < TvibRel :=
        (hevib_mono.lt_iff_lt hTtr hTvibRel_pos).mp (by rwa [hev_rel])
      have hrel_lt : TvibRel < Tvib :=
        (hevib_mono.lt_iff_lt hTvibRel_pos hTvib).mp (by rwa [hev_rel])
      set s1 := (eVib R T₀ Tvib - eVib R T₀ Ttr) / (Tvib - Ttr)
      set s2 := (eVib R T₀ Tvib - eVib R T₀ TvibRel) / (Tvib - TvibRel)
      have hs1_pos : 0 < s1 := div_pos (sub_pos.mpr hev_lt) (sub_pos.mpr hlt)
      have hs2_pos : 0 < s2 := div_pos (sub_pos.mpr (by rwa [hev_rel])) (sub_pos.mpr hrel_lt)
      have hs1_le_s2 : s1 ≤ s2 :=
        (strictConvexOn_eVib hR hT₀).convexOn.secant_mono_aux3 hTtr hTvib hrel_gt hrel_lt
      have hs1_lt_R : s1 < R := by
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (eVib R T₀) (cvVib R T₀) hlt
          (fun x hx ↦
            (hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTtr hx.1)).continuousAt.continuousWithinAt)
          (fun x hx ↦ hasDerivAt_eVib hT₀ (lt_trans hTtr hx.1))
        dsimp only [s1]
        rw [← hc_eq]
        exact cvVib_lt_gasConst hR hT₀ (lt_trans hTtr hc_mem.1)
      have hTvibRel_eq : TvibRel = Tvib - θvib * (s1 / s2) * (Tvib - Ttr) := by
        have hdiff_e : eVib R T₀ Tvib - eVib R T₀ TvibRel = θvib * s1 * (Tvib - Ttr) := by
          rw [hev_rel]; dsimp only [E3, s1]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hdiff_s2 : eVib R T₀ Tvib - eVib R T₀ TvibRel = s2 * (Tvib - TvibRel) := by
          dsimp only [s2]; field_simp [(sub_pos.mpr hrel_lt).ne']
        have hmul := hdiff_s2.symm.trans hdiff_e
        have hdiv := congr_arg (· / s2) hmul
        field_simp [hs2_pos.ne'] at hdiv ⊢
        linarith
      have hTtrRel0_eq : TtrRel0 = Ttr + θvib * (s1 / cvTr R) * (Tvib - Ttr) := by
        have hcvtr_pos : 0 < cvTr R := by rw [cvTr_apply]; positivity
        dsimp only [TtrRel0, E1, s1]; rw [eTrInv_apply, eTr_apply, cvTr_apply]
        field_simp [hR.ne', (sub_pos.mpr hlt).ne']
      have hcoeff : 0 ≤ 1 - θvib * (s1 / s2) - θvib * (s1 / cvTr R) := by
        have hq1 : s1 / s2 ≤ 1 := (div_le_one hs2_pos).mpr hs1_le_s2
        have hq2 : s1 / cvTr R ≤ 2 / 3 := by
          rw [cvTr_apply, div_le_iff₀ (by positivity)]
          linarith
        have h1 : θvib * (s1 / s2) ≤ θvib := mul_le_of_le_one_right hθ0 hq1
        have h2 : θvib * (s1 / cvTr R) ≤ θvib * (2 / 3) :=
          mul_le_mul_of_nonneg_left hq2 hθ0
        linarith
      have hT_le : TtrRel0 ≤ TvibRel := by
        have hdiff_T : TvibRel - TtrRel0 =
            (1 - θvib * (s1 / s2) - θvib * (s1 / cvTr R)) * (Tvib - Ttr) := by
          rw [hTvibRel_eq, hTtrRel0_eq]; ring
        have := mul_nonneg hcoeff (sub_pos.mpr hlt).le
        linarith
      have hinv_ge : 0 ≤ 1 / TtrRel0 - 1 / TvibRel :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hTtrRel0_pos hT_le)
      exact mul_nonneg hinv_ge (sub_pos.mpr hev_lt).le
    · simp
    · have hev_lt : eVib R T₀ Tvib < eVib R T₀ Ttr := hevib_mono hTvib hTtr hgt
      have he3_gt : eVib R T₀ Tvib < E3 := by dsimp only [E3]; nlinarith
      have he3_lt : E3 < eVib R T₀ Ttr := by dsimp only [E3]; nlinarith
      have hrel_gt : Tvib < TvibRel :=
        (hevib_mono.lt_iff_lt hTvib hTvibRel_pos).mp (by rwa [hev_rel])
      have hrel_lt : TvibRel < Ttr :=
        (hevib_mono.lt_iff_lt hTvibRel_pos hTtr).mp (by rwa [hev_rel])
      set s1 := (eVib R T₀ Ttr - eVib R T₀ Tvib) / (Ttr - Tvib)
      set s2 := (eVib R T₀ TvibRel - eVib R T₀ Tvib) / (TvibRel - Tvib)
      have hs1_pos : 0 < s1 := div_pos (sub_pos.mpr hev_lt) (sub_pos.mpr hgt)
      have hs2_pos : 0 < s2 := div_pos (sub_pos.mpr (by rwa [hev_rel])) (sub_pos.mpr hrel_gt)
      have hratio1 : θvib * (s1 / s2) = 1 - (Ttr - TvibRel) / (Ttr - Tvib) := by
        have hdiff1 : eVib R T₀ TvibRel - eVib R T₀ Tvib = θvib * s1 * (Ttr - Tvib) := by
          rw [hev_rel]; dsimp only [E3, s1]; field_simp [(sub_pos.mpr hgt).ne']; ring
        have hdiff2 : eVib R T₀ TvibRel - eVib R T₀ Tvib = s2 * (TvibRel - Tvib) := by
          dsimp only [s2]; field_simp [(sub_pos.mpr hrel_gt).ne']
        have hmul := hdiff2.symm.trans hdiff1
        field_simp [hs2_pos.ne', (sub_pos.mpr hgt).ne'] at hmul ⊢
        linarith
      have hsl_cv : s1 * (1 - θvib) / cvVib R T₀ Ttr ≤ (Ttr - TvibRel) / (Ttr - Tvib) := by
        have hsl_tr := (strictConvexOn_eVib hR hT₀).convexOn.slope_le_of_hasDerivAt
          hTvibRel_pos hTtr hrel_lt (hasDerivAt_eVib hT₀ hTtr)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hrel_lt)] at hsl_tr
        have hdiff_up : eVib R T₀ Ttr - eVib R T₀ TvibRel = (1 - θvib) * s1 * (Ttr - Tvib) := by
          rw [hev_rel]; dsimp only [E3, s1]; field_simp [(sub_pos.mpr hgt).ne']; ring
        have hcv_pos : 0 < cvVib R T₀ Ttr := cvVib_pos hR hT₀ hTtr
        rw [div_le_div_iff₀ hcv_pos (sub_pos.mpr hgt)]
        nlinarith
      have hcoeff : 0 ≤ 1 - θvib * (s1 / s2) - θvib * (s1 / cvTr R) := by
        have hcv_lt : cvVib R T₀ Ttr < R := cvVib_lt_gasConst hR hT₀ hTtr
        have hcv_pos : 0 < cvVib R T₀ Ttr := cvVib_pos hR hT₀ hTtr
        have hcvtr_pos : 0 < cvTr R := by rw [cvTr_apply]; positivity
        have hcmp : θvib / cvTr R ≤ (1 - θvib) / cvVib R T₀ Ttr := by
          rw [cvTr_apply, div_le_div_iff₀ (by positivity) hcv_pos]
          nlinarith
        have hmul_s1 := mul_le_mul_of_nonneg_left hcmp hs1_pos.le
        have hrew1 : s1 * (θvib / cvTr R) = θvib * (s1 / cvTr R) := by ring
        have hrew2 : s1 * ((1 - θvib) / cvVib R T₀ Ttr) =
            s1 * (1 - θvib) / cvVib R T₀ Ttr := by ring
        rw [hrew1, hrew2] at hmul_s1
        linarith
      have hTtrRel0_eq : TtrRel0 = Ttr - θvib * (s1 / cvTr R) * (Ttr - Tvib) := by
        dsimp only [TtrRel0, E1, s1]; rw [eTrInv_apply, eTr_apply, cvTr_apply]
        field_simp [hR.ne', (sub_pos.mpr hgt).ne']; ring
      have hTvibRel_eq : TvibRel = Ttr - (1 - θvib * (s1 / s2)) * (Ttr - Tvib) := by
        rw [hratio1]; field_simp [(sub_pos.mpr hgt).ne']; ring
      have hT_ge : TvibRel ≤ TtrRel0 := by
        have hdiff_T : TtrRel0 - TvibRel =
            (1 - θvib * (s1 / s2) - θvib * (s1 / cvTr R)) * (Ttr - Tvib) := by
          rw [hTvibRel_eq, hTtrRel0_eq]; ring
        have := mul_nonneg hcoeff (sub_pos.mpr hgt).le
        linarith
      have hinv_le : 1 / TtrRel0 - 1 / TvibRel ≤ 0 :=
        sub_nonpos.mpr (one_div_le_one_div_of_le hTvibRel_pos hT_ge)
      exact mul_nonneg_of_nonpos_of_nonpos hinv_le (sub_neg.mpr hev_lt).le
  have hmul_θ := mul_nonneg hθ_pos.le hderiv_nonneg
  dsimp only [g] at hsl
  linarith

private lemma rot_slice_energies_pos {δ R Ttr Trot θ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 2)
    (hR : 0 < R) (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 3 / 5) :
    0 < eTr R Ttr + θ * (eRot δ R Trot - eRot δ R Ttr) ∧
    0 < θ * eRot δ R Ttr + (1 - θ) * eRot δ R Trot := by
  have her1 : 0 < eRot δ R Ttr := eRot_pos hδ hR hTtr
  have her2 : 0 < eRot δ R Trot := eRot_pos hδ hR hTrot
  refine ⟨?_, ?_⟩
  · rw [eTr_apply, eRot_apply, eRot_apply]
    have hmul : θ * ((δ / 2) * R * Ttr) ≤ (3 / 5) * (R * Ttr) := by
      have h1 : (δ / 2) * R * Ttr ≤ R * Ttr := by nlinarith [mul_pos hR hTtr]
      have h2 : θ * ((δ / 2) * R * Ttr) ≤ θ * (R * Ttr) := mul_le_mul_of_nonneg_left h1 hθ0
      have h3 : θ * (R * Ttr) ≤ (3 / 5) * (R * Ttr) :=
        mul_le_mul_of_nonneg_right hθ1 (mul_pos hR hTtr).le
      linarith
    have hpos_rot : 0 ≤ θ * ((δ / 2) * R * Trot) := by positivity
    linarith [mul_pos hR hTtr]
  · have : 0 < 1 - θ := by linarith
    positivity

/-- Rotational vertex inequality `h(0, 0) ≤ h(θ_{rot}, 0)` for `0 ≤ θ_{rot} ≤ 3 / 5` when
`0 < δ ≤ 2`. -/
theorem entropyAlongParams_zero_le_left_zero {δ R T₀ Ttr Trot Tvib θrot : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < Ttr)
    (hTrot : 0 < Trot) (hTvib : 0 < Tvib) (hθ0 : 0 ≤ θrot) (hθ1 : θrot ≤ 3 / 5) :
    entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 ≤
      entropyAlongParams δ R T₀ Ttr Trot Tvib θrot 0 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · exact le_rfl
  let g : ℝ → ℝ := fun θ ↦ entropyAlongParams δ R T₀ Ttr Trot Tvib θ 0
  have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) (3 / 5)) g := by
    refine ⟨convex_Icc 0 (3 / 5), ?_⟩
    intro x hx y hy a b ha hb hab
    have hpair := (concaveOn_entropyAlongParams (Ttr := Ttr) (Trot := Trot) (Tvib := Tvib)
      hδ hR hT₀ (S := Icc (0 : ℝ) (3 / 5) ×ˢ {0})
      ((convex_Icc 0 (3 / 5)).prod (convex_singleton 0)) ?_).2
      (show (x, (0 : ℝ)) ∈ Icc (0 : ℝ) (3 / 5) ×ˢ {0} from ⟨hx, rfl⟩)
      (show (y, (0 : ℝ)) ∈ Icc (0 : ℝ) (3 / 5) ×ˢ {0} from ⟨hy, rfl⟩) ha hb hab
    · simpa [g, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        add_mul, mul_zero, zero_add] using hpair
    · intro p hp
      obtain ⟨⟨hp1, hp2⟩, hp0⟩ := hp
      rw [mem_singleton_iff] at hp0
      obtain ⟨he1, he2⟩ := rot_slice_energies_pos hδ hδ_le hR hTtr hTrot hp1 hp2
      have hevib : 0 < eVib R T₀ Tvib := eVib_pos hR hT₀ hTvib
      refine ⟨?_, he2, ?_⟩
      · simpa [hp0] using he1
      · simpa [hp0] using hevib
  set E1 : ℝ := eTr R Ttr + θrot * (eRot δ R Trot - eRot δ R Ttr)
  set E2 : ℝ := θrot * eRot δ R Ttr + (1 - θrot) * eRot δ R Trot
  obtain ⟨hE1_pos, hE2_pos⟩ := rot_slice_energies_pos hδ hδ_le hR hTtr hTrot hθ0 hθ1
  set TtrRel0 : ℝ := eTrInv R E1
  set TrotRel : ℝ := eRotInv δ R E2
  have hTtrRel0_pos : 0 < TtrRel0 := by dsimp only [TtrRel0]; rw [eTrInv_apply]; positivity
  have hTrotRel_pos : 0 < TrotRel := by dsimp only [TrotRel]; rw [eRotInv_apply]; positivity
  have hd_g :
      HasDerivAt g ((1 / TtrRel0 - 1 / TrotRel) * (eRot δ R Trot - eRot δ R Ttr)) θrot := by
    have hd1 : HasDerivAt (fun θ ↦ eTr R Ttr + θ * (eRot δ R Trot - eRot δ R Ttr))
        (eRot δ R Trot - eRot δ R Ttr) θrot := by
      simpa using ((hasDerivAt_id θrot).mul_const (eRot δ R Trot - eRot δ R Ttr)).const_add
        (eTr R Ttr)
    have hd2 : HasDerivAt (fun θ ↦ θ * eRot δ R Ttr + (1 - θ) * eRot δ R Trot)
        (eRot δ R Ttr - eRot δ R Trot) θrot := by
      have ha := (hasDerivAt_id θrot).mul_const (eRot δ R Ttr)
      have hb := ((hasDerivAt_const θrot (1 : ℝ)).sub (hasDerivAt_id θrot)).mul_const
        (eRot δ R Trot)
      refine (ha.add hb).congr_deriv ?_; ring
    have hs1 := (hasDerivAt_sTr hR.ne' hE1_pos).comp θrot hd1
    have hs2 := (hasDerivAt_sRot hδ.ne' hR.ne' hE2_pos).comp θrot hd2
    have htot := (hs1.add hs2).add_const (sVib R T₀ (eVib R T₀ Tvib))
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)).congr_deriv ?_
    · simp only [g, entropyAlongParams_apply, totalEntropyConstDensity_apply,
        Pi.add_apply, Function.comp_apply, zero_mul, add_zero, sub_zero, one_mul, zero_add]
    · dsimp only [TtrRel0, TrotRel, E1, E2]; ring
  have hsl := hg_conc.le_slope_of_hasDerivAt ⟨le_rfl, by norm_num⟩ ⟨hθ0, hθ1⟩ hθ_pos hd_g
  rw [slope_def_field, sub_zero, le_div_iff₀ hθ_pos] at hsl
  have hdiff_T : TrotRel - TtrRel0 = (1 - θrot * (1 + δ / 3)) * (Trot - Ttr) := by
    dsimp only [TrotRel, TtrRel0, E1, E2]
    rw [eRotInv_apply, eTrInv_apply, eTr_apply, eRot_apply, eRot_apply]
    field_simp [hδ.ne', hR.ne']; ring
  have hcoeff : 0 ≤ 1 - θrot * (1 + δ / 3) := by nlinarith
  have hderiv_nonneg :
      0 ≤ (1 / TtrRel0 - 1 / TrotRel) * (eRot δ R Trot - eRot δ R Ttr) := by
    rcases le_or_gt Ttr Trot with hle | hgt
    · have hT_le : TtrRel0 ≤ TrotRel := by
        have := mul_nonneg hcoeff (sub_nonneg.mpr hle); linarith
      have hinv_ge : 0 ≤ 1 / TtrRel0 - 1 / TrotRel :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hTtrRel0_pos hT_le)
      have her_ge : 0 ≤ eRot δ R Trot - eRot δ R Ttr := by
        rw [eRot_apply, eRot_apply]; nlinarith [mul_pos (half_pos hδ) hR]
      exact mul_nonneg hinv_ge her_ge
    · have hT_ge : TrotRel ≤ TtrRel0 := by
        have := mul_nonneg hcoeff (sub_pos.mpr hgt).le; linarith
      have hinv_le : 1 / TtrRel0 - 1 / TrotRel ≤ 0 :=
        sub_nonpos.mpr (one_div_le_one_div_of_le hTrotRel_pos hT_ge)
      have her_le : eRot δ R Trot - eRot δ R Ttr ≤ 0 := by
        rw [eRot_apply, eRot_apply]; nlinarith [mul_pos (half_pos hδ) hR]
      exact mul_nonneg_of_nonpos_of_nonpos hinv_le her_le
  have hmul_θ := mul_nonneg hθ_pos.le hderiv_nonneg
  dsimp only [g] at hsl
  linarith

/-- Triangle minimum inequality `h(0, 0) ≤ h(θ_{rot}, θ_{vib})` for all `(θ_{rot}, θ_{vib})` in
the triangle `0 ≤ θ_{rot}`, `0 ≤ θ_{vib}`, `θ_{rot} + θ_{vib} ≤ 3 / 5` when `0 < δ ≤ 2`. -/
theorem entropyAlongParams_zero_le_of_triangle {δ R T₀ Ttr Trot Tvib θrot θvib : ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < Ttr)
    (hTrot : 0 < Trot) (hTvib : 0 < Tvib) (hθrot : 0 ≤ θrot) (hθvib : 0 ≤ θvib)
    (hsum : θrot + θvib ≤ 3 / 5) :
    entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 ≤
      entropyAlongParams δ R T₀ Ttr Trot Tvib θrot θvib := by
  let Tset : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 3 / 5}
  have hT_conv : Convex ℝ Tset := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ (a • x + b • y).1 ∧ 0 ≤ (a • x + b • y).2 ∧
      (a • x + b • y).1 + (a • x + b • y).2 ≤ 3 / 5
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    nlinarith
  have hT_pos : ∀ p ∈ Tset,
      0 < eTr R Ttr + p.1 * (eRot δ R Trot - eRot δ R Ttr) +
        p.2 * (eVib R T₀ Tvib - eVib R T₀ Ttr) ∧
      0 < p.1 * eRot δ R Ttr + (1 - p.1) * eRot δ R Trot ∧
      0 < p.2 * eVib R T₀ Ttr + (1 - p.2) * eVib R T₀ Tvib := by
    intro p hp
    obtain ⟨hp1, hp2, hpsum⟩ := hp
    have her1 : 0 < eRot δ R Ttr := eRot_pos hδ hR hTtr
    have her2 : 0 < eRot δ R Trot := eRot_pos hδ hR hTrot
    have hev1 : 0 < eVib R T₀ Ttr := eVib_pos hR hT₀ hTtr
    have hev2 : 0 < eVib R T₀ Tvib := eVib_pos hR hT₀ hTvib
    have hub_vib : eVib R T₀ Ttr - eVib R T₀ Tvib ≤ R * Ttr := by
      have h1 := eVib_sub_le_cvVib_mul hR hT₀ hTtr hTvib
      have h2 : cvVib R T₀ Ttr * Ttr ≤ R * Ttr :=
        mul_le_mul_of_nonneg_right (cvVib_lt_gasConst hR hT₀ hTtr).le hTtr.le
      linarith
    have hub_rot : eRot δ R Ttr - eRot δ R Trot ≤ R * Ttr := by
      rw [eRot_apply, eRot_apply]
      have h1 : (δ / 2) * R * Ttr ≤ R * Ttr := by nlinarith [mul_pos hR hTtr]
      have h2 : 0 ≤ (δ / 2) * R * Trot := by positivity
      linarith
    have hmul_rot : p.1 * (eRot δ R Ttr - eRot δ R Trot) ≤ p.1 * (R * Ttr) :=
      mul_le_mul_of_nonneg_left hub_rot hp1
    have hmul_vib : p.2 * (eVib R T₀ Ttr - eVib R T₀ Tvib) ≤ p.2 * (R * Ttr) :=
      mul_le_mul_of_nonneg_left hub_vib hp2
    have hsum_RT : (p.1 + p.2) * (R * Ttr) ≤ (3 / 5) * (R * Ttr) :=
      mul_le_mul_of_nonneg_right hpsum (mul_pos hR hTtr).le
    refine ⟨?_, ?_, ?_⟩
    · rw [eTr_apply]; linarith [mul_pos hR hTtr]
    · have : 0 < 1 - p.1 := by linarith
      positivity
    · have : 0 < 1 - p.2 := by linarith
      positivity
  have hconc := concaveOn_entropyAlongParams (Ttr := Ttr) (Trot := Trot) (Tvib := Tvib)
    hδ hR hT₀ hT_conv hT_pos
  set w1 : ℝ := (5 / 3) * θrot
  set w2 : ℝ := (5 / 3) * θvib
  set w0 : ℝ := 1 - w1 - w2
  have hw0 : 0 ≤ w0 := by dsimp only [w0, w1, w2]; linarith
  have hw1 : 0 ≤ w1 := by dsimp only [w1]; positivity
  have hw2 : 0 ≤ w2 := by dsimp only [w2]; positivity
  have hv0 : ((0 : ℝ), (0 : ℝ)) ∈ Tset := ⟨le_rfl, le_rfl, by norm_num⟩
  have hv1 : ((3 / 5 : ℝ), (0 : ℝ)) ∈ Tset := ⟨by norm_num, le_rfl, by norm_num⟩
  have hv2 : ((0 : ℝ), (3 / 5 : ℝ)) ∈ Tset := ⟨le_rfl, by norm_num, by norm_num⟩
  rcases eq_or_lt_of_le (show 0 ≤ w0 + w1 by linarith) with hw01_eq | hw01_pos
  · have hw0_zero : w0 = 0 := by linarith
    have hw1_zero : w1 = 0 := by linarith
    have hθrot_zero : θrot = 0 := by dsimp only [w1] at hw1_zero; linarith
    have hθvib_eq : θvib = 3 / 5 := by dsimp only [w0, w1, w2] at hw0_zero; linarith
    rw [hθrot_zero, hθvib_eq]
    exact entropyAlongParams_zero_le_zero_right hδ hR hT₀ hTtr hTrot hTvib (by norm_num) le_rfl
  · set a : ℝ := w0 / (w0 + w1)
    set b : ℝ := w1 / (w0 + w1)
    have ha : 0 ≤ a := div_nonneg hw0 hw01_pos.le
    have hb : 0 ≤ b := div_nonneg hw1 hw01_pos.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hw01_pos.ne']
    have hmid_mem : a • ((0 : ℝ), (0 : ℝ)) + b • ((3 / 5 : ℝ), (0 : ℝ)) ∈ Tset :=
      hT_conv hv0 hv1 ha hb hab
    have hconc12 := hconc.2 hv0 hv1 ha hb hab
    have hconc123 := hconc.2 hmid_mem hv2 hw01_pos.le hw2
      (show (w0 + w1) + w2 = 1 by dsimp only [w0]; ring)
    have hpt_eq : (w0 + w1) • (a • ((0 : ℝ), (0 : ℝ)) + b • ((3 / 5 : ℝ), (0 : ℝ))) +
        w2 • ((0 : ℝ), (3 / 5 : ℝ)) = (θrot, θvib) := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        dsimp only [a, b]
        field_simp [hw01_pos.ne']
        dsimp only [w1]
        ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, add_zero, zero_add]
        dsimp only [w2]
        ring
    rw [hpt_eq] at hconc123
    have hmul12 := mul_le_mul_of_nonneg_left hconc12 hw01_pos.le
    have hleft_v := entropyAlongParams_zero_le_left_zero
      (Ttr := Ttr) (Trot := Trot) (Tvib := Tvib)
      hδ hδ_le hR hT₀ hTtr hTrot hTvib (by norm_num) le_rfl
    have hright_v := entropyAlongParams_zero_le_zero_right
      (Ttr := Ttr) (Trot := Trot) (Tvib := Tvib)
      hδ hR hT₀ hTtr hTrot hTvib (by norm_num) le_rfl
    simp only [smul_eq_mul] at hconc123 hmul12
    have hcomb_val : (w0 + w1) * (a * entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 +
        b * entropyAlongParams δ R T₀ Ttr Trot Tvib (3 / 5) 0) +
        w2 * entropyAlongParams δ R T₀ Ttr Trot Tvib 0 (3 / 5) =
        w0 * entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 +
        w1 * entropyAlongParams δ R T₀ Ttr Trot Tvib (3 / 5) 0 +
        w2 * entropyAlongParams δ R T₀ Ttr Trot Tvib 0 (3 / 5) := by
      dsimp only [a, b]; field_simp [hw01_pos.ne']
    have hlow : entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 ≤
        w0 * entropyAlongParams δ R T₀ Ttr Trot Tvib 0 0 +
        w1 * entropyAlongParams δ R T₀ Ttr Trot Tvib (3 / 5) 0 +
        w2 * entropyAlongParams δ R T₀ Ttr Trot Tvib 0 (3 / 5) := by
      have h1 := mul_le_mul_of_nonneg_left hleft_v hw1
      have h2 := mul_le_mul_of_nonneg_left hright_v hw2
      have hwsum : w0 + w1 + w2 = 1 := by dsimp only [w0]; ring
      nlinarith
    linarith

end Papers.arxiv_2202_10906
