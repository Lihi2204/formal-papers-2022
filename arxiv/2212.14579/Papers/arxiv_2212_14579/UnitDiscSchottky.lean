module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. V. Dovbush, "Schottky's theorem in
   $\mathbb{C}^n$", arXiv:2212.14579 (v1), https://arxiv.org/abs/2212.14579v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2212_14579.Defs
public import Papers.arxiv_2212_14579.NormalFamilies
public import TauCeti.Analysis.Complex.Conformal.Moebius

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quantitative Unit-Disc Schottky Bound via Möbius Automorphisms and Marty's Criterion

Formalization of the one-dimensional quantitative Schottky estimate in P. V. Dovbush,
*"Schottky's theorem in $\mathbb{C}^n$"* (`arXiv:2212.14579v1`, lines 118–168), built on canonical
`Complex.unitDisc`, `Complex.discAutMap`, `TauCeti.unitDiscMoebius`, `Complex.sphericalDeriv`, and
the shared definitions in `Papers.arxiv_2212_14579.Defs`: Möbius automorphisms on
`Complex.unitDisc`, normality of $\mathbf{G} \circ \mathrm{Aut}(\Delta)$ and positivity of
`martySchottkyConst`, the invariant Marty–Poincaré estimate, and Theorem 0.4
(`\label{ch2:thm:schottky1}`, eq. `(0.2)` `\label{eq2}`) with principal-branch sharpness and
joint non-vacuity witness.
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2212_14579

/-! ### Möbius automorphisms of `Complex.unitDisc` and `TauCeti.unitDiscMoebius` bridge -/

section UnitDiscAutomorphisms

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma discAutMap_neg_eq_formula (a : ℂ) :
    Complex.discAutMap (-a) = fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w) := by
  ext w
  rw [Complex.discAutMap_def, map_neg, neg_mul, ← sub_eq_add_neg, add_comm (-a) w,
    ← sub_eq_add_neg]

/-- Bridge identifying `TauCeti.unitDiscMoebius a z` with `Complex.discAutMap (-a) z`. -/
theorem coe_unitDiscMoebius_eq_discAutMap (a z : Complex.UnitDisc) :
    (TauCeti.unitDiscMoebius a z : ℂ) = Complex.discAutMap (-(a : ℂ)) (z : ℂ) := by
  rw [TauCeti.coe_unitDiscMoebius, discAutMap_neg_eq_formula]

/-- At `0`, `Complex.discAutMap (-a) 0 = -a` (`arXiv:2212.14579v1`, line 127). -/
theorem discAutMap_neg_zero (a : ℂ) : Complex.discAutMap (-a) 0 = -a := by
  simp

/-- At `a : ℂ`, `Complex.discAutMap (-a) a = 0` (`arXiv:2212.14579v1`, line 126). -/
theorem discAutMap_neg_self (a : ℂ) :
    Complex.discAutMap (-a) a = 0 := by
  rw [discAutMap_neg_eq_formula]
  simp

/-- Complex derivative of `Complex.discAutMap (-a)` at `w ∈ Complex.unitDisc`. -/
theorem hasDerivAt_discAutMap_neg {a w : ℂ} (ha : a ∈ Complex.unitDisc)
    (hw : w ∈ Complex.unitDisc) :
    HasDerivAt (Complex.discAutMap (-a))
      ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * w) ^ 2) w := by
  rw [Complex.mem_unitDisc_iff] at ha hw
  have hden : 1 - starRingEnd ℂ a * w ≠ 0 := by
    intro hzero
    have hnorm : ‖starRingEnd ℂ a * w‖ = 1 := by
      rw [(sub_eq_zero.mp hzero).symm, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg a, norm_nonneg w]
  have hconj : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  rw [discAutMap_neg_eq_formula, ← hconj]
  exact TauCeti.hasDerivAt_unitDiscMoebiusFormula a w hden

/-- At `0`, `deriv (Complex.discAutMap (-a)) 0 = 1 - ‖a‖ ^ 2` for `a ∈ Complex.unitDisc`. -/
theorem deriv_discAutMap_neg_zero {a : ℂ} (ha : a ∈ Complex.unitDisc) :
    deriv (Complex.discAutMap (-a)) 0 = 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  simpa using (hasDerivAt_discAutMap_neg ha Complex.zero_mem_unitDisc).deriv

/-- For `a ∈ Complex.unitDisc`, `Complex.discAutMap (-a)` maps `Complex.unitDisc` into itself. -/
theorem mapsTo_discAutMap_neg {a : ℂ} (ha : a ∈ Complex.unitDisc) :
    Set.MapsTo (Complex.discAutMap (-a)) Complex.unitDisc Complex.unitDisc := by
  intro w hw
  rw [Complex.mem_unitDisc_iff] at ha hw ⊢
  have hcoe := coe_unitDiscMoebius_eq_discAutMap
    (Complex.UnitDisc.mk a ha) (Complex.UnitDisc.mk w hw)
  simp only [Complex.UnitDisc.coe_mk] at hcoe
  rw [← hcoe]
  exact (TauCeti.unitDiscMoebius (Complex.UnitDisc.mk a ha)
    (Complex.UnitDisc.mk w hw)).norm_lt_one

/-- For `a ∈ Complex.unitDisc`, `Complex.discAutMap (-a)` is holomorphic on `Complex.unitDisc`. -/
theorem differentiableOn_discAutMap_neg {a : ℂ} (ha : a ∈ Complex.unitDisc) :
    DifferentiableOn ℂ (Complex.discAutMap (-a)) Complex.unitDisc :=
  fun _ hw ↦ (hasDerivAt_discAutMap_neg ha hw).differentiableAt.differentiableWithinAt

/-- Inverse identity on `Complex.unitDisc`: `Complex.discAutMap a (Complex.discAutMap (-a) w) = w`.
-/
theorem discAutMap_comp_discAutMap_neg {a w : ℂ} (ha : a ∈ Complex.unitDisc)
    (hw : w ∈ Complex.unitDisc) :
    Complex.discAutMap a (Complex.discAutMap (-a) w) = w := by
  have ha' : ‖a‖ < 1 := Complex.mem_unitDisc_iff.mp ha
  have hw' : ‖w‖ < 1 := Complex.mem_unitDisc_iff.mp hw
  have hden : 1 - starRingEnd ℂ a * w ≠ 0 := by
    intro h0
    have hn : ‖starRingEnd ℂ a * w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, Complex.norm_conj] at hn
    nlinarith [norm_nonneg a, norm_nonneg w]
  have h1a : 1 - starRingEnd ℂ a * a ≠ 0 := by
    intro h0
    have hn : ‖starRingEnd ℂ a * a‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, Complex.norm_conj] at hn
    nlinarith [norm_nonneg a]
  rw [Complex.discAutMap_def, discAutMap_neg_eq_formula]
  dsimp only
  have hnum : a + (w - a) / (1 - starRingEnd ℂ a * w) =
      w * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) := by
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  have hsub : 1 + starRingEnd ℂ a * ((w - a) / (1 - starRingEnd ℂ a * w)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * w) := by
    rw [eq_div_iff hden, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [hnum, hsub, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ w h1a]

end UnitDiscAutomorphisms

/-! ### Normality of $\mathbf{G} \circ \mathrm{Aut}(\Delta)$ and the Marty–Schottky constant -/

section MartySchottkyConstant

/-- Precomposition with `unitDiscAutSet` preserves `omittingTwoFamily Complex.unitDisc`. -/
theorem omittingTwoCompAutFamily_subset_omittingTwoFamily :
    omittingTwoCompAutFamily ⊆ omittingTwoFamily Complex.unitDisc := by
  intro g hg
  obtain ⟨f, hf, φ, hφ, rfl⟩ := mem_omittingTwoCompAutFamily_iff.mp hg
  obtain ⟨a, ha, rfl⟩ := mem_unitDiscAutSet_iff.mp hφ
  obtain ⟨hf_diff, hf_omit⟩ := mem_omittingTwoFamily_iff.mp hf
  exact mem_omittingTwoFamily_iff.mpr
    ⟨hf_diff.comp (differentiableOn_discAutMap_neg ha) (mapsTo_discAutMap_neg ha),
      fun z hz ↦ hf_omit (Complex.discAutMap (-a) z) (mapsTo_discAutMap_neg ha hz)⟩

/-- By Montel's Great Theorem, `omittingTwoCompAutFamily` is normal in `Complex.unitDisc`. -/
theorem isNormalFamilyIn_omittingTwoCompAutFamily :
    IsNormalFamilyIn omittingTwoCompAutFamily Complex.unitDisc := by
  have hG : IsNormalFamilyIn (omittingTwoFamily Complex.unitDisc) Complex.unitDisc := by
    rw [Complex.unitDisc_eq_ball]
    exact isNormalFamilyIn_of_omits_two Metric.isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun _ hf ↦ (mem_omittingTwoFamily_iff.mp hf).1) zero_ne_one
      (fun _ hf ↦ (mem_omittingTwoFamily_iff.mp hf).2)
  exact hG.mono_family omittingTwoCompAutFamily_subset_omittingTwoFamily

private lemma two_add_mem_omittingTwoFamily :
    (fun z : ℂ ↦ (2 : ℂ) + z) ∈ omittingTwoFamily Complex.unitDisc := by
  refine mem_omittingTwoFamily_iff.mpr ⟨(differentiable_id.const_add 2).differentiableOn, ?_⟩
  intro z hz
  rw [Complex.mem_unitDisc_iff] at hz
  have hgt1 : 1 < ‖(2 : ℂ) + z‖ := by
    have htri : ‖(2 : ℂ)‖ ≤ ‖(2 : ℂ) + z‖ + ‖z‖ := by
      simpa using norm_sub_le ((2 : ℂ) + z) z
    linarith [show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hgt1; linarith,
    fun h1 ↦ by rw [h1, norm_one] at hgt1; linarith⟩

/-- Explicit membership `1 / 5 ∈ martySchottkySet`, witnessed by `z ↦ 2 + z`. -/
theorem one_fifth_mem_martySchottkySet : (1 / 5 : ℝ) ∈ martySchottkySet := by
  rw [martySchottkySet_def]
  let f : ℂ → ℂ := fun z ↦ (2 : ℂ) + z
  have hcomp_eq : f ∘ Complex.discAutMap (-0) = f := by ext w; simp [f]
  refine ⟨f, mem_omittingTwoCompAutFamily_iff.mpr
    ⟨f, two_add_mem_omittingTwoFamily, Complex.discAutMap (-0),
      mem_unitDiscAutSet_iff.mpr ⟨0, Complex.zero_mem_unitDisc, rfl⟩, hcomp_eq.symm⟩, ?_⟩
  dsimp only
  rw [Complex.sphericalDeriv_complex_eq, show deriv f 0 = 1 by simp [f], show f 0 = 2 by simp [f]]
  norm_num

/-- `martySchottkySet` is nonempty. -/
theorem martySchottkySet_nonempty : martySchottkySet.Nonempty :=
  ⟨1 / 5, one_fifth_mem_martySchottkySet⟩

/-- By Montel's Great Theorem and Marty's criterion at `{0}`, `martySchottkySet` is bounded
above. -/
theorem martySchottkySet_bddAbove : BddAbove martySchottkySet := by
  by_contra hunb
  rw [not_bddAbove_iff] at hunb
  have hstep : ∀ n : ℕ, ∃ g ∈ omittingTwoCompAutFamily,
      (n : ℝ) < Complex.sphericalDeriv g 0 := by
    intro n
    obtain ⟨y, hy, hlt⟩ := hunb (n : ℝ)
    rw [martySchottkySet_def] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨g, hg, hlt⟩
  choose u hu_mem hu_gt using hstep
  have hu_omit := fun n ↦ omittingTwoCompAutFamily_subset_omittingTwoFamily (hu_mem n)
  have hu_diff := fun n ↦ (mem_omittingTwoFamily_iff.mp (hu_omit n)).1
  have hnorm : Complex.IsNormalFamilyOn u Complex.unitDisc := by
    rw [Complex.unitDisc_eq_ball] at hu_diff ⊢
    exact isNormalFamilyOn_of_omits_two Metric.isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected hu_diff zero_ne_one
      fun n z hz ↦ (mem_omittingTwoFamily_iff.mp (hu_omit n)).2 z
        (Complex.unitDisc_eq_ball.symm ▸ hz)
  obtain ⟨M, hM⟩ := Complex.bounded_sphericalDeriv_of_isNormalFamilyOn
    Complex.isOpen_unitDisc hu_diff hnorm {0}
    (singleton_subset_iff.mpr Complex.zero_mem_unitDisc) isCompact_singleton
  let N : ℕ := Nat.ceil (max M 0) + 1
  have hM_lt : M < (N : ℝ) := by
    calc M ≤ max M 0 := le_max_left _ _
      _ ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      _ < (N : ℝ) := by dsimp [N]; push_cast; linarith
  linarith [hM N 0 (mem_singleton 0), hu_gt N]

/-- Explicit lower bound `1 / 5 ≤ martySchottkyConst`. -/
theorem one_fifth_le_martySchottkyConst : (1 / 5 : ℝ) ≤ martySchottkyConst := by
  rw [martySchottkyConst_def]
  exact le_csSup martySchottkySet_bddAbove one_fifth_mem_martySchottkySet

/-- `martySchottkyConst` is strictly positive. -/
theorem martySchottkyConst_pos : 0 < martySchottkyConst := by
  linarith [one_fifth_le_martySchottkyConst]

/-- `martySchottkyConst` is nonnegative. -/
theorem martySchottkyConst_nonneg : 0 ≤ martySchottkyConst :=
  martySchottkyConst_pos.le

/-- For `f ∈ omittingTwoFamily Complex.unitDisc` and `a ∈ Complex.unitDisc`, the origin spherical
derivative of `f ∘ Complex.discAutMap (-a)` is at most `martySchottkyConst`. -/
theorem sphericalDeriv_comp_discAutMap_zero_le {f : ℂ → ℂ}
    (hf : f ∈ omittingTwoFamily Complex.unitDisc)
    {a : ℂ} (ha : a ∈ Complex.unitDisc) :
    Complex.sphericalDeriv (f ∘ Complex.discAutMap (-a)) 0 ≤ martySchottkyConst := by
  rw [martySchottkyConst_def]
  refine le_csSup martySchottkySet_bddAbove ?_
  rw [martySchottkySet_def]
  exact ⟨f ∘ Complex.discAutMap (-a),
    mem_omittingTwoCompAutFamily_iff.mpr
      ⟨f, hf, Complex.discAutMap (-a), mem_unitDiscAutSet_iff.mpr ⟨a, ha, rfl⟩, rfl⟩, rfl⟩

/-- **Invariant Marty–Poincaré Inequality on `Complex.unitDisc`**: every holomorphic function `f`
on `Complex.unitDisc` omitting `0` and `1` satisfies
`‖deriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2) ≤ martySchottkyConst` at every
`z ∈ Complex.unitDisc`. -/
theorem marty_poincare_unitDisc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.unitDisc)
    (homit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1)
    {z : ℂ} (hz : z ∈ Complex.unitDisc) :
    ‖deriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2) ≤ martySchottkyConst := by
  have hna : -z ∈ Complex.unitDisc := by simpa [Complex.mem_unitDisc_iff] using hz
  have hbound :=
    sphericalDeriv_comp_discAutMap_zero_le (mem_omittingTwoFamily_iff.mpr ⟨hf, homit⟩) hna
  rw [Complex.sphericalDeriv_complex_eq, deriv_comp 0
    (by rw [Complex.discAutMap_apply_zero, neg_neg]
        exact (hf z hz).differentiableAt (Complex.isOpen_unitDisc.mem_nhds hz))
    (hasDerivAt_discAutMap_neg hna Complex.zero_mem_unitDisc).differentiableAt,
    deriv_discAutMap_neg_zero hna] at hbound
  simp only [Function.comp_apply, Complex.discAutMap_apply_zero, neg_neg, norm_neg,
    norm_mul] at hbound
  have hsub_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have := Complex.mem_unitDisc_iff.mp hz; nlinarith [norm_nonneg z]
  have hnorm_sub : ‖(1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖z‖ ^ 2 := by
    rw [show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsub_pos]
  rwa [hnorm_sub] at hbound

end MartySchottkyConstant

/-! ### Quantitative unit-disc Schottky bounds and principal-branch sharpness -/

section QuantitativeUnitDiscSchottky

private lemma hasDerivAt_arctan_norm_of_ne_zero {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hne : u t ≠ 0) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ Real.arctan ‖u s‖) d t ∧
      |d| ≤ ‖u'‖ / (1 + ‖u t‖ ^ 2) := by
  have hre : HasDerivAt (fun s ↦ (u s).re) u'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him : HasDerivAt (fun s ↦ (u s).im) u'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hsq : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * ((u t).re * u'.re + (u t).im * u'.im)) t := by
    rw [show (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ (u s).re * (u s).re + (u s).im * (u s).im by
      ext s; rw [complex_norm_sq_eq]; ring]
    convert (hre.mul hre).add (him.mul him) using 1; ring
  have hpos : 0 < ‖u t‖ := norm_pos_iff.mpr hne
  have hnorm : HasDerivAt (fun s ↦ ‖u s‖) (((u t).re * u'.re + (u t).im * u'.im) / ‖u t‖) t := by
    rw [show (fun s ↦ ‖u s‖) = fun s ↦ Real.sqrt (‖u s‖ ^ 2) by
      ext s; exact (Real.sqrt_sq (norm_nonneg (u s))).symm]
    refine (hsq.sqrt (sq_pos_of_pos hpos).ne').congr_deriv ?_
    rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']
  refine ⟨_, hnorm.arctan, ?_⟩
  have hcs : |(u t).re * u'.re + (u t).im * u'.im| ≤ ‖u t‖ * ‖u'‖ := by
    rw [← show (starRingEnd ℂ (u t) * u').re = (u t).re * u'.re + (u t).im * u'.im by simp]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  have hdiv_le : |((u t).re * u'.re + (u t).im * u'.im) / ‖u t‖| ≤ ‖u'‖ := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; simpa [mul_comm] using hcs
  have hden_pos : 0 < 1 + ‖u t‖ ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hdiv_le hden_pos.le

/-- **Tight Radial Arctangent Oscillation Bound on `Complex.unitDisc`**: for every holomorphic
function `f` on `Complex.unitDisc` omitting `0` and `1`, every `r ∈ (0, 1)`, and every `z : ℂ`
with `‖z‖ ≤ r`, `|Real.arctan ‖f z‖ - Real.arctan ‖f 0‖| ≤ r * martySchottkyConst / (1 - r ^ 2)`. -/
theorem abs_arctan_norm_sub_le_unitDisc_tight {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.unitDisc)
    (homit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    |Real.arctan ‖f z‖ - Real.arctan ‖f 0‖| ≤ r * martySchottkyConst / (1 - r ^ 2) := by
  obtain ⟨_, hr1⟩ := hr
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  let C : ℝ := r * martySchottkyConst / (1 - r ^ 2)
  let g : ℝ → ℝ := fun t ↦ Real.arctan ‖f ((t : ℂ) * z)‖
  have hstep : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt g d t ∧ ‖d‖ ≤ C := by
    intro t ⟨ht0, ht1⟩
    let w : ℂ := (t : ℂ) * z
    have hw_r : ‖w‖ ≤ r := by
      have hw_le : ‖w‖ ≤ ‖z‖ := by
        dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg z) ht1
      exact hw_le.trans hz
    have hw_disc : w ∈ Complex.unitDisc := Complex.mem_unitDisc_iff.mpr (hw_r.trans_lt hr1)
    have hf_at : HasDerivAt f (deriv f w) w :=
      ((hf w hw_disc).differentiableAt (Complex.isOpen_unitDisc.mem_nhds hw_disc)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      rw [show (fun s : ℝ ↦ (s : ℂ) * z) = fun s : ℝ ↦ s • z by
        ext s; simp [Complex.real_smul]]
      simpa using (hasDerivAt_id t).smul_const z
    obtain ⟨d, hd, hd_le⟩ :=
      hasDerivAt_arctan_norm_of_ne_zero (HasDerivAt.scomp t hf_at hlin) (homit w hw_disc).1
    refine ⟨d, hd, ?_⟩
    rw [Real.norm_eq_abs]
    have h1w2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hw_r.trans_lt hr1]
    have hquot : ‖deriv f w‖ / (1 + ‖f w‖ ^ 2) ≤ martySchottkyConst / (1 - r ^ 2) := by
      have h1 : ‖deriv f w‖ / (1 + ‖f w‖ ^ 2) ≤ martySchottkyConst / (1 - ‖w‖ ^ 2) := by
        rw [le_div_iff₀ h1w2]
        simpa [div_mul_eq_mul_div] using marty_poincare_unitDisc hf homit hw_disc
      exact h1.trans (div_le_div_of_nonneg_left martySchottkyConst_nonneg h1r2
        (by nlinarith [norm_nonneg w]))
    have hmul_z : ‖z • deriv f w‖ / (1 + ‖f w‖ ^ 2) ≤ C := by
      rw [smul_eq_mul, norm_mul, mul_comm ‖z‖, mul_div_assoc]
      calc ‖deriv f w‖ * (‖z‖ / (1 + ‖f w‖ ^ 2))
          = (‖deriv f w‖ / (1 + ‖f w‖ ^ 2)) * ‖z‖ := by ring
        _ ≤ (martySchottkyConst / (1 - r ^ 2)) * r :=
            mul_le_mul hquot hz (norm_nonneg z) (div_nonneg martySchottkyConst_nonneg h1r2.le)
        _ = C := by dsimp [C]; ring
    exact hd_le.trans hmul_z
  have hstep_all : ∀ t : ℝ, ∃ d : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HasDerivAt g d t ∧ ‖d‖ ≤ C := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨d, hd, hle⟩ := hstep t ht; exact ⟨d, fun _ ↦ ⟨hd, hle⟩⟩
    · exact ⟨0, fun h ↦ (ht h).elim⟩
  choose f' hf' using hstep_all
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun t ht ↦ ((hf' t ht).1).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hf' t (Set.Ico_subset_Icc_self ht)).1).hasDerivWithinAt)
    (fun t ht ↦ (hf' t (Set.Ico_subset_Icc_self ht)).2) 1 ⟨zero_le_one, le_rfl⟩
  simpa [g, Real.norm_eq_abs, C] using hmvt

/-- **Radial Arctangent Oscillation Bound on `Complex.unitDisc`**: for every holomorphic function
`f` on `Complex.unitDisc` omitting `0` and `1`, every `r ∈ (0, 1)`, and every `z : ℂ` with
`‖z‖ ≤ r`,
`|Real.arctan ‖f z‖ - Real.arctan ‖f 0‖| ≤ 2 * r * martySchottkyConst / (1 - r ^ 2)`. -/
theorem abs_arctan_norm_sub_le_unitDisc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.unitDisc)
    (homit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    |Real.arctan ‖f z‖ - Real.arctan ‖f 0‖| ≤ 2 * r * martySchottkyConst / (1 - r ^ 2) := by
  have hnonneg : 0 ≤ r * martySchottkyConst / (1 - r ^ 2) :=
    div_nonneg (mul_nonneg hr.1.le martySchottkyConst_nonneg) (by nlinarith [hr.1, hr.2])
  linarith [abs_arctan_norm_sub_le_unitDisc_tight hf homit hr hz,
    show 2 * r * martySchottkyConst / (1 - r ^ 2) =
      2 * (r * martySchottkyConst / (1 - r ^ 2)) by ring]

/-- **Unconditional Unit-Disc Schottky Arctangent Bound**: for every holomorphic function `f` on
`Complex.unitDisc` omitting `0` and `1` with `‖f 0‖ < M`, every `r ∈ (0, 1)`, and every `z : ℂ`
with `‖z‖ ≤ r`,
`Real.arctan ‖f z‖ < Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2)`. -/
theorem schottky_unitDisc_arctan {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.unitDisc)
    (homit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1)
    {M : ℝ} (hf0 : ‖f 0‖ < M) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    Real.arctan ‖f z‖ < Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) := by
  have hsub : Real.arctan ‖f z‖ - Real.arctan ‖f 0‖ ≤
      2 * r * martySchottkyConst / (1 - r ^ 2) :=
    (le_abs_self _).trans (abs_arctan_norm_sub_le_unitDisc hf homit hr hz)
  linarith [Real.arctan_strictMono hf0]

/-- **Quantitative Unit-Disc Schottky Tangent Bound**: for every holomorphic function `f` on
`Complex.unitDisc` omitting `0` and `1` with `‖f 0‖ < M`, every `r ∈ (0, 1)`, and every `z : ℂ`
with `‖z‖ ≤ r`, under `Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2`,
one has `‖f z‖ < Real.tan (Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2))`. -/
theorem schottky_unitDisc_tan {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.unitDisc)
    (homit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1)
    {M : ℝ} (hf0 : ‖f 0‖ < M) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : ℂ} (hz : ‖z‖ ≤ r)
    (hangle : Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2) :
    ‖f z‖ < Real.tan (Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2)) := by
  have harc := schottky_unitDisc_arctan hf homit hf0 hr hz
  have hmem₁ := Real.arctan_mem_Ioo ‖f z‖
  have htan := Real.strictMonoOn_tan hmem₁ ⟨hmem₁.1.trans harc, hangle⟩ harc
  rwa [Real.tan_arctan] at htan

/-- **Half-Open Interval Unit-Disc Schottky Tangent Bound**: for every holomorphic function `f` on
`Complex.unitDisc` omitting `0` and `1` with `‖f 0‖ < M`, every `r ∈ [0, 1)`, and every `z : ℂ`
with `‖z‖ < r`, under `Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2`,
one has `‖f z‖ < Real.tan (Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2))`. -/
theorem schottky_unitDisc_tan_Ico {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Complex.unitDisc)
    (homit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1)
    {M : ℝ} (hf0 : ‖f 0‖ < M) {r : ℝ} (hr : r ∈ Set.Ico 0 1) {z : ℂ} (hz : ‖z‖ < r)
    (hangle : Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2) :
    ‖f z‖ < Real.tan (Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2)) :=
  schottky_unitDisc_tan hf homit hf0 ⟨(norm_nonneg z).trans_lt hz, hr.2⟩ hz.le hangle

/-- For every `0 < M`, there exists an explicit positive threshold `r_max ∈ (0, 1)` such that
`Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2` for all
`r ∈ (0, r_max)`. -/
theorem exists_radius_arctan_lt_pi_div_two {M : ℝ} (hM : 0 < M) :
    ∃ r_max ∈ Set.Ioo 0 1, ∀ r ∈ Set.Ioo 0 r_max,
      Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2 := by
  have hgap_eq : Real.pi / 2 - Real.arctan M = Real.arctan M⁻¹ := (Real.arctan_inv_of_pos hM).symm
  have hgap_pos : 0 < Real.arctan M⁻¹ := Real.arctan_pos.mpr (inv_pos.mpr hM)
  have hL_pos : 0 < martySchottkyConst := martySchottkyConst_pos
  let r_max : ℝ := min (1 / 2) (Real.arctan M⁻¹ / (4 * martySchottkyConst))
  refine ⟨r_max, ⟨lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun r ⟨hr0, hr_lt⟩ ↦ ?_⟩
  have hr_half : r < 1 / 2 := hr_lt.trans_le (min_le_left _ _)
  have h1r2 : 1 / 2 < 1 - r ^ 2 := by nlinarith
  have h4rL : 4 * r * martySchottkyConst < Real.arctan M⁻¹ := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 4 * martySchottkyConst)).mp
      (hr_lt.trans_le (min_le_right _ _))]
  have hterm : 2 * r * martySchottkyConst / (1 - r ^ 2) < 4 * r * martySchottkyConst := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 - r ^ 2)]; nlinarith [mul_pos hr0 hL_pos]
  linarith

private lemma exists_radius_two_mul_div_one_sub_sq {K A : ℝ} (hK : 0 < K) (hA : 0 < A) :
    ∃ r ∈ Set.Ioo 0 1, 2 * r * K / (1 - r ^ 2) = A := by
  let S : ℝ := Real.sqrt (K ^ 2 + A ^ 2)
  have hS_sq : S ^ 2 = K ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hS_gt_K : K < S := by nlinarith [sq_pos_of_pos hA, Real.sqrt_nonneg (K ^ 2 + A ^ 2)]
  have hS_lt_KA : S < K + A := by nlinarith [Real.sqrt_nonneg (K ^ 2 + A ^ 2)]
  let r : ℝ := (-K + S) / A
  have hr0 : 0 < r := div_pos (by linarith) hA
  have hr1 : r < 1 := (div_lt_one hA).mpr (by linarith)
  refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
  rw [div_eq_iff (by nlinarith : 1 - r ^ 2 ≠ 0)]
  have hAr : A * r = -K + S := mul_div_cancel₀ (-K + S) hA.ne'
  nlinarith [show A ^ 2 * r ^ 2 = (-K + S) ^ 2 by nlinarith]

/-- **Failure of the Unguarded Tangent Bound Over All `r ∈ (0, 1)` for Every Constant `L : ℝ`**:
without the principal-branch condition, for every `L : ℝ` there exist `f`, `M > 0` with `‖f 0‖ < M`,
`r ∈ (0, 1)`, and `z` with `‖z‖ < r` away from poles of `tan` violating the tangent bound. -/
theorem not_schottky_unitDisc_tan_unrestricted (L : ℝ) :
    ∃ (f : ℂ → ℂ) (M r : ℝ) (z : ℂ),
      DifferentiableOn ℂ f Complex.unitDisc ∧
      (∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1) ∧
      0 < M ∧ ‖f 0‖ < M ∧
      r ∈ Set.Ioo 0 1 ∧ ‖z‖ < r ∧
      1 - r ^ 2 ≠ 0 ∧
      Real.cos (Real.arctan M + 2 * r * L / (1 - r ^ 2)) ≠ 0 ∧
      ¬ (‖f z‖ < Real.tan (Real.arctan M + 2 * r * L / (1 - r ^ 2))) := by
  have hconst_omit : ∀ w ∈ Complex.unitDisc, (2 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  rcases lt_trichotomy L 0 with hL_neg | rfl | hL_pos
  · obtain ⟨r, hr, hr_eq⟩ := exists_radius_two_mul_div_one_sub_sq
      (neg_pos.mpr hL_neg) (Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 3))
    have hangle : Real.arctan 3 + 2 * r * L / (1 - r ^ 2) = 0 := by
      linarith [show 2 * r * L / (1 - r ^ 2) = -(2 * r * (-L) / (1 - r ^ 2)) by ring]
    refine ⟨fun _ ↦ 2, 3, r, 0, differentiableOn_const 2, hconst_omit, by norm_num, by norm_num,
      hr, by simpa using hr.1, by nlinarith [hr.1, hr.2], ?_, ?_⟩
    · rw [hangle, Real.cos_zero]; exact one_ne_zero
    · rw [hangle, Real.tan_zero]; norm_num
  · obtain ⟨hf_diff, hf_omit⟩ := mem_omittingTwoFamily_iff.mp two_add_mem_omittingTwoFamily
    refine ⟨fun w ↦ (2 : ℂ) + w, 9 / 4, 3 / 4, 1 / 2, hf_diff, hf_omit, by norm_num,
      by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_, ?_⟩
    · simp only [mul_zero, zero_div, add_zero]; exact (Real.cos_arctan_pos (9 / 4)).ne'
    · simp only [mul_zero, zero_div, add_zero, Real.tan_arctan]
      rw [show ‖(2 : ℂ) + 1 / 2‖ = 5 / 2 by norm_num]; norm_num
  · obtain ⟨r, hr, hr_eq⟩ := exists_radius_two_mul_div_one_sub_sq hL_pos
      (by linarith [Real.arctan_lt_pi_div_two 3, Real.pi_pos] :
        0 < 3 * Real.pi / 4 - Real.arctan 3)
    have hangle : Real.arctan 3 + 2 * r * L / (1 - r ^ 2) = 3 * Real.pi / 4 := by linarith
    have h3pi4 : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
    refine ⟨fun _ ↦ 2, 3, r, 0, differentiableOn_const 2, hconst_omit, by norm_num, by norm_num,
      hr, by simpa using hr.1, by nlinarith [hr.1, hr.2], ?_, ?_⟩
    · rw [hangle, h3pi4, Real.cos_pi_sub, Real.cos_pi_div_four]
      linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
    · rw [hangle, h3pi4, Real.tan_pi_sub, Real.tan_pi_div_four]; norm_num

/-- **No Universal Constant for the Unrestricted Tangent Inequality Across All Radii**:
there does not exist any real constant `L` making the unrestricted tangent inequality hold for all
holomorphic functions on `Complex.unitDisc` omitting `0` and `1` across all radii `r ∈ (0, 1)`. -/
theorem not_exists_const_schottky_unitDisc_tan_all_radii :
    ¬ ∃ L : ℝ, ∀ (f : ℂ → ℂ) (M r : ℝ) (z : ℂ),
      DifferentiableOn ℂ f Complex.unitDisc →
      (∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1) →
      ‖f 0‖ < M →
      r ∈ Set.Ioo 0 1 →
      ‖z‖ < r →
      ‖f z‖ < Real.tan (Real.arctan M + 2 * r * L / (1 - r ^ 2)) := by
  rintro ⟨L, hL⟩
  obtain ⟨f, M, r, z, hf, homit, _, hf0, hr, hzr, _, _, hnot⟩ :=
    not_schottky_unitDisc_tan_unrestricted L
  exact hnot (hL f M r z hf homit hf0 hr hzr)

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hlt : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have hpow : (5 / 6 : ℝ) ^ 6 < Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 < Real.exp (-1 / 6) ^ 6 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      _ = Real.exp (6 * (-1 / 6)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at hpow
  exact hpow.trans (by norm_num)

/-- **Joint Non-Vacuity Witness for `schottky_unitDisc_tan`**: `f z = Complex.exp (1 + z)` on
`Complex.unitDisc` omits `0` and `1` with `‖f 0‖ < 3`, and there exist `r ∈ (0, 1)` and
`z ∈ Complex.unitDisc` with `z ≠ 0`, `‖z‖ < r`, and `f z ≠ f 0` satisfying both the principal-branch
angle condition and `schottky_unitDisc_tan`. -/
theorem exists_schottky_unitDisc_tan_witness :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (1 + z)
    DifferentiableOn ℂ f Complex.unitDisc ∧
      (∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1) ∧
      ‖f 0‖ < 3 ∧
      ∃ r ∈ Set.Ioo 0 1, ∃ z ∈ Complex.unitDisc,
        z ≠ 0 ∧ ‖z‖ < r ∧ f z ≠ f 0 ∧
        Real.arctan 3 + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2 ∧
        ‖f z‖ < Real.tan (Real.arctan 3 + 2 * r * martySchottkyConst / (1 - r ^ 2)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (1 + z)
  have hf_diff : DifferentiableOn ℂ f Complex.unitDisc :=
    (Complex.differentiable_exp.comp (differentiable_id.const_add (1 : ℂ))).differentiableOn
  have hf_omit : ∀ w ∈ Complex.unitDisc, f w ≠ 0 ∧ f w ≠ 1 := by
    intro w hw
    have hw_norm := Complex.mem_unitDisc_iff.mp hw
    have hw_re : -1 < w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
    have hgt1 : 1 < ‖f w‖ := by
      dsimp only [f]
      rw [Complex.norm_exp, Real.one_lt_exp_iff, Complex.add_re, Complex.one_re]; linarith
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hgt1; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hgt1; linarith⟩
  have hf0 : ‖f 0‖ < 3 := by
    rw [show ‖f 0‖ = Real.exp 1 by dsimp [f]; simp [Complex.norm_exp]]; exact exp_one_lt_three
  obtain ⟨r_max, ⟨hrm0, hrm1⟩, hrm_angle⟩ :=
    exists_radius_arctan_lt_pi_div_two (by norm_num : (0 : ℝ) < 3)
  let r : ℝ := r_max / 2
  have hr_mem : r ∈ Set.Ioo 0 1 := ⟨half_pos hrm0, (half_lt_self hrm0).trans hrm1⟩
  have hangle : Real.arctan 3 + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2 :=
    hrm_angle r ⟨half_pos hrm0, half_lt_self hrm0⟩
  let z : ℂ := ((r / 2 : ℝ) : ℂ)
  have hz_lt_r : ‖z‖ < r := by
    rw [show ‖z‖ = r / 2 by
      dsimp [z]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_mem.1)]]
    exact half_lt_self hr_mem.1
  have hfz_ne : f z ≠ f 0 := fun heq ↦ by
    have hn_eq := congrArg norm heq
    rw [show ‖f z‖ = Real.exp (1 + r / 2) by
          dsimp [f, z]; rw [Complex.norm_exp, Complex.add_re, Complex.one_re, Complex.ofReal_re],
        show ‖f 0‖ = Real.exp 1 by dsimp [f]; simp [Complex.norm_exp]] at hn_eq
    linarith [Real.exp_injective hn_eq, hr_mem.1]
  exact ⟨hf_diff, hf_omit, hf0, r, hr_mem, z,
    Complex.mem_unitDisc_iff.mpr (hz_lt_r.trans hr_mem.2),
    Complex.ofReal_ne_zero.mpr (half_pos hr_mem.1).ne', hz_lt_r, hfz_ne, hangle,
    schottky_unitDisc_tan hf_diff hf_omit hf0 hr_mem hz_lt_r.le hangle⟩

end QuantitativeUnitDiscSchottky

end Papers.arxiv_2212_14579
