module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, S. Esmaeili, A. Ebadian,
   "Essential norm of composition operators Harmonic Bloch spaces", arXiv:2202.04326,
   https://arxiv.org/abs/2202.04326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_04326.Defs
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

import PaperLib.Analysis.Complex.HarmonicBloch.CesaroApproximation
import PaperLib.Analysis.Complex.HarmonicBloch.RadialDilation
import PaperLib.Analysis.HarmonicMapping.Basic
import PaperLib.Analysis.HarmonicMapping.Colonna
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Hyperbolic Lipschitz Formula, Essential Norm, and Boundedness Below on Harmonic Bloch Spaces

Formalizes the canonical analytic-antiholomorphic decomposition, Colonna's hyperbolic Lipschitz
seminorm identity on `HarmonicBlochSpace 1`, the lower and upper essential-norm bounds and exact
asymptotic formulas for composition operators `C_φ` on `HarmonicBlochSpace α` and
`LittleHarmonicBlochSpace α` (Theorems 2.2, 2.6, and 2.7), and the equivalence between seminorm
and full-norm boundedness below with quantitative reverse bounds (Theorem 2.8) from
arXiv:2202.04326v1 (`main.tex`, lines 93–112, 187–225, 355–449).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `canonical_harmonic_decomposition`, `hyperbolicLipschitzNumber`,
  `norm_sub_le_hyperbolicDist_mul_seminorm`, `hyperbolicLipschitzNumber_eq_seminorm`:
  canonical splitting `f = h + star ∘ g` and Colonna's Lipschitz formula `β_f = f.seminorm`.
* `asympTailWeightRatio_le_essentialNorm_compOpCLM`,
  `essentialNorm_compOpCLM_le_asympTailWeightRatio`,
  `essentialNorm_compOpCLM_eq_asympTailWeightRatio`, `isCompactOperator_compOpCLM_iff`,
  `isCompactOperator_compOpCLM_of_sup_lt_one`,
  `asympTailWeightRatio_le_essentialNorm_littleCompOpCLM`,
  `essentialNorm_littleCompOpCLM_le_asympTailWeightRatio`,
  `essentialNorm_littleCompOpCLM_eq_asympTailWeightRatio`:
  Theorems 2.2 and 2.6 essential-norm bounds, exact formulas, and compactness criteria.
* `isBoundedUnder_bloWeightRatio`, `isCoboundedUnder_bloWeightRatio`,
  `boundaryLimsupWeightRatio_eq_asympTailWeightRatio`,
  `essentialNorm_littleCompOpCLM_eq_boundaryLimsupWeightRatio`,
  `isCompactOperator_littleCompOpCLM_iff`: Theorem 2.7 boundary `limsup` formula on `HB₀(α)`.
* `isSeminormBoundedBelow_compOpCLM_iff_isNormBoundedBelow`,
  `isZeroNormalizedSeminormBoundedBelow_compOpCLM_iff`,
  `norm_le_of_seminorm_bounded_below_one`, `norm_bounded_below_of_seminorm_bounded_below_rpow`:
  Theorem 2.8 equivalences and quantitative bounds (`∫_0^{|φ(0)|} (1 - t)^{-α} dt =
  ((1 - |φ(0)|)^{1 - α} - 1) / (α - 1)` in `main.tex:445–446`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.04326v1`):
* Introduction (`main.tex:93–112`), Theorem 2.2 (, `main.tex:187–225`), Theorem 2.6
  (, `main.tex:355–397`), Theorem 2.7 (, `main.tex:399–407`), and
  Theorem 2.8 (, `main.tex:411–449`).

## Formalization Notes

The statement of Theorem 2.8 (, `main.tex:411–413`) holds as stated, whereas the
quantitative bound displayed in its proof (`main.tex:445–446`) writes the integral denominator as
`-α + 1` instead of `α - 1` (with an extraneous trailing `|||f|||_{HB(α)}` on line 445 and
implicit `δ ≤ 1` on line 446). `norm_bounded_below_of_seminorm_bounded_below_rpow` establishes the
corrected estimate with denominator `α - 1`, and `not_rpow_sign_ineq_involutionHalfSelfMap` in
`Papers.arxiv_2202_04326.PowerCharacterization` provides a counterexample at `α = 3`.
-/

public section

namespace Papers.arxiv_2202_04326

open Complex Complex.HarmonicBlochSpace InnerProductSpace Metric Set Filter Topology
open scoped ComplexConjugate

/-! ### Section 1: Canonical Decomposition and Colonna's Hyperbolic Lipschitz Formula -/

section ColonnaLipschitz

/-- Canonical decomposition of every `f : HarmonicBlochSpace α` on `Metric.ball (0 : ℂ) 1` as
`f z = h z + star (g z)` with `h, g` complex-analytic on the unit disc and `h 0 = 0`. -/
theorem canonical_harmonic_decomposition {α : ℝ} (f : HarmonicBlochSpace α) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, f z = h z + star (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv h z = planarWirtingerDeriv f z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv g z = star (planarWirtingerDerivBar f z)) := by
  simpa [Complex.star_def] using f.exists_analyticOnNhd_add_conj

/-- Hyperbolic Lipschitz constant `β_f = sup_{z, w ∈ D, z ≠ w} ‖f z - f w‖ / ρ(z, w)` of a
classical harmonic Bloch function `f : HarmonicBlochSpace 1`. -/
noncomputable def hyperbolicLipschitzNumber (f : HarmonicBlochSpace 1) : ℝ :=
  sSup ((fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
    {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2})

/-- Definitional formula for `hyperbolicLipschitzNumber`. -/
lemma hyperbolicLipschitzNumber_def (f : HarmonicBlochSpace 1) :
    hyperbolicLipschitzNumber f =
      sSup ((fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
        {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}) := by
  rw [hyperbolicLipschitzNumber]

/-- Nonemptiness of the off-diagonal pair domain inside `Metric.ball (0 : ℂ) 1`. -/
lemma nonempty_offDiag_unitBall :
    {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}.Nonempty :=
  ⟨(0, (1 / 2 : ℂ)), mem_ball_self one_pos, by norm_num [mem_ball_zero_iff], by norm_num⟩

/-- Global hyperbolic Lipschitz upper bound on `HarmonicBlochSpace 1` in terms of `f.seminorm`. -/
theorem norm_sub_le_hyperbolicDist_mul_seminorm (f : HarmonicBlochSpace 1) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖f z - f w‖ ≤ TauCeti.hyperbolicDist z w * f.seminorm := by
  let ψ : ℂ → ℂ := scaledDiskAut 1 w
  have hψ : IsAnalyticSelfMap ψ := (isAnalyticSelfMap_iff ψ).mpr
    ⟨(analyticOnNhd_scaledDiskAut_ball hw).differentiableOn, mapsTo_scaledDiskAut_ball hw⟩
  have hcomp : HasBoundedCompOp 1 ψ := hasBoundedCompOp_of_one_le le_rfl hψ
  have hsem : (compOpCLM hcomp f).seminorm ≤ f.seminorm := (seminorm_le_iff _).mpr fun u hu ↦ by
    rw [harmonicBlochWeight_compOpCLM_eq hψ hcomp f hu]
    exact (mul_le_mul (by simpa using bloWeightRatio_le_of_one_le le_rfl hψ hu)
      (f.harmonicBlochWeight_le_seminorm (hψ.apply_mem_ball hu))
      (harmonicBlochWeight_nonneg 1 f (hψ.apply_mem_ball hu)) zero_le_one).trans_eq (one_mul _)
  have hnw : -w ∈ ball (0 : ℂ) 1 := by simpa using hw
  let ζ : ℂ := scaledDiskAut 1 (-w) z
  have hζ : ζ ∈ ball (0 : ℂ) 1 := scaledDiskAut_mem_ball hnw hz
  have hζ_eq : ζ = (z - w) / (1 - conj w * z) := by
    simp [ζ, scaledDiskAut_apply, sub_eq_add_neg, add_comm]
  have hψζ : ψ ζ = z := by
    have hden1 : 1 - conj w * z ≠ 0 := by
      have hne := add_conj_mul_ne_zero_of_mem_closedBall hnw (ball_subset_closedBall hz)
      rwa [Complex.ofReal_one, map_neg, neg_mul, ← sub_eq_add_neg] at hne
    have hw_sq : (1 : ℂ) - conj w * w ≠ 0 := by
      rw [Complex.conj_mul', ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by
        have hw1 := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w])
    change scaledDiskAut 1 w ζ = z
    rw [scaledDiskAut_apply, Complex.ofReal_one, one_mul, one_mul, hζ_eq]
    have hden2 : 1 + conj w * ((z - w) / (1 - conj w * z)) =
        (1 - conj w * w) / (1 - conj w * z) := by
      rw [mul_div_assoc', one_add_div hden1]; congr 1; ring
    have hnum2 : w + (z - w) / (1 - conj w * z) = z * (1 - conj w * w) / (1 - conj w * z) := by
      rw [add_div' _ _ _ hden1]; congr 1; ring
    rw [hden2, hnum2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ z hw_sq]
  have hψ0 : ψ 0 = w := scaledDiskAut_zero one_ne_zero w
  have hlog := (compOpCLM hcomp f).norm_sub_zero_le_log_mul_seminorm hζ
  rw [compOpCLM_apply_of_mem hcomp f hζ, hψζ,
    compOpCLM_apply_of_mem hcomp f (mem_ball_self one_pos), hψ0,
    ← TauCeti.hyperbolicDist_zero_right_eq_half_log (mem_ball_zero_iff.mp hζ),
    TauCeti.hyperbolicDist_zero_right, hζ_eq, ← TauCeti.pseudoHyperbolicExpr_def,
    ← TauCeti.hyperbolicDist_def] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left hsem (TauCeti.hyperbolicDist_nonneg z w))

private lemma hyperbolicLipschitzQuot_le_seminorm (f : HarmonicBlochSpace 1) :
    ∀ y ∈ (fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
      {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2},
      y ≤ f.seminorm := by
  rintro _ ⟨⟨z, w⟩, ⟨hz, hw, hne⟩, rfl⟩
  exact (div_le_iff₀' ((TauCeti.hyperbolicDist_nonneg z w).lt_of_ne'
    (mt (TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball hz hw).mp hne))).mpr
    (norm_sub_le_hyperbolicDist_mul_seminorm f hz hw)

/-- Boundedness above of the difference-quotient set defining `hyperbolicLipschitzNumber`. -/
lemma bddAbove_hyperbolicLipschitzSet (f : HarmonicBlochSpace 1) :
    BddAbove ((fun p : ℂ × ℂ ↦ ‖f p.1 - f p.2‖ / TauCeti.hyperbolicDist p.1 p.2) ''
      {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ ball (0 : ℂ) 1 ∧ p.1 ≠ p.2}) :=
  ⟨f.seminorm, hyperbolicLipschitzQuot_le_seminorm f⟩

private lemma tendsto_hyperbolicDist_line_div_nhdsGT_zero {z v : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ ↦ TauCeti.hyperbolicDist (z + (t : ℂ) * v) z / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - ‖z‖ ^ 2)⁻¹)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos_z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let den : ℝ → ℝ := fun t ↦ ‖1 - conj z * (z + (t : ℂ) * v)‖
  let u : ℝ → ℝ := fun t ↦ TauCeti.pseudoHyperbolicExpr (z + (t : ℂ) * v) z
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hden0 : den 0 = 1 - ‖z‖ ^ 2 := by
    dsimp only [den]
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.conj_mul', ← Complex.ofReal_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hpos_z.le]
  have hu_eq : ∀ t : ℝ, 0 < t → u t = t / den t := fun t ht ↦ by
    dsimp only [u, den]
    rw [TauCeti.pseudoHyperbolicExpr_def, add_sub_cancel_left, norm_div, norm_mul, hv, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hu_tendsto_zero : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := tendsto_id.div (hden0 ▸ hden_cont.tendsto 0) hpos_z.ne'
    rw [zero_div] at h0
    exact (h0.mono_left nhdsWithin_le_nhds).congr'
      (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ (hu_eq t ht).symm)
  have hu_ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ≠ 0 := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hz1)) fun t ht ↦ ?_
    change u t ≠ 0; rw [hu_eq t ht.1]
    have hw_lt : ‖z + (t : ℂ) * v‖ < 1 := (norm_add_le _ _).trans_lt (by
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; linarith [ht.2])
    refine div_ne_zero ht.1.ne' (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
    have h1 : ‖conj z * (z + (t : ℂ) * v)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg z, norm_nonneg (z + (t : ℂ) * v)]
    rw [(sub_eq_zero.mp h0).symm, norm_one] at h1; exact lt_irrefl 1 h1
  have hprod := (Real.tendsto_artanh_div_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto_zero, hu_ne⟩)).mul
    (((hden0 ▸ hden_cont.tendsto 0).inv₀ hpos_z.ne').mono_left nhdsWithin_le_nhds)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hu_ne, self_mem_nhdsWithin] with t hut (ht_pos : 0 < t)
  dsimp only [Function.comp_apply]; rw [TauCeti.hyperbolicDist_def]
  change Real.artanh (u t) / u t * (den t)⁻¹ = Real.artanh (u t) / t
  have hut_div : u t / t = (den t)⁻¹ := by
    rw [hu_eq t ht_pos, div_div, mul_comm (den t) t, ← div_div, div_self ht_pos.ne', one_div]
  rw [← hut_div, div_mul_div_cancel₀ hut]

/-- Colonna's hyperbolic Lipschitz formula: for every `f : HarmonicBlochSpace 1`,
`hyperbolicLipschitzNumber f = f.seminorm`. -/
theorem hyperbolicLipschitzNumber_eq_seminorm (f : HarmonicBlochSpace 1) :
    hyperbolicLipschitzNumber f = f.seminorm := by
  refine le_antisymm (by
    rw [hyperbolicLipschitzNumber_def]
    exact csSup_le (nonempty_offDiag_unitBall.image _) (hyperbolicLipschitzQuot_le_seminorm f)) ?_
  rw [seminorm_le_iff]; intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos_z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  obtain ⟨v, hv_mem, hv_eq⟩ := (isGreatest_norm_fderiv_sphere_one f z).1
  have hv : ‖v‖ = 1 := by simpa using hv_mem
  let w : ℝ → ℂ := fun t ↦ z + (t : ℂ) * v
  have hline_deriv : HasDerivAt w v 0 := by
    simpa [w] using (Complex.ofRealCLM.hasDerivAt.mul_const v).const_add z
  have hw0 : w 0 = z := by simp [w]
  have hf_at : HasFDerivAt f (fderiv ℝ f z) (w 0) := hw0 ▸ (f.differentiableAt_real hz).hasFDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hf_at.comp_hasDerivAt 0 hline_deriv)).norm.mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht)
  have hnum : Tendsto (fun t : ℝ ↦ ‖f (w t) - f z‖ / t) (𝓝[>] (0 : ℝ))
      (𝓝 (maxDirectionalStretch f z)) := by
    rw [← hv_eq]; refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [w, zero_add, Real.norm_of_nonneg ht.le, div_eq_inv_mul]
  have hquot := hnum.div (tendsto_hyperbolicDist_line_div_nhdsGT_zero hz hv)
    (inv_ne_zero hpos_z.ne')
  rw [div_inv_eq_mul, mul_comm, ← Real.rpow_one (1 - ‖z‖ ^ 2),
    maxDirectionalStretch_apply, ← harmonicBlochWeight_apply] at hquot
  have hquot_eq : Tendsto (fun t : ℝ ↦ ‖f (w t) - f z‖ / TauCeti.hyperbolicDist (w t) z)
      (𝓝[>] (0 : ℝ)) (𝓝 (harmonicBlochWeight 1 f z)) :=
    hquot.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
                     exact div_div_div_cancel_right₀ ht.ne' _ _)
  refine le_of_tendsto hquot_eq
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hz1)) fun t ht ↦ ?_)
  have hwt_ball : w t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; linarith [ht.2]))
  have hwt_ne : w t ≠ z := fun heq ↦ by
    have htv : (t : ℂ) * v = 0 := by linear_combination heq
    have hnorm0 : ‖(t : ℂ) * v‖ = 0 := by rw [htv, norm_zero]
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le] at hnorm0
    linarith [ht.1]
  rw [hyperbolicLipschitzNumber_def]
  exact le_csSup (bddAbove_hyperbolicLipschitzSet f) ⟨(w t, z), ⟨hwt_ball, hz, hwt_ne⟩, rfl⟩

end ColonnaLipschitz

/-! ### Section 2: Essential Norm Lower Bound -/

section EssentialNormLowerBound

private lemma exists_annulus_witness_of_lt_asympTailWeightRatio {α : ℝ} (hα : 0 < α)
    {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    {c : ℝ} (hc0 : 0 < c) (hc : c < asympTailWeightRatio α φ) {N : ℕ} (hN : 2 ≤ N) :
    ∃ n ≥ N, ∃ z ∈ ball (0 : ℂ) 1,
      harmonicBlochRadialPeak n α ≤ ‖φ z‖ ∧
        ‖φ z‖ ≤ harmonicBlochRadialPeak (n + 1) α ∧ c < bloWeightRatio α φ z := by
  have hlt_tail : c < tailSupWeightRatio α φ (harmonicBlochRadialPeak N α) :=
    hc.trans_le (asympTailWeightRatio_le_tailSupWeightRatio α hφ.mapsTo
      ⟨harmonicBlochRadialPeak_pos hN hα, harmonicBlochRadialPeak_lt_one N hα⟩)
  rw [tailSupWeightRatio_apply] at hlt_tail
  have hne : (bloWeightRatio α φ ''
      {z ∈ ball (0 : ℂ) 1 | harmonicBlochRadialPeak N α < ‖φ z‖}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hlt_tail; linarith
  obtain ⟨_, ⟨z, ⟨hz, hz_gt⟩, rfl⟩, hcz⟩ := exists_lt_of_lt_csSup hne hlt_tail
  have hφz_lt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hφ.apply_mem_ball hz)
  have hex_k : ∃ m : ℕ, ‖φ z‖ ≤ harmonicBlochRadialPeak (N + m + 1) α := by
    have h1 : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * α / (1 - ‖φ z‖ ^ 2))
    have hsq : ‖φ z‖ ^ 2 ≤ harmonicBlochRadialPeak (N + m + 1) α ^ 2 := by
      rw [harmonicBlochRadialPeak_sq_of_two_le (by omega) hα,
        le_div_iff₀ (by push_cast; linarith : 0 < ((N + m + 1 : ℕ) : ℝ) - 1 + 2 * α)]
      have hm' : 2 * α < (m : ℝ) * (1 - ‖φ z‖ ^ 2) := (div_lt_iff₀ h1).mp hm
      have hNm : (m : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      nlinarith [sq_nonneg ‖φ z‖]
    exact ⟨m, nonneg_le_nonneg_of_sq_le_sq (harmonicBlochRadialPeak_nonneg _ _)
      (by simpa [sq] using hsq)⟩
  classical
  have hm₀_spec : ‖φ z‖ ≤ harmonicBlochRadialPeak (N + Nat.find hex_k + 1) α :=
    Nat.find_spec hex_k
  rcases hfind : Nat.find hex_k with _ | m'
  · rw [hfind] at hm₀_spec
    exact ⟨N, le_rfl, z, hz, hz_gt.le, by simpa using hm₀_spec, hcz⟩
  · have hmin := Nat.find_min hex_k (by omega : m' < Nat.find hex_k)
    push Not at hmin; rw [hfind] at hm₀_spec
    exact ⟨N + m' + 1, by omega, z, hz, hmin.le, by simpa [Nat.add_assoc] using hm₀_spec, hcz⟩

private lemma asympTailWeightRatio_le_essentialNorm_of_testSeq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (hbig : HasBoundedCompOp α φ) (T : E →L[ℂ] E) (u : ℕ → E)
    (hu_norm : ∀ {n : ℕ}, 1 ≤ n → ‖u n‖ = 1)
    (hu_compact : ∀ {K : E →L[ℂ] E}, IsCompactOperator K →
      Tendsto (fun n : ℕ ↦ ‖K (u n)‖) atTop (𝓝 0))
    (hu_lower : ∀ {n : ℕ} {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      harmonicBlochWeight α (compOpCLM hbig (normSymmMonomial hα n)) z ≤ ‖T (u n)‖) :
    asympTailWeightRatio α φ ≤ T.essentialNorm := by
  rcases (asympTailWeightRatio_nonneg α hφ.mapsTo).eq_or_lt with hzero | hpos
  · rw [← hzero]; exact T.essentialNorm_nonneg
  rw [ContinuousLinearMap.le_essentialNorm_iff]
  intro K hK
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let c : ℝ := asympTailWeightRatio α φ - ε / 3
  by_cases hc0 : c ≤ 0
  · dsimp only [c] at hc0; linarith [norm_nonneg (T - K)]
  push Not at hc0
  have hc_lt : c < asympTailWeightRatio α φ := by dsimp [c]; linarith
  have hev1 := (tendsto_harmonicBlochRadialWeight_peak_succ_div_peak hα).eventually
    (Ioi_mem_nhds (sub_lt_self 1 (by positivity : 0 < ε / (3 * (c + 1)))))
  have hev2 := (hu_compact hK).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  obtain ⟨n, hnN, z, hz, hlo, hhi, hcz⟩ :=
    exists_annulus_witness_of_lt_asympTailWeightRatio hα hφ hc0 hc_lt (le_max_left 2 N₀)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hrat_gt, hKn_lt⟩ := hN₀ n ((le_max_right 2 N₀).trans hnN)
  have hwt_ge := harmonicBlochWeight_normSymmMonomial_ge_on_annulus hα hn1
    (hφ.apply_mem_ball hz) hlo hhi
  have hTun_ge : c * (1 - ε / (3 * (c + 1))) ≤ ‖T (u n)‖ :=
    (mul_le_mul_of_nonneg_left hrat_gt.le hc0.le).trans
      ((mul_le_mul hcz.le hwt_ge
        (div_nonneg (harmonicBlochRadialWeight_peak_succ_pos hn1 hα).le
          (harmonicBlochRadialWeight_peak_pos hn1 hα).le)
        (bloWeightRatio_nonneg α hφ.mapsTo hz)).trans
        ((harmonicBlochWeight_compOpCLM_eq hφ hbig _ hz).symm.le.trans (hu_lower hz)))
  have hop_ge : ‖T (u n)‖ - ‖K (u n)‖ ≤ ‖T - K‖ := by
    have hle := (T - K).le_opNorm (u n)
    rw [hu_norm hn1, mul_one] at hle
    have heq : T (u n) = (T - K) (u n) + K (u n) := by
      rw [FunLike.coe_sub, Pi.sub_apply, sub_add_cancel]
    linarith [heq ▸ norm_add_le ((T - K) (u n)) (K (u n))]
  have hlt1 : c / (c + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hmul : c * (ε / (3 * (c + 1))) < ε / 3 := by
    have heq : c * (ε / (3 * (c + 1))) = (ε / 3) * (c / (c + 1)) := by field_simp
    rw [heq]; nlinarith
  dsimp [c] at hTun_ge hmul; linarith

/-- Lower bound for the essential norm of a bounded composition operator `C_φ` on
`HarmonicBlochSpace α` (`0 < α`). -/
theorem asympTailWeightRatio_le_essentialNorm_compOpCLM {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    asympTailWeightRatio α φ ≤ (compOpCLM h).essentialNorm :=
  asympTailWeightRatio_le_essentialNorm_of_testSeq hα hφ h (compOpCLM h) (normSymmMonomial hα)
    (norm_normSymmMonomial_of_one_le hα) (tendsto_compact_normSymmMonomial_zero hα)
    (fun hz ↦ (compOpCLM h _).harmonicBlochWeight_le_norm hz)

/-- Lower bound for the essential norm of a bounded composition operator `C_φ` on
`LittleHarmonicBlochSpace α` (`0 < α`). -/
theorem asympTailWeightRatio_le_essentialNorm_littleCompOpCLM {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    asympTailWeightRatio α φ ≤ (littleCompOpCLM h).essentialNorm := by
  have hbig := hasBoundedCompOp_of_hasBoundedLittleCompOp hα hφ h
  refine asympTailWeightRatio_le_essentialNorm_of_testSeq hα hφ hbig (littleCompOpCLM h)
    (littleNormSymmMonomial hα) (norm_littleNormSymmMonomial_of_one_le hα)
    (tendsto_compact_littleNormSymmMonomial_zero hα) fun {n z} hz ↦ ?_
  have hcoe : (littleCompOpCLM h (littleNormSymmMonomial hα n) : HarmonicBlochSpace α) =
      compOpCLM hbig (normSymmMonomial hα n) :=
    ext_on_ball fun w hw ↦ by
      rw [coe_littleCompOpCLM_apply_of_mem h _ hw, coe_littleNormSymmMonomial,
        compOpCLM_apply_of_mem hbig _ hw]
  change harmonicBlochWeight α _ z ≤
    ‖(littleCompOpCLM h (littleNormSymmMonomial hα n) : HarmonicBlochSpace α)‖
  rw [hcoe]; exact (compOpCLM hbig _).harmonicBlochWeight_le_norm hz

end EssentialNormLowerBound

/-! ### Section 3: Essential Norm Upper Bound and Exact Formula via Cesàro Operators -/

section EssentialNormUpperBound

private lemma opNorm_le_of_unitClosedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ x : E, ‖x‖ ≤ 1 → ‖T x‖ ≤ B) : ‖T‖ ≤ B := by
  refine T.opNorm_le_bound hB fun x ↦ ?_
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · simp [norm_eq_zero.mp hx0.symm]
  · have hy : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hTy := h (((‖x‖⁻¹ : ℝ) : ℂ) • x) hy
    rwa [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_le_iff₀ hx_pos, mul_comm] at hTy

private lemma exists_cesaro_compOpCLM_norm_le {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ → ℝ, ∃ hr : ∀ k, r k ∈ Ico (0 : ℝ) 1, ∃ n : ℕ,
      ‖(compOpCLM h).comp (ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) -
        cesaroRadialDilationCLM hα.le r hr n)‖ ≤
        2 * δ + tailSupWeightRatio α φ s * (1 + δ) := by
  obtain ⟨r, hr_ioo, -, hwirt, heval, -, hlimsup, -⟩ := exists_cesaroRadialDilation_approx hα
  let hr : ∀ k, r k ∈ Ico (0 : ℝ) 1 := fun k ↦ ⟨(hr_ioo k).1.le, (hr_ioo k).2⟩
  let R : ℕ → HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    fun n ↦ ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - cesaroRadialDilationCLM hα.le r hr n
  obtain ⟨M, hM⟩ := (hasBoundedCompOp_iff_bloWeightRatio_bdd hα hφ).mp h
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  obtain ⟨N₁, hN₁⟩ := heval ‖φ 0‖ ⟨norm_nonneg _, mem_ball_zero_iff.mp hφ.zero_mem_ball⟩ δ hδ
  obtain ⟨N₂, hN₂⟩ := hwirt s ⟨hs.1.le, hs.2⟩ (δ / M') (div_pos hδ hM'_pos)
  have hbdd_R : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ ‖R n‖) :=
    Filter.isBoundedUnder_of ⟨2, fun n ↦ (norm_sub_le _ _).trans
      ((add_le_add ContinuousLinearMap.norm_id_le
        (norm_cesaroRadialDilationCLM_le_one hα.le r hr n)).trans_eq one_add_one_eq_two)⟩
  have hlimsup_R : Filter.limsup (fun n : ℕ ↦ ‖R n‖) atTop < 1 + δ :=
    lt_of_le_of_lt hlimsup (by linarith)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt hlimsup_R hbdd_R)
  let n : ℕ := max N₁ (max N₂ N₃)
  have hn₁ : N₁ ≤ n := le_max_left _ _
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have htail_nn : 0 ≤ tailSupWeightRatio α φ s := tailSupWeightRatio_nonneg α hφ.mapsTo s
  refine ⟨r, hr, n, opNorm_le_of_unitClosedBall _ (by positivity) fun g hg ↦ ?_⟩
  change ‖compOpCLM h (R n g)‖ ≤ 2 * δ + tailSupWeightRatio α φ s * (1 + δ)
  rw [norm_eq_norm_zero_add_seminorm]
  have h0_le : ‖(compOpCLM h (R n g)) 0‖ ≤ δ := by
    rw [compOpCLM_apply_of_mem h (R n g) (mem_ball_self one_pos)]
    exact (hN₁ n hn₁ g hg (φ 0) (mem_closedBall_zero_iff.mpr le_rfl)).le
  have hsem_le : (compOpCLM h (R n g)).seminorm ≤ δ + tailSupWeightRatio α φ s * (1 + δ) := by
    rw [seminorm_le_iff]; intro z hz
    by_cases hφz_le : ‖φ z‖ ≤ s
    · have hφz_ball : φ z ∈ ball (0 : ℂ) 1 := hφ.apply_mem_ball hz
      have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by
        have hlt := mem_ball_zero_iff.mp hφz_ball; nlinarith [norm_nonneg (φ z)]
      have h1φ_rpow_pos : 0 < (1 - ‖φ z‖ ^ 2) ^ α := Real.rpow_pos_of_pos h1φ_pos α
      have hcoef_le : (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ ≤ M' := by
        have heq : (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ =
            bloWeightRatio α φ z * (1 - ‖φ z‖ ^ 2) ^ α := by
          rw [bloWeightRatio_apply]; field_simp [h1φ_rpow_pos.ne']
        rw [heq]
        exact (mul_le_mul ((hM z hz).trans (le_max_left M 1))
          (Real.rpow_le_one h1φ_pos.le (by nlinarith [sq_nonneg ‖φ z‖]) hα.le)
          h1φ_rpow_pos.le hM'_pos.le).trans_eq (mul_one _)
      have hle_δ : harmonicBlochWeight α (compOpCLM h (R n g)) z ≤ δ := by
        rw [harmonicBlochWeight_congr α (g := (R n g) ∘ φ)
            (fun _ hw ↦ compOpCLM_apply_of_mem h (R n g) hw) hz,
          harmonicBlochWeight_comp_of_differentiableAt α
            ((R n g).differentiableAt_real hφz_ball) (hφ.differentiableAt hz)]
        exact (mul_le_mul hcoef_le
          (hN₂ n hn₂ g hg (φ z) (mem_closedBall_zero_iff.mpr hφz_le)).le
          (by positivity) hM'_pos.le).trans_eq (mul_div_cancel₀ δ hM'_pos.ne')
      linarith [mul_nonneg htail_nn (by positivity : (0 : ℝ) ≤ 1 + δ)]
    · push Not at hφz_le
      rw [harmonicBlochWeight_compOpCLM_eq hφ h (R n g) hz]
      have hRng_le : harmonicBlochWeight α (R n g) (φ z) ≤ 1 + δ :=
        ((R n g).harmonicBlochWeight_le_norm (hφ.apply_mem_ball hz)).trans
          (((R n).le_opNorm g).trans ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans
            ((mul_one _).le.trans (hN₃ n hn₃).le)))
      linarith [mul_le_mul (bloWeightRatio_le_tailSupWeightRatio hM hz hφz_le) hRng_le
        (harmonicBlochWeight_nonneg α (R n g) (hφ.apply_mem_ball hz)) htail_nn]
  linarith

private lemma le_asympTailWeightRatio_of_cesaro_bound {α : ℝ} {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {v : ℝ}
    (hv : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, v ≤ 2 * δ + tailSupWeightRatio α φ s * (1 + δ)) :
    v ≤ asympTailWeightRatio α φ := by
  rw [le_asympTailWeightRatio_iff α hφ]; intro s hs; by_contra! hgt
  have htail_nn : 0 ≤ tailSupWeightRatio α φ s := tailSupWeightRatio_nonneg α hφ s
  let diff : ℝ := v - tailSupWeightRatio α φ s
  let δ : ℝ := diff / (3 + tailSupWeightRatio α φ s)
  have hle := hv s hs δ (div_pos (sub_pos.mpr hgt) (by positivity))
  have hmul : (2 + tailSupWeightRatio α φ s) * δ < diff := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- Upper bound for the essential norm of `compOpCLM` on `HarmonicBlochSpace α` (`0 < α`). -/
theorem essentialNorm_compOpCLM_le_asympTailWeightRatio {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    (compOpCLM h).essentialNorm ≤ asympTailWeightRatio α φ := by
  refine le_asympTailWeightRatio_of_cesaro_bound hφ.mapsTo fun s hs δ hδ ↦ ?_
  obtain ⟨r, hr, n, hnorm_le⟩ := exists_cesaro_compOpCLM_norm_le hα hφ h hs hδ
  have hK : IsCompactOperator ((compOpCLM h).comp (cesaroRadialDilationCLM hα.le r hr n)) :=
    (isCompactOperator_cesaroRadialDilationCLM hα r hr n).clm_comp (compOpCLM h)
  refine le_trans ?_ hnorm_le
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
  exact (compOpCLM h).essentialNorm_le_norm_sub hK

/-- Upper bound for the essential norm of `littleCompOpCLM` on `LittleHarmonicBlochSpace α`
(`0 < α`). -/
theorem essentialNorm_littleCompOpCLM_le_asympTailWeightRatio {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    (littleCompOpCLM h).essentialNorm ≤ asympTailWeightRatio α φ := by
  have hbig := hasBoundedCompOp_of_hasBoundedLittleCompOp hα hφ h
  refine le_asympTailWeightRatio_of_cesaro_bound hφ.mapsTo fun s hs δ hδ ↦ ?_
  obtain ⟨r, hr, n, hnorm_le⟩ := exists_cesaro_compOpCLM_norm_le hα hφ hbig hs hδ
  let R₀ : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
    ContinuousLinearMap.id ℂ (LittleHarmonicBlochSpace α) -
      cesaroLittleRadialDilationCLM hα r hr n
  let R : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
    ContinuousLinearMap.id ℂ (HarmonicBlochSpace α) - cesaroRadialDilationCLM hα.le r hr n
  have hK : IsCompactOperator
      ((littleCompOpCLM h).comp (cesaroLittleRadialDilationCLM hα r hr n)) :=
    (isCompactOperator_cesaroLittleRadialDilationCLM hα r hr n).clm_comp (littleCompOpCLM h)
  have hess : (littleCompOpCLM h).essentialNorm ≤ ‖(littleCompOpCLM h).comp R₀‖ := by
    dsimp only [R₀]; rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
    exact (littleCompOpCLM h).essentialNorm_le_norm_sub hK
  refine (hess.trans ?_).trans hnorm_le
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have hcoe : (littleCompOpCLM h (R₀ f) : HarmonicBlochSpace α) =
      compOpCLM hbig (R (f : HarmonicBlochSpace α)) :=
    ext_on_ball fun z hz ↦ by
      dsimp only [R₀, R]
      rw [coe_littleCompOpCLM_apply_of_mem h _ hz, compOpCLM_apply_of_mem hbig _ hz,
        FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        Submodule.coe_sub, coe_cesaroLittleRadialDilationCLM_apply]
  change ‖(littleCompOpCLM h (R₀ f) : HarmonicBlochSpace α)‖ ≤
    ‖(compOpCLM hbig).comp R‖ * ‖(f : HarmonicBlochSpace α)‖
  rw [hcoe]; exact ((compOpCLM hbig).comp R).le_opNorm (f : HarmonicBlochSpace α)

/-- Exact asymptotic formula for `(compOpCLM h).essentialNorm` (`0 < α`). -/
theorem essentialNorm_compOpCLM_eq_asympTailWeightRatio {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    (compOpCLM h).essentialNorm = asympTailWeightRatio α φ :=
  le_antisymm (essentialNorm_compOpCLM_le_asympTailWeightRatio hα hφ h)
    (asympTailWeightRatio_le_essentialNorm_compOpCLM hα hφ h)

/-- Compactness characterization for `compOpCLM` via `asympTailWeightRatio α φ = 0` (`0 < α`). -/
theorem isCompactOperator_compOpCLM_iff {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    IsCompactOperator (compOpCLM h) ↔ asympTailWeightRatio α φ = 0 := by
  rw [← essentialNorm_compOpCLM_eq_zero_iff, essentialNorm_compOpCLM_eq_asympTailWeightRatio hα hφ]

/-- If `‖φ z‖ ≤ r < 1` on `Metric.ball (0 : ℂ) 1`, then `compOpCLM h` is compact (`0 < α`). -/
theorem isCompactOperator_compOpCLM_of_sup_lt_one {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) {r : ℝ} (hr : r < 1)
    (hsub : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ r) : IsCompactOperator (compOpCLM h) :=
  (isCompactOperator_compOpCLM_iff hα hφ h).mpr
    (asympTailWeightRatio_eq_zero_of_sup_lt_one α hφ.mapsTo hr hsub)

/-- Exact asymptotic tail formula for `(littleCompOpCLM h).essentialNorm` (`0 < α`). -/
theorem essentialNorm_littleCompOpCLM_eq_asympTailWeightRatio {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    (littleCompOpCLM h).essentialNorm = asympTailWeightRatio α φ :=
  le_antisymm (essentialNorm_littleCompOpCLM_le_asympTailWeightRatio hα hφ h)
    (asympTailWeightRatio_le_essentialNorm_littleCompOpCLM hα hφ h)

end EssentialNormUpperBound

/-! ### Section 4: Boundary Limsup Formula on `HB₀(α)` -/

section BoundaryLimsupEssentialNorm

/-- Eventual upper boundedness of `bloWeightRatio α φ` along `‖z‖ → 1⁻` (`0 < α`). -/
theorem isBoundedUnder_bloWeightRatio {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    Filter.IsBoundedUnder (· ≤ ·) (Filter.comap norm (𝓝[<] (1 : ℝ))) (bloWeightRatio α φ) := by
  obtain ⟨M, -, hM⟩ := bloWeightRatio_bdd_of_hasBoundedLittleCompOp hα hφ h
  refine ⟨M, ?_⟩; rw [Filter.eventually_map]
  exact Filter.mem_comap.mpr ⟨Iio (1 : ℝ), self_mem_nhdsWithin, fun z hz ↦
    hM z (mem_ball_zero_iff.mpr hz)⟩

/-- Coboundedness of `bloWeightRatio α φ` along `‖z‖ → 1⁻` for any analytic self-map `φ`. -/
theorem isCoboundedUnder_bloWeightRatio (α : ℝ) {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    Filter.IsCoboundedUnder (· ≤ ·) (Filter.comap norm (𝓝[<] (1 : ℝ))) (bloWeightRatio α φ) := by
  have : (Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ))).NeBot := Filter.comap_neBot_iff.mpr
    fun t ht ↦ by
      obtain ⟨r, hr1, hrsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
      have hr1' : r < 1 := hr1
      let s : ℝ := max (1 / 2) ((r + 1) / 2)
      have hnorm : ‖(s : ℂ)‖ = s := by
        rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (le_max_left _ _))]
      exact ⟨(s : ℂ), hrsub (by
        rw [hnorm]; exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by norm_num) (by linarith)⟩)⟩
  exact Filter.isCoboundedUnder_le_of_eventually_le _
    (Filter.mem_comap.mpr ⟨Iio (1 : ℝ), self_mem_nhdsWithin, fun z hz ↦
      bloWeightRatio_nonneg α hφ.mapsTo (mem_ball_zero_iff.mpr hz)⟩)

/-- For `0 < α` and a bounded composition operator `C_φ` on `LittleHarmonicBlochSpace α`, the
boundary `limsup` of `bloWeightRatio α φ` equals `asympTailWeightRatio α φ`. -/
theorem boundaryLimsupWeightRatio_eq_asympTailWeightRatio {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    boundaryLimsupWeightRatio α φ = asympTailWeightRatio α φ := by
  obtain ⟨M, -, hM⟩ := bloWeightRatio_bdd_of_hasBoundedLittleCompOp hα hφ h
  refine le_antisymm ?_ ?_
  · rw [le_asympTailWeightRatio_iff α hφ.mapsTo]; intro s hs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let idLit : LittleHarmonicBlochSpace α :=
      ⟨monomial hα.le 1, monomial_mem_littleHarmonicBlochSubmodule hα 1⟩
    have hmem_lit := satisfiesLittleHarmonicBlochBound_iff_tendsto.mp
      (mem_littleHarmonicBlochSubmodule_iff.mp (littleCompOpCLM h idLit).2)
    have hlim_deriv : Tendsto (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖)
        (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 0) :=
      hmem_lit.congr' (Filter.mem_comap.mpr ⟨Iio (1 : ℝ), self_mem_nhdsWithin, fun z hz ↦ by
        change harmonicBlochWeight α (littleCompOpCLM h idLit : HarmonicBlochSpace α) z =
          (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖
        have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz
        have heq_on : EqOn (littleCompOpCLM h idLit : HarmonicBlochSpace α) φ (ball (0 : ℂ) 1) :=
          fun w hw ↦ by
            rw [coe_littleCompOpCLM_apply_of_mem h idLit hw]
            change monomial hα.le 1 (φ w) = φ w
            rw [monomial_apply_of_mem hα.le 1 (hφ.apply_mem_ball hw), pow_one]
        rw [harmonicBlochWeight_congr α heq_on hz_ball, harmonicBlochWeight_apply,
          planarWirtingerDeriv_of_differentiableAt (hφ.differentiableAt hz_ball),
          planarWirtingerDerivBar_of_differentiableAt (hφ.differentiableAt hz_ball),
          norm_zero, add_zero]⟩)
    have hs_pos : 0 < (1 - s ^ 2) ^ α := Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2]) α
    have hev_lt := hlim_deriv.eventually (Iio_mem_nhds (mul_pos hε hs_pos))
    have hball_mem : ball (0 : ℂ) 1 ∈ Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ)) :=
      Filter.mem_comap.mpr ⟨Iio (1 : ℝ), self_mem_nhdsWithin, fun _ hz ↦ mem_ball_zero_iff.mpr hz⟩
    rw [boundaryLimsupWeightRatio_def]
    refine Filter.limsup_le_of_le (isCoboundedUnder_bloWeightRatio α hφ) ?_
    filter_upwards [hev_lt, hball_mem] with z hz_lt hz_ball
    have htail_nn : 0 ≤ tailSupWeightRatio α φ s := tailSupWeightRatio_nonneg α hφ.mapsTo s
    by_cases hφz : ‖φ z‖ ≤ s
    · have h1φ : (1 - s ^ 2) ^ α ≤ (1 - ‖φ z‖ ^ 2) ^ α :=
        Real.rpow_le_rpow (by nlinarith [hs.1, hs.2]) (by nlinarith [norm_nonneg (φ z)]) hα.le
      have hbw_le : bloWeightRatio α φ z ≤ ε := by
        rw [bloWeightRatio_apply, div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le hs_pos h1φ)]
        exact hz_lt.le.trans (mul_le_mul_of_nonneg_left h1φ hε.le)
      linarith
    · push Not at hφz; linarith [bloWeightRatio_le_tailSupWeightRatio hM hz_ball hφz]
  · rw [boundaryLimsupWeightRatio_eq_iInf_sSup hφ.mapsTo ⟨M, hM⟩]
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    refine le_ciInf fun r ↦ ?_
    have hsub_ball : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball r.2.2
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      ⟨0, mem_closedBall_self r.2.1.le⟩ ((hφ.differentiableOn.continuousOn.mono hsub_ball).norm)
    have hφz₀_lt : ‖φ z₀‖ < 1 := mem_ball_zero_iff.mp (hφ.apply_mem_ball (hsub_ball hz₀_mem))
    let s : ℝ := max (1 / 2) ‖φ z₀‖
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hφz₀_lt⟩
    have hS_nn : 0 ≤ sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | (r : ℝ) < ‖z‖}) :=
      Real.sSup_nonneg fun _ ⟨_, ⟨hz, _⟩, heq⟩ ↦ heq ▸ bloWeightRatio_nonneg α hφ.mapsTo hz
    refine (asympTailWeightRatio_le_tailSupWeightRatio α hφ.mapsTo hs_mem).trans
      (tailSupWeightRatio_le hS_nn fun z hz hs_lt ↦ ?_)
    have hrz : (r : ℝ) < ‖z‖ := by
      by_contra! hle; dsimp only [s] at hs_lt
      have hmax : ‖φ z‖ ≤ ‖φ z₀‖ := hz₀_max (mem_closedBall_zero_iff.mpr hle)
      linarith [le_max_right (1 / 2) ‖φ z₀‖]
    exact le_csSup ⟨M, fun _ ⟨w, ⟨hw, _⟩, heq⟩ ↦ heq ▸ hM w hw⟩ ⟨z, ⟨hz, hrz⟩, rfl⟩

/-- Exact boundary `limsup` formula for the essential norm of `littleCompOpCLM` on
`LittleHarmonicBlochSpace α` (`0 < α`). -/
theorem essentialNorm_littleCompOpCLM_eq_boundaryLimsupWeightRatio {α : ℝ} (hα : 0 < α)
    {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    (littleCompOpCLM h).essentialNorm = boundaryLimsupWeightRatio α φ := by
  rw [essentialNorm_littleCompOpCLM_eq_asympTailWeightRatio hα hφ h,
    boundaryLimsupWeightRatio_eq_asympTailWeightRatio hα hφ h]

/-- Compactness characterization for `littleCompOpCLM` on `LittleHarmonicBlochSpace α` (`0 < α`)
via boundary vanishing of `bloWeightRatio α φ`. -/
theorem isCompactOperator_littleCompOpCLM_iff {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    IsCompactOperator (littleCompOpCLM h) ↔ boundaryLimsupWeightRatio α φ = 0 := by
  rw [← essentialNorm_littleCompOpCLM_eq_zero_iff,
    essentialNorm_littleCompOpCLM_eq_boundaryLimsupWeightRatio hα hφ h]

end BoundaryLimsupEssentialNorm

/-! ### Section 5: Boundedness Below on `HB(α)` -/

section BoundedBelowEquivalence

private lemma norm_reverse_of_origin_oscillation {α : ℝ} {φ : ℂ → ℂ}
    (h : HasBoundedCompOp α φ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {f : HarmonicBlochSpace α}
    (hosc : ‖f (φ 0) - f 0‖ ≤ C * f.seminorm)
    (hsem : δ * f.seminorm ≤ (compOpCLM h f).seminorm) :
    min 1 (δ / (1 + C)) * ‖f‖ ≤ ‖compOpCLM h f‖ ∧
      (δ ≤ 1 → ‖f‖ ≤ (1 / δ) * (1 + C) * ‖compOpCLM h f‖) := by
  have h1C_pos : 0 < 1 + C := by linarith
  have htri : ‖f 0‖ ≤ ‖f (φ 0)‖ + ‖f (φ 0) - f 0‖ := by
    simpa [norm_sub_rev] using norm_add_le (f (φ 0)) (f 0 - f (φ 0))
  have hsem_f : f.seminorm ≤ (1 / δ) * (compOpCLM h f).seminorm := by
    rw [one_div_mul_eq_div, le_div_iff₀' hδ]; exact hsem
  have hf_base : ‖f‖ ≤ ‖(compOpCLM h f) 0‖ + (1 / δ) * (1 + C) * (compOpCLM h f).seminorm := by
    have hmul := mul_le_mul_of_nonneg_left hsem_f h1C_pos.le
    rw [norm_eq_norm_zero_add_seminorm f, compOpCLM_apply_of_mem h f (mem_ball_self one_pos)]
    linarith
  refine ⟨?_, fun hδ1 ↦ ?_⟩
  · let ε : ℝ := min 1 (δ / (1 + C))
    have hε_nn : 0 ≤ ε := le_min zero_le_one (div_nonneg hδ.le h1C_pos.le)
    have hε2 : ε * ((1 / δ) * (1 + C)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_nonneg (one_div_nonneg.mpr hδ.le) h1C_pos.le)).trans_eq
        (by field_simp [hδ.ne', h1C_pos.ne'])
    rw [norm_eq_norm_zero_add_seminorm (compOpCLM h f)]
    exact (mul_le_mul_of_nonneg_left hf_base hε_nn).trans (by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 (δ / (1 + C)))
        (norm_nonneg ((compOpCLM h f) 0))
      have h2 := mul_le_mul_of_nonneg_right hε2 (compOpCLM h f).seminorm_nonneg
      dsimp only [ε] at h2 ⊢; linarith)
  · have h1_le_inv : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
    have hterm1 : ‖(compOpCLM h f) 0‖ ≤ (1 / δ) * (1 + C) * ‖(compOpCLM h f) 0‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)
    rw [norm_eq_norm_zero_add_seminorm (compOpCLM h f)]; linarith

/-- Equivalence between seminorm boundedness below and full-norm boundedness below for a bounded
composition operator `C_φ` on `HarmonicBlochSpace α` (valid for every `α : ℝ`). -/
theorem isSeminormBoundedBelow_compOpCLM_iff_isNormBoundedBelow {α : ℝ} {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    IsSeminormBoundedBelow α (compOpCLM h) ↔ IsNormBoundedBelow α (compOpCLM h) := by
  rw [isSeminormBoundedBelow_iff, isNormBoundedBelow_iff]; constructor
  · rintro ⟨δ, hδ, hsem⟩
    let K : ℝ := ∫ t in (0 : ℝ)..‖φ 0‖, (1 - t ^ 2) ^ (-α)
    have hK_nn : 0 ≤ K := intervalIntegral.integral_nonneg (norm_nonneg (φ 0)) fun t ht ↦ by
      have hφ0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp hφ.zero_mem_ball
      exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2, hφ0]) (-α)
    exact ⟨min 1 (δ / (1 + K)), lt_min one_pos (div_pos hδ (by linarith)), fun f ↦
      (norm_reverse_of_origin_oscillation h hδ hK_nn
        (f.norm_sub_zero_le_integral_seminorm hφ.zero_mem_ball) (hsem f)).1⟩
  · rintro ⟨δ, hδ, hnorm⟩; refine ⟨δ, hδ, fun f ↦ ?_⟩
    let g : HarmonicBlochSpace α := f - const α (f (φ 0))
    have hCg0 : (compOpCLM h g) 0 = 0 := by
      rw [compOpCLM_apply_of_mem h g (mem_ball_self one_pos), sub_apply,
        const_apply_of_mem α _ hφ.zero_mem_ball, sub_self]
    have hCg_norm : ‖compOpCLM h g‖ = (compOpCLM h f).seminorm := by
      rw [norm_eq_norm_zero_add_seminorm, hCg0, norm_zero, zero_add, map_sub,
        compOpCLM_const hφ.mapsTo h, seminorm_sub_const]
    have hg_le : f.seminorm ≤ ‖g‖ := by
      rw [← seminorm_sub_const f (f (φ 0)), norm_eq_norm_zero_add_seminorm]
      linarith [norm_nonneg (g 0)]
    exact (mul_le_mul_of_nonneg_left hg_le hδ.le).trans ((hnorm g).trans_eq hCg_norm)

/-- Origin-normalized seminorm boundedness below of `compOpCLM` is equivalent to full seminorm
boundedness below for every `α : ℝ`. -/
theorem isZeroNormalizedSeminormBoundedBelow_compOpCLM_iff {α : ℝ} {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) :
    IsZeroNormalizedSeminormBoundedBelow α (compOpCLM h) ↔
      IsSeminormBoundedBelow α (compOpCLM h) := by
  refine ⟨?_, IsSeminormBoundedBelow.toZeroNormalized⟩
  rw [isZeroNormalizedSeminormBoundedBelow_iff, isSeminormBoundedBelow_iff]
  rintro ⟨ε, hε, h0⟩; refine ⟨ε, hε, fun f ↦ ?_⟩
  let g : HarmonicBlochSpace α := f - const α (f 0)
  have hg0 : g 0 = 0 := by
    rw [sub_apply, const_apply_of_mem α (f 0) (mem_ball_self one_pos), sub_self]
  have hCg_sem : (compOpCLM h g).seminorm = (compOpCLM h f).seminorm := by
    rw [map_sub, compOpCLM_const hφ.mapsTo h, seminorm_sub_const]
  rw [← seminorm_sub_const f (f 0), ← hCg_sem]; exact h0 g hg0

/-- Quantitative logarithmic norm-boundedness-below estimate on `HarmonicBlochSpace 1` when
`compOpCLM h` is seminorm bounded below by `δ > 0`. -/
theorem norm_le_of_seminorm_bounded_below_one {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (h : HasBoundedCompOp 1 φ) {δ : ℝ} (hδ : 0 < δ)
    (hsem : ∀ g : HarmonicBlochSpace 1, δ * g.seminorm ≤ (compOpCLM h g).seminorm)
    (f : HarmonicBlochSpace 1) :
    ‖f‖ ≤ (1 / δ) * (1 + (1 / 2 : ℝ) * Real.log ((1 + ‖φ 0‖) / (1 - ‖φ 0‖))) *
      ‖compOpCLM h f‖ := by
  have hδ1 : δ ≤ 1 := by
    have h1 := hsem (monomial zero_le_one 1)
    rw [seminorm_monomial_one zero_le_one, mul_one,
      compOpCLM_eq_compCLMOfOneLe le_rfl hφ h] at h1
    have h2 := seminorm_compCLMOfOneLe_le le_rfl hφ.differentiableOn hφ.mapsTo
      (monomial zero_le_one 1)
    rw [seminorm_monomial_one zero_le_one, sub_self, Real.rpow_zero, mul_one] at h2
    exact h1.trans h2
  have hφ0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp hφ.zero_mem_ball
  have hL_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [norm_nonneg (φ 0)])))
  exact (norm_reverse_of_origin_oscillation h hδ hL_nn
    (f.norm_sub_zero_le_log_mul_seminorm hφ.zero_mem_ball) (hsem f)).2 hδ1

/-- Quantitative power-type norm-boundedness-below estimates on `HarmonicBlochSpace α`
(`0 < α`, `α ≠ 1`) when `compOpCLM h` is seminorm bounded below by `δ > 0`. -/
theorem norm_bounded_below_of_seminorm_bounded_below_rpow {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) (h : HasBoundedCompOp α φ) {δ : ℝ} (hδ : 0 < δ)
    (hsem : ∀ g : HarmonicBlochSpace α, δ * g.seminorm ≤ (compOpCLM h g).seminorm) :
    (∀ f : HarmonicBlochSpace α,
      min 1 (δ / (1 + ((1 - ‖φ 0‖) ^ (1 - α) - 1) / (α - 1))) * ‖f‖ ≤ ‖compOpCLM h f‖) ∧
    (δ ≤ 1 → ∀ f : HarmonicBlochSpace α,
      ‖f‖ ≤ (1 / δ) * (1 + ((1 - ‖φ 0‖) ^ (1 - α) - 1) / (α - 1)) * ‖compOpCLM h f‖) := by
  have hφ0 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp hφ.zero_mem_ball
  have hP_nn : 0 ≤ ((1 - ‖φ 0‖) ^ (1 - α) - 1) / (α - 1) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one (by linarith)
        (by linarith [norm_nonneg (φ 0)]) (by linarith))) (by linarith)
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith)
        (by linarith [norm_nonneg (φ 0)]) (by linarith))) (by linarith)
  exact ⟨fun f ↦ (norm_reverse_of_origin_oscillation h hδ hP_nn
      (norm_sub_zero_le_rpow_mul_seminorm hα hα1 f hφ.zero_mem_ball) (hsem f)).1,
    fun hδ1 f ↦ (norm_reverse_of_origin_oscillation h hδ hP_nn
      (norm_sub_zero_le_rpow_mul_seminorm hα hα1 f hφ.zero_mem_ball) (hsem f)).2 hδ1⟩

end BoundedBelowEquivalence

end Papers.arxiv_2202_04326

end
