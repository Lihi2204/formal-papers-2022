module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, Carlo Cattani,
   "Linear canonical wavelet transform and the associated uncertainty principles",
   arXiv:2202.12244 (v1), https://arxiv.org/abs/2202.12244. Original paper copyright (c) 2022
   Bivek Gupta, Amit K. Verma, Carlo Cattani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Linear Canonical Wavelet Transform: Definitions and Foundational API

Core definitions, phase-space geometry, admissibility predicates, time-frequency operators, chirped
daughter wavelets, concentration predicates, generalized dispersions, and non-degenerate Schwartz
witnesses for the 1D linear canonical wavelet transform (LCWT) of Gupta, Verma, and Cattani
(`arXiv:2202.12244v1`).

## Main declarations

* `integral_mul_star_lct1DLIE`, `lct1DLIE_inv_apply_of_ne_zero`,
  `lct1DLIE_apply_inv_of_ne_zero`: conjugate-integral Parseval and `L²` LCT inversion.
* `lcwtMeasure`, `LcwtDomain`, `lcwtHalfDisk`, `measurableSet_lcwtHalfDisk`,
  `lcwtMeasure_lcwtHalfDisk`: phase-space measure `da db` on `ℝ⁺ × ℝ`, evaluation domain,
  and half-disk measure `π s² / 2`.
* `lcwtAdmissibilityIntegrand`, `lcwtAdmissibilityConst`, `lcwtWaveletConst`,
  `IsAdmissibleLCWaveletPair`, `IsAdmissibleLCWavelet`: admissibility constants, symmetry,
  and dilation invariance.
* `lpUnitaryDilate`, `lpTranslate`, `lpLinearModulate`, `waveletAtom`, `lcwtAtom`, `lcwt`:
  unitary operators, daughter wavelets, LCWT `(W^M_ψ f)(a, b)`, integral/convolution formulas,
  and special cases.
* `IsEpsConcentrated`, `lcwtEDispersion`, `HasFiniteLCWTDispersion`, `lcwtDispersion`:
  `ε`-concentration and guarded `p`-th order phase-space dispersion.
* `canonicalSL2Matrix`, `canonicalLCWaveletSchwartz`, `canonicalLCWavelet`,
  `isAdmissibleLCWavelet_canonicalLCWavelet`, `lcwtWaveletConst_canonicalLCWavelet`:
  non-degenerate canonical matrix and Schwartz admissible wavelet with exact constant `1 / 2`.

## Source correspondence

Corresponds to `3rdWorkBivek.tex` (`arXiv:2202.12244v1`):
* `\label{P3ParsevalLCT}` and LCT inversion: `integral_mul_star_lct1DLIE`,
  `lct1DLIE_inv_apply_of_ne_zero`, `lct1DLIE_apply_inv_of_ne_zero`.
* `\label{P3ACPair}`, `\label{P3AC}`: `lcwtAdmissibilityIntegrand`, `lcwtAdmissibilityConst`,
  `lcwtWaveletConst`, `IsAdmissibleLCWaveletPair`, `IsAdmissibleLCWavelet`.
* `\label{P3DW}`, `\label{P3WTDef}`: `waveletAtom`, `lcwtAtom`, `lcwt`, `lcwt_eq_integral`,
  `lcwt_eq_chirp_convolution`.
* `\label{P3theoCard}` and concentration/dispersion definitions: `IsEpsConcentrated`,
  `lcwtHalfDisk`, `lcwtMeasure_lcwtHalfDisk`, `lcwtEDispersion`, `HasFiniteLCWTDispersion`,
  `lcwtDispersion`.

-/

public section
noncomputable section

namespace Papers.arxiv_2202_12244

open Filter Matrix MeasureTheory SchwartzMap Set
open scoped ComplexConjugate Convolution ENNReal InnerProductSpace MatrixGroups NNReal Real Topology

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Private measure and norm helpers -/

private lemma integral_mul_star_eq_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : ∫ x : α, (f : α → ℂ) x * star ((g : α → ℂ) x) ∂μ = ⟪g, f⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]
private lemma integral_norm_sq_lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ x : α, ‖(f : α → ℂ) x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def]
  have hcongr : (fun x : α ↦ ⟪(f : α → ℂ) x, (f : α → ℂ) x⟫_ℂ) =
      fun x : α ↦ ((‖(f : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hcongr]
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using
    (congr_arg Complex.re (integral_complex_ofReal (f := fun x : α ↦ ‖(f : α → ℂ) x‖ ^ 2))).symm
private lemma integrable_norm_sq_lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : Integrable (fun x : α ↦ ‖(f : α → ℂ) x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
private lemma integrable_ofReal_iff_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} : Integrable (fun x ↦ (g x : ℂ)) μ ↔ Integrable g μ :=
  ⟨fun h ↦ by simpa using h.re, fun h ↦ h.ofReal⟩
private lemma quasiMeasurePreserving_inv_Ioi :
    QuasiMeasurePreserving (Inv.inv : ℝ → ℝ) (volume.restrict (Set.Ioi (0 : ℝ))) volume := by
  refine ⟨measurable_inv.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hNmeas hNnull ↦ ?_⟩
  rw [Measure.map_apply measurable_inv hNmeas]
  have himg : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ inv_pos.mpr hx, fun hy ↦ ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩⟩
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((y ^ 2)⁻¹) * N.indicator 1 y
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x hx ↦ (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt)
    (fun _ _ _ _ h ↦ inv_injective h) g
  have hlhs : ∫⁻ y in Set.Ioi (0 : ℝ), g y = 0 := by
    refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hNnull)] with y hy; simp [g, hy]
  rw [himg, hlhs] at h1; rw [← lintegral_indicator_one (hNmeas.preimage measurable_inv), h1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hcancel : ENNReal.ofReal |-(x ^ 2)⁻¹| * ENNReal.ofReal (((x⁻¹) ^ 2)⁻¹) = 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx0)), inv_pow, inv_inv,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (sq_pos_of_pos hx0).ne',
      ENNReal.ofReal_one]
  dsimp only [g]; rw [← mul_assoc, hcancel, one_mul]; by_cases hxN : x⁻¹ ∈ N <;> simp [hxN]

/-- On `Set.Ioi 0`, `a ↦ ξ / a` is quasi-measure-preserving from `volume.restrict (Set.Ioi 0)` to
`volume` for every `ξ ≠ 0`. -/
theorem quasiMeasurePreserving_div_Ioi {ξ : ℝ} (hξ : ξ ≠ 0) :
    QuasiMeasurePreserving (fun a : ℝ ↦ ξ / a) (volume.restrict (Set.Ioi (0 : ℝ))) volume := by
  rw [show (fun a : ℝ ↦ ξ / a) = (fun u : ℝ ↦ ξ • u) ∘ (Inv.inv : ℝ → ℝ) by
    funext a; simp [div_eq_mul_inv]]
  exact (Measure.quasiMeasurePreserving_smul volume hξ).comp quasiMeasurePreserving_inv_Ioi

/-! ### LCT preliminaries: Parseval and inversion on `L²(ℝ)` -/

/-- Parseval identity `∫ (L^M f)(ξ) conj((L^M g)(ξ)) dξ = ∫ f(t) conj(g(t)) dt` on `L²(ℝ)`. -/
theorem integral_mul_star_lct1DLIE (M : SL(2, ℝ)) (f g : L2R) :
    ∫ ξ : ℝ, (lct1DLIE M f : ℝ → ℂ) ξ * star ((lct1DLIE M g : ℝ → ℂ) ξ) =
      ∫ t : ℝ, (f : ℝ → ℂ) t * star ((g : ℝ → ℂ) t) := by
  rw [integral_mul_star_eq_inner, integral_mul_star_eq_inner, inner_lct1DLIE]
/-- Left inversion `L^{M⁻¹} (L^M f) = f` on `L²(ℝ)` for `M 0 1 ≠ 0`. -/
theorem lct1DLIE_inv_apply_of_ne_zero {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) (f : L2R) :
    lct1DLIE M⁻¹ (lct1DLIE M f) = f := by
  rw [← lct1DLIE_symm_eq_inv_of_ne_zero hB, LinearIsometryEquiv.symm_apply_apply]
/-- Right inversion `L^M (L^{M⁻¹} f) = f` on `L²(ℝ)` for `M 0 1 ≠ 0`. -/
theorem lct1DLIE_apply_inv_of_ne_zero {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) (f : L2R) :
    lct1DLIE M (lct1DLIE M⁻¹ f) = f := by
  rw [← lct1DLIE_symm_eq_inv_of_ne_zero hB, LinearIsometryEquiv.apply_symm_apply]

/-! ### Phase-space measure and half-disk geometry -/

/-- Phase-space Lebesgue product measure `da db` on `ℝ⁺ × ℝ`. -/
def lcwtMeasure : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
theorem lcwtMeasure_def : lcwtMeasure = (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by rfl
/-- Sigma-finiteness of `lcwtMeasure` for Fubini–Tonelli integration on `ℝ⁺ × ℝ`. -/
instance instSigmaFiniteLcwtMeasure : SigmaFinite lcwtMeasure :=
  inferInstanceAs (SigmaFinite ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
/-- `lcwtMeasure` coincides with planar Lebesgue `volume` restricted to `(0, ∞) × ℝ`. -/
theorem lcwtMeasure_eq_restrict_volume :
    lcwtMeasure = (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rw [lcwtMeasure_def, Measure.restrict_prod_eq_prod_univ]; rfl
/-- For any `Ω ⊆ (0, ∞) × ℝ`, `lcwtMeasure Ω` agrees with planar Lebesgue measure `volume Ω`. -/
theorem lcwtMeasure_eq_volume_of_subset {Ω : Set (ℝ × ℝ)}
    (hΩ : Ω ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) : lcwtMeasure Ω = volume Ω := by
  rw [lcwtMeasure_eq_restrict_volume, Measure.restrict_apply' (measurableSet_Ioi.prod .univ),
    Set.inter_eq_left.mpr hΩ]
/-- Tonelli iterated Lebesgue integral formula for `lcwtMeasure`. -/
theorem lintegral_lcwtMeasure {f : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f lcwtMeasure) :
    ∫⁻ z : ℝ × ℝ, f z ∂lcwtMeasure = ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, f (a, b) := by
  rw [lcwtMeasure_def, lintegral_prod _ hf]
/-- Fubini iterated Bochner integral formula for `lcwtMeasure`. -/
theorem integral_lcwtMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Integrable f lcwtMeasure) :
    ∫ z : ℝ × ℝ, f z ∂lcwtMeasure = ∫ a in Set.Ioi (0 : ℝ), ∫ b : ℝ, f (a, b) := by
  rw [lcwtMeasure_def, integral_prod _ hf]
/-- Pointwise phase-space domain `(0, ∞) × ℝ` for reproducing kernel evaluation of the LCWT. -/
abbrev LcwtDomain : Type := Set.Ioi (0 : ℝ) × ℝ

/-- Closed right half-disk `G_s = {(a, b) ∈ ℝ⁺ × ℝ | a² + b² ≤ s²}` of radius `s`. -/
def lcwtHalfDisk (s : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ s ^ 2}
theorem lcwtHalfDisk_def (s : ℝ) :
    lcwtHalfDisk s = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ s ^ 2} := by rfl
@[simp, grind =] theorem mem_lcwtHalfDisk {s : ℝ} {p : ℝ × ℝ} :
    p ∈ lcwtHalfDisk s ↔ 0 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ s ^ 2 := by rfl
/-- Measurability of the closed half-disk `lcwtHalfDisk s`. -/
theorem measurableSet_lcwtHalfDisk (s : ℝ) : MeasurableSet (lcwtHalfDisk s) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      measurable_const)

/-- Exact phase-space measure `lcwtMeasure (lcwtHalfDisk s) = π s² / 2` for `0 ≤ s`. -/
theorem lcwtMeasure_lcwtHalfDisk {s : ℝ} (hs : 0 ≤ s) :
    lcwtMeasure (lcwtHalfDisk s) = ENNReal.ofReal (Real.pi * s ^ 2 / 2) := by
  rw [lcwtMeasure_eq_volume_of_subset (Ω := lcwtHalfDisk s) (fun _ hp ↦ ⟨hp.1, trivial⟩)]
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ s ^ 2}
  have hD : MeasurableSet D := measurableSet_le
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const
  have hpre : Complex.measurableEquivRealProd ⁻¹' D = Metric.closedBall (0 : ℂ) s := by
    ext z; simp only [mem_preimage, Complex.measurableEquivRealProd_apply, D, Set.mem_ofPred_eq,
      Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_sq₀ (norm_nonneg z) hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  have hvol_D : volume D = ENNReal.ofReal (Real.pi * s ^ 2) := by
    rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage hD.nullMeasurableSet, hpre,
      Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (sq_nonneg s), mul_comm]
  have hrefl : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) id)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  let Hneg : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ s ^ 2}
  have hHneg : MeasurableSet Hneg := (measurableSet_lt measurable_fst measurable_const).inter hD
  have hvol_neg : volume Hneg = volume (lcwtHalfDisk s) := by
    rw [← hrefl.measure_preimage hHneg.nullMeasurableSet]
    congr 1; ext ⟨a, b⟩; simp [Hneg, lcwtHalfDisk_def, Prod.map]
  let Z : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ s ^ 2}
  have hZ : volume Z = 0 := by
    refine measure_mono_null (t := {(0 : ℝ)} ×ˢ Set.univ) (fun p hp ↦ ⟨hp.1, trivial⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hpart : D = (lcwtHalfDisk s ∪ Hneg) ∪ Z := by
    ext ⟨a, b⟩; simp only [D, lcwtHalfDisk_def, Hneg, Z, mem_union, Set.mem_ofPred_eq]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt <;> tauto
  have hdisj : Disjoint (lcwtHalfDisk s) Hneg :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ (lt_asymm hp1.1 hp2.1).elim
  have hunion_Z : volume ((lcwtHalfDisk s ∪ Hneg) ∪ Z) = volume (lcwtHalfDisk s ∪ Hneg) :=
    le_antisymm ((measure_union_le _ _).trans (by simp [hZ])) (measure_mono Set.subset_union_left)
  have htwo : 2 * volume (lcwtHalfDisk s) = 2 * ENNReal.ofReal (Real.pi * s ^ 2 / 2) := by
    calc 2 * volume (lcwtHalfDisk s) = volume (lcwtHalfDisk s) + volume Hneg := by
          rw [two_mul, hvol_neg]
      _ = ENNReal.ofReal (Real.pi * s ^ 2) := by
          rw [← measure_union hdisj hHneg, ← hunion_Z, ← hpart, hvol_D]
      _ = 2 * ENNReal.ofReal (Real.pi * s ^ 2 / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
          congr 1; ring
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp htwo

/-! ### Admissible linear canonical wavelets and wavelet pairs -/

section Admissibility
variable (M : SL(2, ℝ)) (ψ φ : L2R)
/-- Admissibility integrand `conj((L^M ψ)(ξ / a)) * (L^M φ)(ξ / a) / a` for `(ψ, φ)`. -/
def lcwtAdmissibilityIntegrand (ξ a : ℝ) : ℂ :=
  star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) * (lct1DLIE M φ : ℝ → ℂ) (ξ / a) / (a : ℂ)
theorem lcwtAdmissibilityIntegrand_def (ξ a : ℝ) : lcwtAdmissibilityIntegrand M ψ φ ξ a =
    star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) * (lct1DLIE M φ : ℝ → ℂ) (ξ / a) / (a : ℂ) := by rfl
@[simp, grind =] theorem lcwtAdmissibilityIntegrand_apply (ξ a : ℝ) :
    lcwtAdmissibilityIntegrand M ψ φ ξ a =
      star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) * (lct1DLIE M φ : ℝ → ℂ) (ξ / a) / (a : ℂ) := by rfl
/-- Conjugate symmetry of `lcwtAdmissibilityIntegrand` under swapping `ψ` and `φ`. -/
theorem lcwtAdmissibilityIntegrand_swap (ξ a : ℝ) :
    lcwtAdmissibilityIntegrand M φ ψ ξ a = star (lcwtAdmissibilityIntegrand M ψ φ ξ a) := by
  rw [lcwtAdmissibilityIntegrand_apply, lcwtAdmissibilityIntegrand_apply, star_div₀, star_mul',
    star_star, mul_comm, Complex.star_def, Complex.conj_ofReal]
private lemma lcwtAdmissibilityIntegrand_self (ξ a : ℝ) : lcwtAdmissibilityIntegrand M ψ ψ ξ a =
    ((‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a : ℝ) : ℂ) := by
  rw [lcwtAdmissibilityIntegrand_apply, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_pow]
/-- Complex cross-admissibility constant `C_{ψ, φ, M}` for `(ψ, φ)` in `L²(ℝ)`. -/
def lcwtAdmissibilityConst : ℂ := ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ 1 a
theorem lcwtAdmissibilityConst_def : lcwtAdmissibilityConst M ψ φ =
    ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ 1 a := by rfl
/-- Swapping `ψ` and `φ` conjugates `lcwtAdmissibilityConst M ψ φ`. -/
theorem lcwtAdmissibilityConst_swap :
    lcwtAdmissibilityConst M φ ψ = star (lcwtAdmissibilityConst M ψ φ) := by
  rw [lcwtAdmissibilityConst_def, lcwtAdmissibilityConst_def, Complex.star_def, ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
    rw [lcwtAdmissibilityIntegrand_swap, Complex.star_def]
/-- Real wavelet admissibility constant `C_{ψ, M} = ∫_{a > 0} ‖(L^M ψ)(1 / a)‖² / a`. -/
def lcwtWaveletConst : ℝ := ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (1 / a)‖ ^ 2 / a
theorem lcwtWaveletConst_def : lcwtWaveletConst M ψ =
    ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (1 / a)‖ ^ 2 / a := by rfl
/-- Nonnegativity of `lcwtWaveletConst M ψ`. -/
theorem lcwtWaveletConst_nonneg : 0 ≤ lcwtWaveletConst M ψ :=
  setIntegral_nonneg measurableSet_Ioi fun _ ha ↦ div_nonneg (sq_nonneg _) (mem_Ioi.mp ha).le
@[simp] theorem lcwtWaveletConst_zero : lcwtWaveletConst M 0 = 0 := by
  rw [lcwtWaveletConst_def, map_zero]; refine integral_eq_zero_of_ae ?_
  filter_upwards [(quasiMeasurePreserving_div_Ioi one_ne_zero).ae_eq_comp
    (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with a ha
  simp only [Function.comp_apply, Pi.zero_apply] at ha
  rw [Pi.zero_apply, ha, norm_zero, zero_pow two_ne_zero, zero_div]
/-- Agreement of `lcwtAdmissibilityConst M ψ ψ` with `lcwtWaveletConst M ψ`. -/
theorem lcwtAdmissibilityConst_self :
    lcwtAdmissibilityConst M ψ ψ = (lcwtWaveletConst M ψ : ℂ) := by
  rw [lcwtAdmissibilityConst_def, lcwtWaveletConst_def, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ lcwtAdmissibilityIntegrand_self M ψ 1 a
/-- Admissible linear canonical wavelet pair `(ψ, φ)` with respect to `M : SL(2, ℝ)`. -/
def IsAdmissibleLCWaveletPair : Prop :=
  (∀ ξ : ℝ, |ξ| = 1 → IntegrableOn (lcwtAdmissibilityIntegrand M ψ φ ξ) (Set.Ioi 0) volume) ∧
    (∀ ξ : ℝ, |ξ| = 1 →
      ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ ξ a =
        lcwtAdmissibilityConst M ψ φ) ∧
    lcwtAdmissibilityConst M ψ φ ≠ 0
theorem isAdmissibleLCWaveletPair_def : IsAdmissibleLCWaveletPair M ψ φ =
    ((∀ ξ : ℝ, |ξ| = 1 → IntegrableOn (lcwtAdmissibilityIntegrand M ψ φ ξ) (Set.Ioi 0) volume) ∧
      (∀ ξ : ℝ, |ξ| = 1 → ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ ξ a =
          lcwtAdmissibilityConst M ψ φ) ∧ lcwtAdmissibilityConst M ψ φ ≠ 0) := by rfl
end Admissibility

section AdmissibilityLemmas
variable {M : SL(2, ℝ)} {ψ φ : L2R}
@[simp, grind =] theorem isAdmissibleLCWaveletPair_iff : IsAdmissibleLCWaveletPair M ψ φ ↔
    (∀ ξ : ℝ, |ξ| = 1 → IntegrableOn (lcwtAdmissibilityIntegrand M ψ φ ξ) (Set.Ioi 0) volume) ∧
      (∀ ξ : ℝ, |ξ| = 1 → ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ ξ a =
          lcwtAdmissibilityConst M ψ φ) ∧ lcwtAdmissibilityConst M ψ φ ≠ 0 := by rfl
/-- Integrability of `lcwtAdmissibilityIntegrand` at unit frequencies `|ξ| = 1`. -/
theorem IsAdmissibleLCWaveletPair.integrableOn_of_abs_eq_one
    (h : IsAdmissibleLCWaveletPair M ψ φ) {ξ : ℝ} (hξ : |ξ| = 1) :
    IntegrableOn (lcwtAdmissibilityIntegrand M ψ φ ξ) (Set.Ioi 0) volume := h.1 ξ hξ
/-- Constancy of the admissibility integral at unit frequencies `|ξ| = 1`. -/
theorem IsAdmissibleLCWaveletPair.integral_eq_of_abs_eq_one
    (h : IsAdmissibleLCWaveletPair M ψ φ) {ξ : ℝ} (hξ : |ξ| = 1) :
    ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ ξ a =
      lcwtAdmissibilityConst M ψ φ := h.2.1 ξ hξ
/-- Nonvanishing of `lcwtAdmissibilityConst` for an admissible wavelet pair. -/
theorem IsAdmissibleLCWaveletPair.admissibilityConst_ne_zero
    (h : IsAdmissibleLCWaveletPair M ψ φ) : lcwtAdmissibilityConst M ψ φ ≠ 0 := h.2.2
/-- Symmetry of admissible linear canonical wavelet pairs under swapping `(ψ, φ)` to `(φ, ψ)`. -/
theorem IsAdmissibleLCWaveletPair.symm (h : IsAdmissibleLCWaveletPair M ψ φ) :
    IsAdmissibleLCWaveletPair M φ ψ := by
  have hcongr : ∀ ξ : ℝ, lcwtAdmissibilityIntegrand M φ ψ ξ =
      fun a ↦ star (lcwtAdmissibilityIntegrand M ψ φ ξ a) :=
    fun ξ ↦ funext (lcwtAdmissibilityIntegrand_swap M ψ φ ξ)
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
  · rw [IntegrableOn, hcongr ξ]
    exact (h.1 ξ hξ).norm.mono'
      (continuous_star.comp_aestronglyMeasurable (h.1 ξ hξ).aestronglyMeasurable)
      (.of_forall fun _ ↦ by simp)
  · rw [hcongr ξ, lcwtAdmissibilityConst_swap M ψ φ]
    simp_rw [Complex.star_def]; rw [integral_conj, h.2.1 ξ hξ]
  · rw [lcwtAdmissibilityConst_swap]; exact star_ne_zero.mpr h.2.2
private lemma lcwtAdmissibilityIntegrand_rescale (M : SL(2, ℝ)) (ψ φ : L2R) {ξ : ℝ} (hξ : ξ ≠ 0)
    (a : ℝ) : lcwtAdmissibilityIntegrand M ψ φ ξ a =
      (|ξ|⁻¹ : ℝ) • lcwtAdmissibilityIntegrand M ψ φ (ξ / |ξ|) (|ξ|⁻¹ * a) := by
  let r : ℝ := |ξ|
  have hr : r ≠ 0 := abs_ne_zero.mpr hξ
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  change lcwtAdmissibilityIntegrand M ψ φ ξ a =
    r⁻¹ • lcwtAdmissibilityIntegrand M ψ φ (ξ / r) (r⁻¹ * a)
  simp only [lcwtAdmissibilityIntegrand_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul]
  have harg : (ξ / r) / (r⁻¹ * a) = ξ / a := by
    rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv ξ r,
      show ξ * r⁻¹ * (r * a⁻¹) = (r⁻¹ * r) * (ξ * a⁻¹) by ring,
      inv_mul_cancel₀ hr, one_mul, div_eq_mul_inv]
  rw [harg, div_eq_mul_inv _ ((r : ℂ)⁻¹ * (a : ℂ)), mul_inv, inv_inv, div_eq_mul_inv]
  set w : ℂ := star ((lct1DLIE M ψ : ℝ → ℂ) (ξ / a)) * (lct1DLIE M φ : ℝ → ℂ) (ξ / a)
  calc w * (a : ℂ)⁻¹ = ((r : ℂ)⁻¹ * (r : ℂ)) * (w * (a : ℂ)⁻¹) := by
        rw [inv_mul_cancel₀ hrC, one_mul]
    _ = (r : ℂ)⁻¹ * (w * ((r : ℂ) * (a : ℂ)⁻¹)) := by ring
/-- Dilation invariance of integrability across all `ξ ≠ 0` for an admissible wavelet pair. -/
theorem IsAdmissibleLCWaveletPair.integrableOn_of_ne_zero
    (h : IsAdmissibleLCWaveletPair M ψ φ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    IntegrableOn (lcwtAdmissibilityIntegrand M ψ φ ξ) (Set.Ioi 0) volume := by
  let r : ℝ := |ξ|; have hr_pos : 0 < r := abs_pos.mpr hξ
  rw [funext (lcwtAdmissibilityIntegrand_rescale M ψ φ hξ)]; refine Integrable.smul r⁻¹ ?_
  change IntegrableOn (fun a ↦ lcwtAdmissibilityIntegrand M ψ φ (ξ / r) (r⁻¹ * a)) (Set.Ioi 0) _
  rw [integrableOn_Ioi_comp_mul_left_iff _ 0 (inv_pos.mpr hr_pos), mul_zero]
  exact h.1 (ξ / r) (by rw [abs_div, abs_of_pos hr_pos, div_self hr_pos.ne'])
/-- Dilation invariance of the admissibility integral across all `ξ ≠ 0`. -/
theorem IsAdmissibleLCWaveletPair.integral_eq_of_ne_zero
    (h : IsAdmissibleLCWaveletPair M ψ φ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ φ ξ a =
      lcwtAdmissibilityConst M ψ φ := by
  let r : ℝ := |ξ|; have hr_pos : 0 < r := abs_pos.mpr hξ
  rw [funext (lcwtAdmissibilityIntegrand_rescale M ψ φ hξ), integral_smul,
    integral_comp_mul_left_Ioi _ 0 (inv_pos.mpr hr_pos), mul_zero, inv_inv, smul_smul,
    inv_mul_cancel₀ hr_pos.ne', one_smul,
    h.2.1 (ξ / r) (by rw [abs_div, abs_of_pos hr_pos, div_self hr_pos.ne'])]
end AdmissibilityLemmas

/-- Admissible linear canonical wavelet (ALCW) `ψ ∈ L²(ℝ)` with respect to `M : SL(2, ℝ)`. -/
def IsAdmissibleLCWavelet (M : SL(2, ℝ)) (ψ : L2R) : Prop :=
  (∀ ξ : ℝ, |ξ| = 1 →
      IntegrableOn (fun a : ℝ ↦ ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) (Set.Ioi 0) volume) ∧
    (∀ ξ : ℝ, |ξ| = 1 → ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a =
        lcwtWaveletConst M ψ) ∧ 0 < lcwtWaveletConst M ψ
theorem isAdmissibleLCWavelet_def (M : SL(2, ℝ)) (ψ : L2R) : IsAdmissibleLCWavelet M ψ =
    ((∀ ξ : ℝ, |ξ| = 1 →
        IntegrableOn (fun a : ℝ ↦ ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) (Set.Ioi 0) volume) ∧
      (∀ ξ : ℝ, |ξ| = 1 → ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a =
          lcwtWaveletConst M ψ) ∧ 0 < lcwtWaveletConst M ψ) := by rfl

section SingleWaveletLemmas
variable {M : SL(2, ℝ)} {ψ : L2R}
@[simp, grind =] theorem isAdmissibleLCWavelet_iff : IsAdmissibleLCWavelet M ψ ↔
    (∀ ξ : ℝ, |ξ| = 1 →
        IntegrableOn (fun a : ℝ ↦ ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) (Set.Ioi 0) volume) ∧
      (∀ ξ : ℝ, |ξ| = 1 → ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a =
          lcwtWaveletConst M ψ) ∧ 0 < lcwtWaveletConst M ψ := by rfl
/-- Strict positivity of `lcwtWaveletConst M ψ` for an admissible wavelet `ψ`. -/
theorem IsAdmissibleLCWavelet.waveletConst_pos (h : IsAdmissibleLCWavelet M ψ) :
    0 < lcwtWaveletConst M ψ := h.2.2
/-- Nonvanishing of `lcwtWaveletConst M ψ` for an admissible wavelet `ψ`. -/
theorem IsAdmissibleLCWavelet.waveletConst_ne_zero (h : IsAdmissibleLCWavelet M ψ) :
    lcwtWaveletConst M ψ ≠ 0 := h.waveletConst_pos.ne'
/-- Every admissible linear canonical wavelet is nonzero in `L²(ℝ)`. -/
theorem IsAdmissibleLCWavelet.ne_zero (h : IsAdmissibleLCWavelet M ψ) : ψ ≠ 0 := by
  rintro rfl; exact h.waveletConst_pos.ne' (lcwtWaveletConst_zero M)
/-- `ψ` is an admissible wavelet if and only if `(ψ, ψ)` is an admissible wavelet pair. -/
theorem isAdmissibleLCWavelet_iff_pair_self :
    IsAdmissibleLCWavelet M ψ ↔ IsAdmissibleLCWaveletPair M ψ ψ := by
  rw [isAdmissibleLCWavelet_iff, isAdmissibleLCWaveletPair_iff]
  have hcongr : ∀ ξ : ℝ, lcwtAdmissibilityIntegrand M ψ ψ ξ =
      fun a ↦ ((‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a : ℝ) : ℂ) :=
    fun ξ ↦ funext (lcwtAdmissibilityIntegrand_self M ψ ξ)
  have hint : ∀ ξ : ℝ, IntegrableOn (lcwtAdmissibilityIntegrand M ψ ψ ξ) (Set.Ioi 0) volume ↔
      IntegrableOn (fun a ↦ ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) (Set.Ioi 0) volume :=
    fun ξ ↦ by rw [IntegrableOn, IntegrableOn, hcongr ξ, integrable_ofReal_iff_real]
  have heval : ∀ ξ : ℝ,
      (∫ a in Set.Ioi (0 : ℝ), lcwtAdmissibilityIntegrand M ψ ψ ξ a =
          lcwtAdmissibilityConst M ψ ψ) ↔
        (∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a =
          lcwtWaveletConst M ψ) := fun ξ ↦ by
    rw [hcongr ξ]
    change (∫ a in Set.Ioi (0 : ℝ), ((‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a : ℝ) : ℂ)) =
      lcwtAdmissibilityConst M ψ ψ ↔ _
    rw [integral_complex_ofReal, lcwtAdmissibilityConst_self, Complex.ofReal_inj]
  have hpos : lcwtAdmissibilityConst M ψ ψ ≠ 0 ↔ 0 < lcwtWaveletConst M ψ := by
    rw [lcwtAdmissibilityConst_self, ne_eq, Complex.ofReal_eq_zero, lt_iff_le_and_ne,
      and_iff_right (lcwtWaveletConst_nonneg M ψ), eq_comm]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun ξ hξ ↦ (hint ξ).mpr (h1 ξ hξ),
      fun ξ hξ ↦ (heval ξ).mpr (h2 ξ hξ), hpos.mpr h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun ξ hξ ↦ (hint ξ).mp (h1 ξ hξ),
      fun ξ hξ ↦ (heval ξ).mp (h2 ξ hξ), hpos.mp h3⟩⟩
/-- Dilation invariance of integrability for an admissible wavelet across all `ξ ≠ 0`. -/
theorem IsAdmissibleLCWavelet.integrableOn_of_ne_zero
    (h : IsAdmissibleLCWavelet M ψ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    IntegrableOn (fun a : ℝ ↦ ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) (Set.Ioi 0) volume := by
  have hpair := (isAdmissibleLCWavelet_iff_pair_self.mp h).integrableOn_of_ne_zero hξ
  rwa [IntegrableOn, funext (lcwtAdmissibilityIntegrand_self M ψ ξ), integrable_ofReal_iff_real]
    at hpair
/-- Dilation invariance of `lcwtWaveletConst M ψ` across all `ξ ≠ 0`. -/
theorem IsAdmissibleLCWavelet.integral_eq_of_ne_zero
    (h : IsAdmissibleLCWavelet M ψ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a =
      lcwtWaveletConst M ψ := by
  have hpair := (isAdmissibleLCWavelet_iff_pair_self.mp h).integral_eq_of_ne_zero hξ
  rw [funext (lcwtAdmissibilityIntegrand_self M ψ ξ)] at hpair
  change (∫ a in Set.Ioi (0 : ℝ), ((‖(lct1DLIE M ψ : ℝ → ℂ) (ξ / a)‖ ^ 2 / a : ℝ) : ℂ)) =
    lcwtAdmissibilityConst M ψ ψ at hpair
  rwa [integral_complex_ofReal, lcwtAdmissibilityConst_self, Complex.ofReal_inj] at hpair
end SingleWaveletLemmas

/-! ### Unitary dilation, translation, modulation, daughter wavelets, and the LCWT -/

/-- Unitary `L²(ℝ)` dilation `(δ_c g)(t) = √c g(c t)` for `c > 0`. -/
def lpUnitaryDilate (c : ℝ) (hc : 0 < c) (g : L2R) : L2R := scaleLIE c⁻¹ (inv_ne_zero hc.ne') g
theorem lpUnitaryDilate_def (c : ℝ) (hc : 0 < c) (g : L2R) :
    lpUnitaryDilate c hc g = scaleLIE c⁻¹ (inv_ne_zero hc.ne') g := by rfl
/-- Almost-everywhere evaluation `(lpUnitaryDilate c hc g)(t) = √c g(c t)` on `ℝ`. -/
theorem coeFn_lpUnitaryDilate {c : ℝ} (hc : 0 < c) (g : L2R) :
    (lpUnitaryDilate c hc g : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (Real.sqrt c : ℂ) * (g : ℝ → ℂ) (c * t) := by
  rw [lpUnitaryDilate_def, scaleLIE_eq_dilateLinearIsometryEquiv]; simp only [inv_inv]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc.ne' g] with t ht
  rw [ht, Module.finrank_self, Nat.cast_one, abs_of_pos hc, ← Real.sqrt_eq_rpow,
    Complex.real_smul, smul_eq_mul]
@[simp] theorem norm_lpUnitaryDilate {c : ℝ} (hc : 0 < c) (g : L2R) :
    ‖lpUnitaryDilate c hc g‖ = ‖g‖ := (scaleLIE c⁻¹ (inv_ne_zero hc.ne')).norm_map g

/-- Unitary `L²(ℝ)` translation `(τ_y g)(t) = g(t - y)` for `y ∈ ℝ`. -/
def lpTranslate (y : ℝ) (g : L2R) : L2R :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right (volume : Measure ℝ) y)
    (measurePreserving_sub_right (volume : Measure ℝ) (-y)) (.of_eq (funext fun t ↦ by simp)) g
/-- Almost-everywhere evaluation `(lpTranslate y g)(t) = g(t - y)` on `ℝ`. -/
theorem coeFn_lpTranslate (y : ℝ) (g : L2R) :
    (lpTranslate y g : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (g : ℝ → ℂ) (t - y) := by
  simpa only [lpTranslate, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right (volume : Measure ℝ) y)
      (measurePreserving_sub_right (volume : Measure ℝ) (-y)) (.of_eq (funext fun t ↦ by simp)) g
@[simp] theorem norm_lpTranslate (y : ℝ) (g : L2R) : ‖lpTranslate y g‖ = ‖g‖ :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right (volume : Measure ℝ) y)
    (measurePreserving_sub_right (volume : Measure ℝ) (-y))
    (.of_eq (funext fun t ↦ by simp))).norm_map g

private lemma lpTranslate_eq_measureTranslateLp (y : ℝ) (g : L2R) :
    lpTranslate y g = Measure.translateLp (volume : Measure ℝ) 2 (-y) g := by
  apply Lp.ext
  filter_upwards [coeFn_lpTranslate y g,
    Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (-y) g] with t h1 h2
  rw [h1, h2, Function.comp_apply, sub_eq_add_neg]

/-- Strong `L²` continuity of `y ↦ lpTranslate y g`. -/
theorem continuous_lpTranslate (g : L2R) : Continuous (fun y : ℝ ↦ lpTranslate y g) := by
  rw [show (fun y : ℝ ↦ lpTranslate y g) =
    fun y : ℝ ↦ Measure.translateLp (volume : Measure ℝ) 2 (-y) g from
    funext fun y ↦ lpTranslate_eq_measureTranslateLp y g]
  exact (Measure.continuous_translateLp ENNReal.ofNat_ne_top g).comp continuous_neg

private lemma memLp_linearModulate (ω : ℝ) (g : L2R) :
    MemLp (fun t : ℝ ↦ Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (g : ℝ → ℂ) t) 2 volume :=
  (Lp.memLp g).mono (((by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g))
    (.of_forall fun _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- Unitary `L²(ℝ)` linear frequency modulation `(M_ω g)(t) = exp(i ω t) g(t)`. -/
def lpLinearModulate (ω : ℝ) (g : L2R) : L2R := (memLp_linearModulate ω g).toLp
  (fun t : ℝ ↦ Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (g : ℝ → ℂ) t)
/-- Almost-everywhere evaluation `(lpLinearModulate ω g)(t) = exp(i ω t) g(t)` on `ℝ`. -/
theorem coeFn_lpLinearModulate (ω : ℝ) (g : L2R) : (lpLinearModulate ω g : ℝ → ℂ) =ᵐ[volume]
    fun t : ℝ ↦ Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (g : ℝ → ℂ) t :=
  (memLp_linearModulate ω g).coeFn_toLp
@[simp] theorem norm_lpLinearModulate (ω : ℝ) (g : L2R) : ‖lpLinearModulate ω g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_lpLinearModulate ω g] with t ht
  rw [ht, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Classical daughter wavelet `ψ_{a,b}(t) = √a ψ(a(t - b))` for `0 < a` (`0` for `a ≤ 0`). -/
def waveletAtom (ψ : L2R) (a b : ℝ) : L2R :=
  if ha : 0 < a then lpTranslate b (lpUnitaryDilate a ha ψ) else 0
theorem waveletAtom_def (ψ : L2R) (a b : ℝ) :
    waveletAtom ψ a b = if ha : 0 < a then lpTranslate b (lpUnitaryDilate a ha ψ) else 0 := by rfl
/-- Almost-everywhere evaluation `(waveletAtom ψ a b)(t) = √a ψ(a(t - b))` for `0 < a`. -/
theorem coeFn_waveletAtom (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (waveletAtom ψ a b : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (a * (t - b)) := by
  simp only [waveletAtom_def, ha, ↓reduceDIte]
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving
  filter_upwards [coeFn_lpTranslate b (lpUnitaryDilate a ha ψ),
    hmp.ae_eq_comp (coeFn_lpUnitaryDilate ha ψ)] with t htr hdil
  dsimp only [Function.comp_apply] at hdil; rw [htr, hdil]
@[simp] theorem norm_waveletAtom (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ‖waveletAtom ψ a b‖ = ‖ψ‖ := by simp [waveletAtom_def, ha]

/-- Chirped daughter wavelet `ψ^M_{a,b}(t) = exp(-i A/(2B)((t² - b²) - (a(t - b))²)) √a ψ(a(t - b))`
for `0 < a` (`0` for `a ≤ 0`). -/
def lcwtAtom (M : SL(2, ℝ)) (ψ : L2R) (a b : ℝ) : L2R :=
  if ha : 0 < a then
    Complex.exp ((((M 0 0 / M 0 1) * b ^ 2 / 2 : ℝ) : ℂ) * Complex.I) •
      chirpMulLIE (-(M 0 0 / M 0 1))
        (lpTranslate b (lpUnitaryDilate a ha (chirpMulLIE (M 0 0 / M 0 1) ψ)))
  else 0
theorem lcwtAtom_def (M : SL(2, ℝ)) (ψ : L2R) (a b : ℝ) : lcwtAtom M ψ a b =
    if ha : 0 < a then Complex.exp ((((M 0 0 / M 0 1) * b ^ 2 / 2 : ℝ) : ℂ) * Complex.I) •
      chirpMulLIE (-(M 0 0 / M 0 1))
        (lpTranslate b (lpUnitaryDilate a ha (chirpMulLIE (M 0 0 / M 0 1) ψ))) else 0 := by rfl
/-- Unitary chirp-translation-dilation factorization of `lcwtAtom M ψ a b` for `0 < a`. -/
theorem lcwtAtom_eq_chirpMulLIE (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    lcwtAtom M ψ a b = Complex.exp ((((M 0 0 / M 0 1) * b ^ 2 / 2 : ℝ) : ℂ) * Complex.I) •
      chirpMulLIE (-(M 0 0 / M 0 1))
        (lpTranslate b (lpUnitaryDilate a ha (chirpMulLIE (M 0 0 / M 0 1) ψ))) := by
  simp only [lcwtAtom_def, ha, ↓reduceDIte]

private lemma lcwtAtom_phase_identity (A B a b t : ℝ) :
    ((A / B) * b ^ 2 / 2 : ℝ) + (-(A / B) * t ^ 2 / 2) + (A / B) * (a * (t - b)) ^ 2 / 2 =
      -(A / (2 * B) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2)) := by
  by_cases hB : B = 0 <;> [simp [hB]; (field_simp [hB]; ring)]

/-- Almost-everywhere evaluation formula for the chirped daughter wavelet `ψ^M_{a,b}` when `0 < a`.
-/
theorem coeFn_lcwtAtom (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (lcwtAtom M ψ a b : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
      Complex.exp
        (-(((M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) : ℝ) : ℂ) * Complex.I)) *
        (Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (a * (t - b)) := by
  rw [lcwtAtom_eq_chirpMulLIE M ψ ha b]
  set r : ℝ := M 0 0 / M 0 1; let c : ℂ := Complex.exp (((r * b ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
  let u2 := lpUnitaryDilate a ha (chirpMulLIE r ψ)
  have hmp_sub := (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving
  have hqmp_dil := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
  have hu2 : (u2 : ℝ → ℂ) =ᵐ[volume] fun s : ℝ ↦ (Real.sqrt a : ℂ) *
      (Complex.exp (((r * (a * s) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * (ψ : ℝ → ℂ) (a * s)) := by
    filter_upwards [coeFn_lpUnitaryDilate ha (chirpMulLIE r ψ),
      hqmp_dil.ae_eq_comp (coeFn_chirpMulLIE r ψ)] with s hs1 hs2
    dsimp only [Function.comp_apply, smul_eq_mul] at hs2; rw [hs1, hs2]
  filter_upwards [Lp.coeFn_smul c (chirpMulLIE (-r) (lpTranslate b u2)),
    coeFn_chirpMulLIE (-r) (lpTranslate b u2), coeFn_lpTranslate b u2, hmp_sub.ae_eq_comp hu2]
    with t hsmul hch htr hdil
  dsimp only [Function.comp_apply] at hdil; rw [hsmul, Pi.smul_apply, smul_eq_mul, hch, htr, hdil]
  have hexp : c * Complex.exp (((-r * t ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((r * (a * (t - b)) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) : ℝ) : ℂ) *
        Complex.I)) := by
    dsimp only [c, r]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      lcwtAtom_phase_identity (M 0 0) (M 0 1) a b t, Complex.ofReal_neg, neg_mul]
  linear_combination ((Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (a * (t - b))) * hexp

/-- `L²` norm preservation `‖ψ^M_{a,b}‖ = ‖ψ‖` for `0 < a`. -/
@[simp] theorem norm_lcwtAtom (M : SL(2, ℝ)) (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ‖lcwtAtom M ψ a b‖ = ‖ψ‖ := by
  rw [lcwtAtom_eq_chirpMulLIE M ψ ha b, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
    LinearIsometryEquiv.norm_map, norm_lpTranslate, norm_lpUnitaryDilate,
    LinearIsometryEquiv.norm_map]
@[simp] theorem lcwtAtom_zero (M : SL(2, ℝ)) (a b : ℝ) : lcwtAtom M 0 a b = 0 := by
  by_cases ha : 0 < a <;> simp [lcwtAtom_def, lpUnitaryDilate, lpTranslate, ha]
/-- Additivity of `lcwtAtom M` in the mother wavelet. -/
theorem lcwtAtom_add (M : SL(2, ℝ)) (ψ φ : L2R) (a b : ℝ) :
    lcwtAtom M (ψ + φ) a b = lcwtAtom M ψ a b + lcwtAtom M φ a b := by
  by_cases ha : 0 < a <;> simp [lcwtAtom_def, lpUnitaryDilate, lpTranslate, ha, map_add, smul_add]
/-- Complex-linearity of `lcwtAtom M` in the mother wavelet. -/
theorem lcwtAtom_smul (M : SL(2, ℝ)) (α : ℂ) (ψ : L2R) (a b : ℝ) :
    lcwtAtom M (α • ψ) a b = α • lcwtAtom M ψ a b := by
  by_cases ha : 0 < a
  · simp only [lcwtAtom_eq_chirpMulLIE _ _ ha b, lpUnitaryDilate, lpTranslate, map_smul,
      smul_comm _ α]
  · simp [lcwtAtom_def, ha]

/-- Joint strong `L²` continuity of `(a, b) ↦ lcwtAtom M ψ a b` on `(0, ∞) × ℝ`. -/
theorem continuousOn_lcwtAtom (M : SL(2, ℝ)) (ψ : L2R) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lcwtAtom M ψ p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨a₀, b₀⟩ hp₀; have ha₀ : 0 < a₀ := hp₀.1; refine ContinuousAt.continuousWithinAt ?_
  set r : ℝ := M 0 0 / M 0 1; let g₀ := chirpMulLIE r ψ
  let S : ℝ → L2R := fun b' ↦ if h : b' ≠ 0 then scaleLIE b' h g₀ else 0
  have hS : Tendsto (fun p : ℝ × ℝ ↦ S p.1⁻¹) (𝓝 (a₀, b₀)) (𝓝 (lpUnitaryDilate a₀ ha₀ g₀)) :=
    (tendsto_scaleLIE (inv_ne_zero ha₀.ne') g₀).comp (continuousAt_fst.inv₀ ha₀.ne').tendsto
  have htr : Tendsto (fun p : ℝ × ℝ ↦ lpTranslate p.2 (S p.1⁻¹)) (𝓝 (a₀, b₀))
      (𝓝 (lpTranslate b₀ (lpUnitaryDilate a₀ ha₀ g₀))) := by
    rw [lpTranslate_eq_measureTranslateLp b₀]
    have hshift : Tendsto (fun p : ℝ × ℝ ↦ -(p.2 - b₀)) (𝓝 (a₀, b₀)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ -(p.2 - b₀)) :=
        (continuous_snd.sub continuous_const).neg
      simpa using hc.continuousAt (x := (a₀, b₀)) |>.tendsto
    refine (Measure.tendsto_translateLp_of_tendsto (mu := (volume : Measure ℝ)) (p := 2)
      ENNReal.ofNat_ne_top hshift
      ((Measure.translateLp (volume : Measure ℝ) 2 (-b₀)).continuous.continuousAt.tendsto.comp
        hS)).congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add,
      show -(p.2 - b₀) + -b₀ = -p.2 by ring, ← lpTranslate_eq_measureTranslateLp]
  have hchirp := (chirpMulLIE (-r)).continuous.continuousAt.tendsto.comp htr
  have hscalar : Tendsto
      (fun p : ℝ × ℝ ↦ Complex.exp (((r * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I))
      (𝓝 (a₀, b₀)) (𝓝 (Complex.exp (((r * b₀ ^ 2 / 2 : ℝ) : ℂ) * Complex.I))) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (((r * p.2 ^ 2 / 2 : ℝ) : ℂ) * Complex.I)).continuousAt.tendsto
  rw [ContinuousAt, lcwtAtom_eq_chirpMulLIE M ψ ha₀ b₀]
  refine (hscalar.smul hchirp).congr' ?_
  filter_upwards [IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨ha₀, trivial⟩] with p hp
  have hp_pos : 0 < p.1 := hp.1
  dsimp only [Function.comp_apply, S]
  rw [dite_eq_left_of_eq_true (eq_true (inv_ne_zero hp_pos.ne')), ← lpUnitaryDilate_def,
    lcwtAtom_eq_chirpMulLIE M ψ hp_pos p.2]

/-- Linear canonical wavelet transform `(W^M_ψ f)(a, b) = ⟪ψ^M_{a,b}, f⟫_ℂ`, linear in `f` and
conjugate-linear in `ψ`. -/
def lcwt (M : SL(2, ℝ)) (ψ f : L2R) (a b : ℝ) : ℂ := ⟪lcwtAtom M ψ a b, f⟫_ℂ
theorem lcwt_def (M : SL(2, ℝ)) (ψ f : L2R) (a b : ℝ) :
    lcwt M ψ f a b = ⟪lcwtAtom M ψ a b, f⟫_ℂ := by rfl
@[simp, grind =] theorem lcwt_apply (M : SL(2, ℝ)) (ψ f : L2R) (a b : ℝ) :
    lcwt M ψ f a b = ⟪lcwtAtom M ψ a b, f⟫_ℂ := by rfl
/-- Evaluation of `lcwt` at the zero signal. -/
theorem lcwt_zero_right (M : SL(2, ℝ)) (ψ : L2R) (a b : ℝ) : lcwt M ψ 0 a b = 0 :=
  inner_zero_right _
/-- Evaluation of `lcwt` at the zero mother wavelet. -/
theorem lcwt_zero_left (M : SL(2, ℝ)) (f : L2R) (a b : ℝ) : lcwt M 0 f a b = 0 := by
  rw [lcwt_def, lcwtAtom_zero, inner_zero_left]
/-- Additivity of `lcwt` in the signal `f`. -/
theorem lcwt_add_right (M : SL(2, ℝ)) (ψ f g : L2R) (a b : ℝ) :
    lcwt M ψ (f + g) a b = lcwt M ψ f a b + lcwt M ψ g a b := inner_add_right _ _ _
/-- Complex-linearity of `lcwt` in the signal `f`. -/
theorem lcwt_smul_right (M : SL(2, ℝ)) (ψ : L2R) (α : ℂ) (f : L2R) (a b : ℝ) :
    lcwt M ψ (α • f) a b = α * lcwt M ψ f a b := inner_smul_right _ _ _
/-- Additivity of `lcwt` in the mother wavelet `ψ`. -/
theorem lcwt_add_left (M : SL(2, ℝ)) (ψ φ f : L2R) (a b : ℝ) :
    lcwt M (ψ + φ) f a b = lcwt M ψ f a b + lcwt M φ f a b := by
  rw [lcwt_def, lcwtAtom_add, inner_add_left, ← lcwt_def, ← lcwt_def]
/-- Conjugate-linearity of `lcwt` in the mother wavelet `ψ`. -/
theorem lcwt_smul_left (M : SL(2, ℝ)) (α : ℂ) (ψ f : L2R) (a b : ℝ) :
    lcwt M (α • ψ) f a b = star α * lcwt M ψ f a b := by
  rw [lcwt_def, lcwtAtom_smul, inner_smul_left, starRingEnd_apply, ← lcwt_def]

/-- Explicit time-domain integral formula for `(W^M_ψ f)(a, b)` when `0 < a`. -/
theorem lcwt_eq_integral (M : SL(2, ℝ)) (ψ f : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    lcwt M ψ f a b = ∫ t : ℝ, (f : ℝ → ℂ) t * star (Complex.exp
      (-(((M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) : ℝ) : ℂ) * Complex.I)) *
      (Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (a * (t - b))) := by
  rw [lcwt_def, ← integral_mul_star_eq_inner f (lcwtAtom M ψ a b)]; refine integral_congr_ae ?_
  filter_upwards [coeFn_lcwtAtom M ψ ha b] with t ht; rw [ht]

/-- Equivalence of `lcwt` with the chirped convolution formula for `0 < a`. -/
theorem lcwt_eq_chirp_convolution (M : SL(2, ℝ)) (ψ f : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    lcwt M ψ f a b =
      Complex.exp (-(((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        (((fun t : ℝ ↦ (f : ℝ → ℂ) t *
              Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))
            ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (fun t : ℝ ↦ star ((Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (-(a * t)) *
              Complex.exp (((M 0 0 * (a * t) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)))) b) := by
  rw [MeasureTheory.convolution_mul, ← integral_const_mul, lcwt_eq_integral M ψ f ha b]
  refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  rw [show -(a * (b - t)) = a * (t - b) by ring, show (a * (b - t)) ^ 2 = (a * (t - b)) ^ 2 by ring]
  simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  have hexp :
      Complex.exp (-(((M 0 0 * b ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((M 0 0 * (a * (t - b)) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) : ℝ) : ℂ) *
        Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hreal : -(M 0 0 * b ^ 2 / (2 * M 0 1)) + M 0 0 * t ^ 2 / (2 * M 0 1) +
        -(M 0 0 * (a * (t - b)) ^ 2 / (2 * M 0 1)) =
        M 0 0 / (2 * M 0 1) * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) := by
      by_cases hB : M 0 1 = 0 <;> [simp [hB]; (field_simp [hB]; ring)]
    rw [← neg_mul, ← neg_mul, ← add_mul, ← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      ← Complex.ofReal_add, ← Complex.ofReal_add, hreal]
  linear_combination
    ((f : ℝ → ℂ) t * (Real.sqrt a : ℂ) * (starRingEnd ℂ) ((ψ : ℝ → ℂ) (a * (t - b)))) * hexp.symm

/-- Pointwise Cauchy–Schwarz bound `‖lcwt M ψ f a b‖ ≤ ‖ψ‖ * ‖f‖` for `0 < a`. -/
theorem norm_lcwt_le (M : SL(2, ℝ)) (ψ f : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ‖lcwt M ψ f a b‖ ≤ ‖ψ‖ * ‖f‖ :=
  (norm_inner_le_norm _ _).trans_eq (by rw [norm_lcwtAtom M ψ ha b])
/-- Joint continuity of `(a, b) ↦ lcwt M ψ f a b` on `(0, ∞) × ℝ`. -/
theorem continuousOn_lcwt (M : SL(2, ℝ)) (ψ f : L2R) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  (continuousOn_lcwtAtom M ψ).inner continuousOn_const
/-- `AEStronglyMeasurable` regularity of `p ↦ lcwt M ψ f p.1 p.2` with respect to `lcwtMeasure`. -/
theorem aestronglyMeasurable_lcwt (M : SL(2, ℝ)) (ψ f : L2R) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ lcwt M ψ f p.1 p.2) lcwtMeasure := by
  rw [lcwtMeasure_eq_restrict_volume]
  exact (continuousOn_lcwt M ψ f).aestronglyMeasurable (measurableSet_Ioi.prod .univ)

/-! ### Special cases: classical Fourier wavelet transform and fractional wavelet transform -/

/-- Whenever `M 0 0 = 0`, `lcwtAtom M ψ a b` reduces to `waveletAtom ψ a b`. -/
theorem lcwtAtom_of_entry_zero_zero_eq_zero {M : SL(2, ℝ)} (hA : M 0 0 = 0) (ψ : L2R) (a b : ℝ) :
    lcwtAtom M ψ a b = waveletAtom ψ a b := by
  by_cases ha : 0 < a
  · apply Lp.ext; filter_upwards [coeFn_lcwtAtom M ψ ha b, coeFn_waveletAtom ψ ha b] with t h1 h2
    rw [h1, h2, hA, zero_div, zero_mul, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      one_mul]
  · simp [lcwtAtom_def, waveletAtom_def, ha]
/-- Whenever `M 0 0 = 0`, the LCWT reduces to `⟪waveletAtom ψ a b, f⟫_ℂ`. -/
theorem lcwt_of_entry_zero_zero_eq_zero {M : SL(2, ℝ)} (hA : M 0 0 = 0) (ψ f : L2R) (a b : ℝ) :
    lcwt M ψ f a b = ⟪waveletAtom ψ a b, f⟫_ℂ := by
  rw [lcwt_def, lcwtAtom_of_entry_zero_zero_eq_zero hA]

/-- Standard Fourier quarter-turn matrix `[[0, 1], [-1, 0]] ∈ SL(2, ℝ)`. -/
def fourierSL2Matrix : SL(2, ℝ) :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩
@[simp] theorem fourierSL2Matrix_zero_zero : fourierSL2Matrix 0 0 = 0 := by simp [fourierSL2Matrix]
@[simp] theorem fourierSL2Matrix_zero_one : fourierSL2Matrix 0 1 = 1 := by simp [fourierSL2Matrix]
@[simp] theorem fourierSL2Matrix_one_zero : fourierSL2Matrix 1 0 = -1 := by simp [fourierSL2Matrix]
@[simp] theorem fourierSL2Matrix_one_one : fourierSL2Matrix 1 1 = 0 := by simp [fourierSL2Matrix]
/-- For `fourierSL2Matrix`, `lcwt` coincides with `⟪waveletAtom ψ a b, f⟫_ℂ`. -/
theorem lcwt_fourierSL2Matrix (ψ f : L2R) (a b : ℝ) :
    lcwt fourierSL2Matrix ψ f a b = ⟪waveletAtom ψ a b, f⟫_ℂ :=
  lcwt_of_entry_zero_zero_eq_zero fourierSL2Matrix_zero_zero ψ f a b

/-- Fractional Fourier rotation matrix `[[cos α, sin α], [-sin α, cos α]] ∈ SL(2, ℝ)`. -/
def rotationSL2Matrix (α : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.cos α, Real.sin α], ![-Real.sin α, Real.cos α]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [Real.sin_sq_add_cos_sq α]⟩
@[simp] theorem rotationSL2Matrix_zero_zero (α : ℝ) : rotationSL2Matrix α 0 0 = Real.cos α := by
  simp [rotationSL2Matrix]
@[simp] theorem rotationSL2Matrix_zero_one (α : ℝ) : rotationSL2Matrix α 0 1 = Real.sin α := by
  simp [rotationSL2Matrix]
@[simp] theorem rotationSL2Matrix_one_zero (α : ℝ) : rotationSL2Matrix α 1 0 = -Real.sin α := by
  simp [rotationSL2Matrix]
@[simp] theorem rotationSL2Matrix_one_one (α : ℝ) : rotationSL2Matrix α 1 1 = Real.cos α := by
  simp [rotationSL2Matrix]
/-- For `rotationSL2Matrix α`, `lcwtAtom` reproduces the cotangent-chirped fractional daughter
wavelet for `0 < a`. -/
theorem coeFn_lcwtAtom_rotationSL2Matrix (α : ℝ) (ψ : L2R) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (lcwtAtom (rotationSL2Matrix α) ψ a b : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
      Complex.exp
        (-(((Real.cot α / 2 * ((t ^ 2 - b ^ 2) - (a * (t - b)) ^ 2) : ℝ) : ℂ) * Complex.I)) *
        (Real.sqrt a : ℂ) * (ψ : ℝ → ℂ) (a * (t - b)) := by
  filter_upwards [coeFn_lcwtAtom (rotationSL2Matrix α) ψ ha b] with t ht
  rw [ht, rotationSL2Matrix_zero_zero, rotationSL2Matrix_zero_one, Real.cot_eq_cos_div_sin,
    div_div, mul_comm (Real.sin α) 2]

/-! ### `ε`-concentration and generalized phase-space dispersion -/

section Concentration
variable {α : Type*} [MeasurableSpace α]
/-- `ε`-concentration of `f ∈ L²(μ)` on `E`: `0 ≤ ε < 1` and `(∫_{Eᶜ} ‖f‖² dμ)^{1/2} ≤ ε ‖f‖`. -/
def IsEpsConcentrated (μ : Measure α) (ε : ℝ) (E : Set α) (f : Lp ℂ 2 μ) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ (∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ε * ‖f‖
theorem isEpsConcentrated_def (μ : Measure α) (ε : ℝ) (E : Set α) (f : Lp ℂ 2 μ) :
    IsEpsConcentrated μ ε E f =
      (0 ≤ ε ∧ ε < 1 ∧ (∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ε * ‖f‖) := by rfl
variable {μ : Measure α} {ε : ℝ} {E : Set α} {f : Lp ℂ 2 μ}
@[simp, grind =] theorem isEpsConcentrated_iff : IsEpsConcentrated μ ε E f ↔
    0 ≤ ε ∧ ε < 1 ∧ (∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ε * ‖f‖ := by rfl
/-- Nonnegativity `0 ≤ ε` from `IsEpsConcentrated μ ε E f`. -/
theorem IsEpsConcentrated.eps_nonneg (h : IsEpsConcentrated μ ε E f) : 0 ≤ ε := h.1
/-- Strict upper bound `ε < 1` from `IsEpsConcentrated μ ε E f`. -/
theorem IsEpsConcentrated.eps_lt_one (h : IsEpsConcentrated μ ε E f) : ε < 1 := h.2.1
/-- Complement `L²` bound `(∫_{Eᶜ} ‖f‖² dμ)^{1/2} ≤ ε ‖f‖` from `IsEpsConcentrated μ ε E f`. -/
theorem IsEpsConcentrated.rpow_integral_compl_le (h : IsEpsConcentrated μ ε E f) :
    (∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ε * ‖f‖ := h.2.2
/-- Squared complement-energy characterization of `IsEpsConcentrated`. -/
theorem isEpsConcentrated_iff_integral_compl_le : IsEpsConcentrated μ ε E f ↔
    0 ≤ ε ∧ ε < 1 ∧ ∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ ≤ ε ^ 2 * ‖f‖ ^ 2 := by
  rw [isEpsConcentrated_iff]
  refine and_congr_right fun hε0 ↦ and_congr_right fun _ ↦ ?_
  have hint0 : 0 ≤ ∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  constructor
  · intro hle; have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hint0 _) hle 2
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hint0,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow] at hsq
  · intro hle; have h1 := Real.rpow_le_rpow hint0 hle (by positivity : (0 : ℝ) ≤ 1 / 2)
    have hrhs : (ε ^ 2 * ‖f‖ ^ 2) ^ (1 / 2 : ℝ) = ε * ‖f‖ := by
      rw [← mul_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg hε0 (norm_nonneg f))]
    rwa [hrhs] at h1
/-- Squared complement-energy bound `∫_{Eᶜ} ‖f‖² dμ ≤ ε² ‖f‖²` from `IsEpsConcentrated`. -/
theorem IsEpsConcentrated.integral_compl_le (h : IsEpsConcentrated μ ε E f) :
    ∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ ≤ ε ^ 2 * ‖f‖ ^ 2 :=
  (isEpsConcentrated_iff_integral_compl_le.mp h).2.2
/-- Energy lower bound `(1 - ε²) ‖f‖² ≤ ∫_E ‖f(x)‖² dμ` for arbitrary `E : Set α`. -/
theorem IsEpsConcentrated.one_sub_sq_mul_norm_sq_le_integral (h : IsEpsConcentrated μ ε E f) :
    (1 - ε ^ 2) * ‖f‖ ^ 2 ≤ ∫ x in E, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hmeas_le : μ ≤ μ.restrict E + μ.restrict Eᶜ := Measure.le_iff.mpr fun A hA ↦ by
    calc μ A = μ ((A ∩ E) ∪ (A ∩ Eᶜ)) := by
            rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      _ ≤ μ (A ∩ E) + μ (A ∩ Eᶜ) := measure_union_le _ _
      _ = μ.restrict E A + μ.restrict Eᶜ A := by
            rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
              Set.inter_comm A E, Set.inter_comm A Eᶜ]
  have hg_int := integrable_norm_sq_lp_two f
  have hsplit : ‖f‖ ^ 2 ≤
      (∫ x in E, ‖(f : α → ℂ) x‖ ^ 2 ∂μ) + ∫ x in Eᶜ, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
    rw [← integral_norm_sq_lp_two f, ← integral_add_measure hg_int.integrableOn hg_int.integrableOn]
    exact integral_mono_measure hmeas_le (.of_forall fun _ ↦ sq_nonneg _)
      (Integrable.add_measure hg_int.integrableOn hg_int.integrableOn)
  linarith [h.integral_compl_le]
end Concentration

/-- Extended-nonnegative-real `p`-th order generalized dispersion `ρ_p(F)`. -/
def lcwtEDispersion (p : ℝ) (F : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p) * ‖F z‖ₑ ^ 2 ∂lcwtMeasure) ^
    (1 / p)
theorem lcwtEDispersion_def (p : ℝ) (F : ℝ × ℝ → ℂ) : lcwtEDispersion p F =
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p) * ‖F z‖ₑ ^ 2 ∂lcwtMeasure) ^
      (1 / p) := by rfl
@[simp] theorem lcwtEDispersion_zero_of_pos {p : ℝ} (hp : 0 < p) : lcwtEDispersion p 0 = 0 := by
  rw [lcwtEDispersion_def]
  simp only [Pi.zero_apply, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)
/-- Finite `p`-th order LCWT dispersion predicate. -/
def HasFiniteLCWTDispersion (p : ℝ) (F : ℝ × ℝ → ℂ) : Prop :=
  Integrable (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2) lcwtMeasure
theorem hasFiniteLCWTDispersion_def (p : ℝ) (F : ℝ × ℝ → ℂ) : HasFiniteLCWTDispersion p F =
    Integrable (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2) lcwtMeasure := by
  rfl
@[simp, grind =] theorem hasFiniteLCWTDispersion_iff {p : ℝ} {F : ℝ × ℝ → ℂ} :
    HasFiniteLCWTDispersion p F ↔
      Integrable (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2) lcwtMeasure := by
  rfl
/-- Real-valued `p`-th order generalized dispersion `ρ_p(F)`. -/
def lcwtDispersion (p : ℝ) (F : ℝ × ℝ → ℂ) : ℝ :=
  (∫ z : ℝ × ℝ, Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2 ∂lcwtMeasure) ^ (1 / p)
theorem lcwtDispersion_def (p : ℝ) (F : ℝ × ℝ → ℂ) : lcwtDispersion p F =
    (∫ z : ℝ × ℝ, Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2 ∂lcwtMeasure) ^ (1 / p) := by rfl
@[simp] theorem lcwtDispersion_zero_of_pos {p : ℝ} (hp : 0 < p) : lcwtDispersion p 0 = 0 := by
  rw [lcwtDispersion_def]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, integral_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')
/-- Nonnegativity of `lcwtDispersion p F` for all `p : ℝ`. -/
theorem lcwtDispersion_nonneg (p : ℝ) (F : ℝ × ℝ → ℂ) : 0 ≤ lcwtDispersion p F :=
  Real.rpow_nonneg
    (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p) (sq_nonneg _)) _
/-- Raising `lcwtDispersion p F` to `p ≠ 0` recovers the `p`-th moment integral. -/
theorem lcwtDispersion_rpow_eq_integral {p : ℝ} (hp : p ≠ 0) (F : ℝ × ℝ → ℂ) :
    lcwtDispersion p F ^ p =
      ∫ z : ℝ × ℝ, Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2 ∂lcwtMeasure := by
  rw [lcwtDispersion_def, ← Real.rpow_mul
    (integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p) (sq_nonneg _)),
    one_div_mul_cancel hp, Real.rpow_one]
private lemma enorm_dispersionIntegrand (p : ℝ) (F : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    ‖Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2‖ₑ =
      ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p) * ‖F z‖ₑ ^ 2 := by
  have hw0 : 0 ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p := Real.rpow_nonneg (Real.sqrt_nonneg _) p
  rw [Real.eNorm_of_nonneg (mul_nonneg hw0 (sq_nonneg _)), ENNReal.ofReal_mul hw0,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
/-- For `lcwtMeasure`-measurable `F`, `HasFiniteLCWTDispersion p F` holds iff the weighted `ℝ≥0∞`
integral is strictly less than `⊤`. -/
theorem hasFiniteLCWTDispersion_iff_lintegral_lt_top {p : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : AEStronglyMeasurable F lcwtMeasure) :
    HasFiniteLCWTDispersion p F ↔
      ∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p) * ‖F z‖ₑ ^ 2 ∂lcwtMeasure < ⊤ := by
  have hmeas_w : Measurable (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p) :=
    (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).sqrt).pow_const p
  have hasm : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2) lcwtMeasure :=
    hmeas_w.aestronglyMeasurable.mul (hF.norm.pow 2)
  rw [hasFiniteLCWTDispersion_iff, Integrable, and_iff_right hasm, hasFiniteIntegral_def]
  simp_rw [enorm_dispersionIntegrand]
/-- Bridge `lcwtEDispersion p F = ENNReal.ofReal (lcwtDispersion p F)` when `0 ≤ p` and `F` has
finite `p`-th order dispersion. -/
theorem lcwtEDispersion_eq_ofReal_lcwtDispersion {p : ℝ} (hp : 0 ≤ p) {F : ℝ × ℝ → ℂ}
    (hF : HasFiniteLCWTDispersion p F) :
    lcwtEDispersion p F = ENNReal.ofReal (lcwtDispersion p F) := by
  have hint0 : 0 ≤ ∫ z : ℝ × ℝ, Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p * ‖F z‖ ^ 2 ∂lcwtMeasure :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p) (sq_nonneg _)
  rw [lcwtDispersion_def, ← ENNReal.ofReal_rpow_of_nonneg hint0 (one_div_nonneg.mpr hp),
    ofReal_integral_eq_lintegral_ofReal hF
      (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) p) (sq_nonneg _)),
    lcwtEDispersion_def]
  congr 1; refine lintegral_congr fun z ↦ ?_
  have hw0 : 0 ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p := Real.rpow_nonneg (Real.sqrt_nonneg _) p
  rw [ENNReal.ofReal_mul hw0, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### Non-degenerate intended-domain witnesses -/

/-- Concrete non-degenerate canonical matrix `[[2, 1], [3, 2]] ∈ SL(2, ℝ)`. -/
def canonicalSL2Matrix : SL(2, ℝ) :=
  ⟨Matrix.of ![![2, 1], ![3, 2]], by rw [Matrix.det_fin_two]; norm_num⟩
@[simp] theorem canonicalSL2Matrix_zero_zero : canonicalSL2Matrix 0 0 = 2 := by
  simp [canonicalSL2Matrix]
@[simp] theorem canonicalSL2Matrix_zero_one : canonicalSL2Matrix 0 1 = 1 := by
  simp [canonicalSL2Matrix]
@[simp] theorem canonicalSL2Matrix_one_zero : canonicalSL2Matrix 1 0 = 3 := by
  simp [canonicalSL2Matrix]
@[simp] theorem canonicalSL2Matrix_one_one : canonicalSL2Matrix 1 1 = 2 := by
  simp [canonicalSL2Matrix]
/-- Nondegeneracy `canonicalSL2Matrix 0 1 ≠ 0` of `canonicalSL2Matrix`. -/
theorem canonicalSL2Matrix_zero_one_ne_zero : canonicalSL2Matrix 0 1 ≠ 0 := by simp
private def canonicalTargetSchwartz : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ Complex.ofReal
  (SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num))
private lemma canonicalTargetSchwartz_apply (ξ : ℝ) :
    canonicalTargetSchwartz ξ = (ξ : ℂ) * Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [canonicalTargetSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul,
    SchwartzMap.gaussian_apply]
  congr 2; rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring
private lemma norm_sq_canonicalTargetSchwartz (ξ : ℝ) :
    ‖canonicalTargetSchwartz ξ‖ ^ 2 = ξ ^ 2 * Real.exp (-(ξ ^ 2)) := by
  rw [canonicalTargetSchwartz_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_neg, Complex.norm_exp_ofReal, mul_pow, sq_abs, ← Real.exp_nat_mul]
  congr 2; ring
/-- Explicit Schwartz-class admissible wavelet `(lct1DSchwartzEquiv M).symm (ξ ↦ ξ exp(-ξ²/2))`. -/
def canonicalLCWaveletSchwartz (M : SL(2, ℝ)) : 𝓢(ℝ, ℂ) :=
  (lct1DSchwartzEquiv M).symm canonicalTargetSchwartz
/-- Explicit `L²(ℝ)` admissible wavelet `(canonicalLCWaveletSchwartz M).toLp 2`. -/
def canonicalLCWavelet (M : SL(2, ℝ)) : L2R := (canonicalLCWaveletSchwartz M).toLp 2
theorem canonicalLCWavelet_def (M : SL(2, ℝ)) :
    canonicalLCWavelet M = (canonicalLCWaveletSchwartz M).toLp 2 := by rfl
/-- Applying `lct1DLIE M` to `canonicalLCWavelet M` recovers `ξ ↦ ξ exp(-ξ² / 2)` a.e. -/
theorem coeFn_lct1DLIE_canonicalLCWavelet (M : SL(2, ℝ)) :
    (lct1DLIE M (canonicalLCWavelet M) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (ξ : ℂ) * Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [canonicalLCWavelet_def, lct1DLIE_toLp, canonicalLCWaveletSchwartz,
    ← lct1DSchwartzEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  filter_upwards [canonicalTargetSchwartz.coeFn_toLp 2 volume] with ξ hξ
  rw [hξ, canonicalTargetSchwartz_apply]
private lemma ae_canonicalLCWavelet_integrand (M : SL(2, ℝ)) {ξ : ℝ} (hξ : |ξ| = 1) :
    (fun a : ℝ ↦ ‖(lct1DLIE M (canonicalLCWavelet M) : ℝ → ℂ) (ξ / a)‖ ^ 2 / a) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun a : ℝ ↦
        (1 / 2 : ℝ) * ((|(-2 : ℝ)| * a ^ ((-2 : ℝ) - 1)) * Real.exp (-(a ^ (-2 : ℝ)))) := by
  have hξ_ne : ξ ≠ 0 := by intro h0; rw [h0, abs_zero] at hξ; norm_num at hξ
  have hξ_sq : ξ ^ 2 = 1 := by rw [← sq_abs, hξ, one_pow]
  have hcoe : (lct1DLIE M (canonicalLCWavelet M) : ℝ → ℂ) =ᵐ[volume]
      (canonicalTargetSchwartz : ℝ → ℂ) := by
    rw [canonicalLCWavelet_def, lct1DLIE_toLp, canonicalLCWaveletSchwartz,
      ← lct1DSchwartzEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact canonicalTargetSchwartz.coeFn_toLp 2 volume
  filter_upwards [(quasiMeasurePreserving_div_Ioi hξ_ne).ae_eq_comp hcoe,
    ae_restrict_mem measurableSet_Ioi] with a ha ha_pos
  dsimp only [Function.comp_apply] at ha; have ha0 : 0 < a := mem_Ioi.mp ha_pos
  rw [ha, norm_sq_canonicalTargetSchwartz, show (ξ / a) ^ 2 = a ^ (-2 : ℝ) by
    rw [div_pow, hξ_sq, one_div, ← Real.rpow_natCast a 2, ← Real.rpow_neg ha0.le]; norm_num,
    mul_div_right_comm, show a ^ (-2 : ℝ) / a = a ^ ((-2 : ℝ) - 1) by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one a, ← Real.rpow_add ha0, sub_eq_add_neg],
    show |(-2 : ℝ)| = 2 by norm_num]
  ring
private lemma integral_canonicalLCWavelet_eq_half (M : SL(2, ℝ)) {ξ : ℝ} (hξ : |ξ| = 1) :
    ∫ a in Set.Ioi (0 : ℝ), ‖(lct1DLIE M (canonicalLCWavelet M) : ℝ → ℂ) (ξ / a)‖ ^ 2 / a =
      1 / 2 := by
  rw [integral_congr_ae (ae_canonicalLCWavelet_integrand M hξ), integral_const_mul]
  have hrpow := integral_comp_rpow_Ioi (fun y : ℝ ↦ Real.exp (-y)) (p := -2) (by norm_num)
  simp only [smul_eq_mul] at hrpow; rw [hrpow, integral_exp_neg_Ioi_zero, mul_one]
/-- Exact admissibility constant `lcwtWaveletConst M (canonicalLCWavelet M) = 1 / 2`. -/
theorem lcwtWaveletConst_canonicalLCWavelet (M : SL(2, ℝ)) :
    lcwtWaveletConst M (canonicalLCWavelet M) = 1 / 2 :=
  integral_canonicalLCWavelet_eq_half M (by norm_num)
/-- For every `M : SL(2, ℝ)`, `canonicalLCWavelet M` is an admissible linear canonical wavelet. -/
theorem isAdmissibleLCWavelet_canonicalLCWavelet (M : SL(2, ℝ)) :
    IsAdmissibleLCWavelet M (canonicalLCWavelet M) := by
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
  · refine IntegrableOn.congr_fun_ae ?_ (ae_canonicalLCWavelet_integrand M hξ).symm
    have hbase : Integrable
        (fun a : ℝ ↦ (|(-2 : ℝ)| * a ^ ((-2 : ℝ) - 1)) * Real.exp (-(a ^ (-2 : ℝ))))
        (volume.restrict (Set.Ioi 0)) := by
      simpa only [IntegrableOn, smul_eq_mul] using
        (integrableOn_Ioi_comp_rpow_iff (fun y : ℝ ↦ Real.exp (-y)) (p := -2) (by norm_num)).mpr
          (integrableOn_exp_neg_Ioi 0)
    exact hbase.const_mul (1 / 2 : ℝ)
  · rw [lcwtWaveletConst_canonicalLCWavelet, integral_canonicalLCWavelet_eq_half M hξ]
  · rw [lcwtWaveletConst_canonicalLCWavelet]; norm_num
/-- `canonicalLCWavelet M` belongs to `Lᵖ(ℝ)` for every `p : ℝ≥0∞`. -/
theorem memLp_canonicalLCWavelet (M : SL(2, ℝ)) (p : ℝ≥0∞) :
    MemLp (canonicalLCWavelet M) p volume :=
  ((canonicalLCWaveletSchwartz M).memLp p volume).ae_eq
    ((canonicalLCWaveletSchwartz M).coeFn_toLp 2 volume).symm
/-- `canonicalLCWavelet M` belongs to `L⁴(ℝ)`. -/
theorem memLp_canonicalLCWavelet_four (M : SL(2, ℝ)) : MemLp (canonicalLCWavelet M) 4 volume :=
  memLp_canonicalLCWavelet M 4
/-- `canonicalLCWavelet M` belongs to `L^∞(ℝ)`. -/
theorem memLp_canonicalLCWavelet_top (M : SL(2, ℝ)) : MemLp (canonicalLCWavelet M) ⊤ volume :=
  memLp_canonicalLCWavelet M ⊤
/-- `canonicalLCWavelet M` is nonzero in `L²(ℝ)`. -/
theorem canonicalLCWavelet_ne_zero (M : SL(2, ℝ)) : canonicalLCWavelet M ≠ 0 :=
  (isAdmissibleLCWavelet_canonicalLCWavelet M).ne_zero

end Papers.arxiv_2202_12244

end
