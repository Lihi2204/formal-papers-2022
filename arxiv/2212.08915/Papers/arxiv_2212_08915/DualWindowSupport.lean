module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08915.DualWindow

import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Paley–Wiener Support of the Canonical Dual Window

Formalization of the general Paley–Wiener Fourier support `[-1/α, 1/α]` (`main.tex:312`) for the
canonical dual window of the Cauchy kernel Gabor frame $\mathfrak{G}(g_w; \alpha, \beta)$
($\alpha, \beta > 0$, $\alpha\beta \le 1$, $w \in \mathbb{C} \setminus i\mathbb{R}$) and the
resulting compact dual-window support for the one-sided exponential $e^{-2\pi w\xi}\chi_{>0}(\xi)$
($w > 0$) on the dual lattice $(\beta, \alpha)$, from Yurii Belov, Aleksei Kulikov, and Yurii
Lyubarskii, *Gabor frame operator for the Cauchy kernel* (`arXiv:2212.08915v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- Real-parameter Paley–Wiener support (`Papers.arxiv_2212_08915`):
  `isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel`.
- Complex-parameter reductions & support (`Papers.arxiv_2212_08915`):
  `canonicalDualWindowLp_cauchyKernel_eq_translate`,
  `canonicalDualWindowLp_cauchyKernel_neg_eq_star`,
  `isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel_complex`.
- Fourier duality & one-sided exponential dual support (`Papers.arxiv_2212_08915`):
  `canonicalDualWindowLp_fourierTransform`, `canonicalDualWindowLp_smul`,
  `canonicalDualWindowLp_fourier_cauchyKernelLp_support`, `oneSidedExpHalfline`,
  `oneSidedExpHalfline_def`, `oneSidedExpHalfline_apply`, `memLp_two_oneSidedExpHalfline`,
  `oneSidedExpHalflineLp`, `oneSidedExpHalflineLp_def`, `coeFn_oneSidedExpHalflineLp`,
  `isGaborFrameLp_oneSidedExpHalfline`, `canonicalDualWindowLp_oneSidedExpHalfline_support`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 1, Paley–Wiener support
  $\mathrm{supp}(\hat{\gamma}) \subseteq [-\alpha^{-1}, \alpha^{-1}]$
  and compact dual support of $e^{-2\pi w\xi}\chi_{>0}(\xi)$ (line 312):
  `isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel`,
  `isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel_complex`,
  `canonicalDualWindowLp_fourier_cauchyKernelLp_support`,
  `canonicalDualWindowLp_oneSidedExpHalfline_support`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

/-! ### 1. Paley–Wiener support for real $w > 0$ -/

private lemma fourier_modulateLp (b : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp b g) =
      Gabor.translateLp b (Lp.fourierTransformₗᵢ ℝ ℂ g) := by
  have h1 : Gabor.modulateLp b g = Gabor.timeFreqShiftLp 0 b g := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero]
  have h2 := Gabor.fourierTransform_timeFreqShiftLp 0 b g
  rw [← h1] at h2
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, neg_zero] at h2
  rw [h2, Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]

private lemma isPaleyWienerOn_modulateLp_of_sub {α b : ℝ} (hα : 0 < α)
    (hb : |b| ≤ (2 * α)⁻¹) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : Lp.IsPaleyWienerOn (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹) u) :
    Lp.IsPaleyWienerOn (Set.Icc (-α⁻¹) α⁻¹) (Gabor.modulateLp b u) := by
  rw [Lp.isPaleyWienerOn_iff] at hu ⊢
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) b).quasiMeasurePreserving
  have hF : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp b u)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ u) (ξ - b) := by
    rw [fourier_modulateLp]
    filter_upwards [Gabor.coeFn_translateLp b (Lp.fourierTransformₗᵢ ℝ ℂ u)] with ξ hξ
    rw [hξ, Gabor.translateFun_apply]
  have hb' := abs_le.mp hb
  have htwo : (2 * α)⁻¹ + (2 * α)⁻¹ = α⁻¹ := by field_simp [hα.ne']; ring
  filter_upwards [hF, hqmp.ae hu] with ξ h1 h2 hnot
  change (Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp b u) : ℝ → ℂ) ξ = 0
  rw [h1]
  exact h2 fun hmem ↦ hnot ⟨by linarith [hmem.1, hb'.1], by linarith [hmem.2, hb'.2]⟩

/-- **General Paley–Wiener support (`main.tex:312`)**: for all $\alpha, \beta, w > 0$ with
$\alpha\beta \le 1$, the canonical dual window `canonicalDualWindowLp hf` has Fourier transform
supported in $[-\alpha^{-1}, \alpha^{-1}]$. -/
theorem isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    Lp.IsPaleyWienerOn (Set.Icc (-α⁻¹) α⁻¹)
      (canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ (by simpa using hw.ne'))) := by
  rw [canonicalDualWindowLp_cauchyKernelLp_eq_spectral hα hβ hαβ hw]
  let u : Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm (cauchyDualSymbolLp α β w hα hβ hαβ)
  have hu : Lp.IsPaleyWienerOn (Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹) u := by
    rw [Lp.isPaleyWienerOn_iff]
    change ∀ᵐ ξ ∂volume, ξ ∉ Set.Icc (-(2 * α)⁻¹) (2 * α)⁻¹ →
      (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ) ξ = 0
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _]
    filter_upwards [coeFn_cauchyDualSymbolLp α β w hα hβ hαβ] with ξ hξ hnot
    rw [hξ, cauchyDualSymbol_apply, Set.indicator_of_notMem hnot]
  let cPos : ℂ := -(Complex.I / 2) * Complex.exp ((-Real.pi * w / α : ℝ) : ℂ)
  let cNeg : ℂ := (Complex.I / 2) * Complex.exp ((Real.pi * w / α : ℝ) : ℂ)
  have hsin_eq : sinShiftPosCLM α w u =
      cPos • Gabor.modulateLp (2 * α)⁻¹ u + cNeg • Gabor.modulateLp (-(2 * α)⁻¹) u := Lp.ext (by
    filter_upwards [coeFn_sinShiftPosCLM α w u,
      Lp.coeFn_add (cPos • Gabor.modulateLp (2 * α)⁻¹ u)
        (cNeg • Gabor.modulateLp (-(2 * α)⁻¹) u),
      Lp.coeFn_smul cPos (Gabor.modulateLp (2 * α)⁻¹ u),
      Lp.coeFn_smul cNeg (Gabor.modulateLp (-(2 * α)⁻¹) u),
      Gabor.coeFn_modulateLp (2 * α)⁻¹ u,
      Gabor.coeFn_modulateLp (-(2 * α)⁻¹) u] with t h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      h5, h6, Gabor.modulateFun_apply, Gabor.modulateFun_apply, sinShiftPos_apply]
    let θ : ℂ := ((Real.pi / α : ℝ) : ℂ) * ((t : ℂ) + Complex.I * w)
    have h1' : Complex.exp (θ * Complex.I) = Complex.exp ((-Real.pi * w / α : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((2 * α)⁻¹ : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast
      field_simp [hα.ne']; ring_nf; simp only [Complex.I_sq]; ring
    have h2' : Complex.exp (-(θ * Complex.I)) = Complex.exp ((Real.pi * w / α : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(2 * α)⁻¹ : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast
      field_simp [hα.ne']; ring_nf; simp only [Complex.I_sq]; ring
    change Complex.sin θ * u t = _; rw [Complex.sin, neg_mul, h1', h2']
    dsimp only [cPos, cNeg]; ring)
  rw [hsin_eq]
  have hb_pos : |(2 * α)⁻¹| ≤ (2 * α)⁻¹ := (abs_of_pos (inv_pos.mpr (mul_pos two_pos hα))).le
  exact (((isPaleyWienerOn_modulateLp_of_sub hα hb_pos hu).smul cPos).add
    ((isPaleyWienerOn_modulateLp_of_sub hα (by rw [abs_neg]; exact hb_pos) hu).smul cNeg)).smul _

/-! ### 2. Translation & conjugation reductions for $w \in \mathbb{C} \setminus i\mathbb{R}$ -/

private lemma inner_star_lp (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪star u, star v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x h1 h2
  rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, Pi.star_apply, Pi.star_apply]
  simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma gaborFrameCLM_translateLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β a : ℝ}
    (hf : IsGaborFrameLp g α β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborFrameCLM ((isGaborFrameLp_translateLp_iff a g α β).mpr hf)
        (Gabor.translateLp a f) =
      Gabor.translateLp a (gaborFrameCLM hf f) := by
  have hS_U : HasSum (fun km : ℤ × ℤ ↦ ⟪gaborSystemLp g α β km, f⟫_ℂ •
      Gabor.translateLp a (gaborSystemLp g α β km))
      (Gabor.translateLp a (gaborFrameCLM hf f)) := by
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul] using
      (hasSum_gaborFrameCLM hf f).map
        (Gabor.translateLp a).toLinearIsometry.toContinuousLinearMap
        (Gabor.translateLp a).continuous
  have hterm : ∀ km : ℤ × ℤ,
      ⟪gaborSystemLp (Gabor.translateLp a g) α β km, Gabor.translateLp a f⟫_ℂ •
        gaborSystemLp (Gabor.translateLp a g) α β km =
      ⟪gaborSystemLp g α β km, f⟫_ℂ • Gabor.translateLp a (gaborSystemLp g α β km) := by
    intro ⟨k, m⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * a * ((β * m : ℝ) : ℂ))
    have hζ : ‖ζ‖ = 1 := by
      rw [show ζ = Complex.exp (((2 * Real.pi * a * (β * m) : ℝ) : ℂ) * Complex.I) by
          dsimp only [ζ]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hζ_mul : starRingEnd ℂ ζ * ζ = 1 := by
      rw [Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
    have hUatom : gaborSystemLp (Gabor.translateLp a g) α β (k, m) =
        ζ • Gabor.translateLp a (gaborSystemLp g α β (k, m)) := by
      have hcomm := congrArg (ζ • ·)
        (Gabor.translateLp_modulateLp_comm a (β * m) (Gabor.translateLp (α * k) g))
      rw [smul_smul, ← Complex.exp_add,
        show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((β * m : ℝ) : ℂ) +
          -2 * Real.pi * Complex.I * (a : ℂ) * ((β * m : ℝ) : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul, Gabor.timeFreqShiftLp_apply] at hcomm
      simp only [gaborSystemLp_apply, Gabor.timeFreqShiftLp_apply]
      rw [← Gabor.translateLp_add, add_comm (α * k) a, Gabor.translateLp_add]
      exact hcomm.symm
    rw [hUatom, inner_smul_left, (Gabor.translateLp a).inner_map_map, smul_smul]
    congr 1
    calc (starRingEnd ℂ) ζ * ⟪gaborSystemLp g α β (k, m), f⟫_ℂ * ζ
        = ((starRingEnd ℂ) ζ * ζ) * ⟪gaborSystemLp g α β (k, m), f⟫_ℂ := by ring
      _ = ⟪gaborSystemLp g α β (k, m), f⟫_ℂ := by rw [hζ_mul, one_mul]
  exact (hasSum_gaborFrameCLM ((isGaborFrameLp_translateLp_iff a g α β).mpr hf)
    (Gabor.translateLp a f)).unique (hS_U.congr_fun fun km ↦ hterm km)

private lemma isPaleyWienerOn_translateLp_iff {Ω : Set ℝ} {a : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} :
    Lp.IsPaleyWienerOn Ω (Gabor.translateLp a f) ↔ Lp.IsPaleyWienerOn Ω f := by
  have hF : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp a f)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * (-a : ℝ) * (ξ : ℂ)) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ := by
    have h1 : Gabor.translateLp a f = Gabor.timeFreqShiftLp a 0 f := by
      rw [Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
    have h2 := Gabor.fourierTransform_timeFreqShiftLp a 0 f
    rw [← h1] at h2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero] at h2
    rw [h2]
    filter_upwards [Gabor.coeFn_modulateLp (-a) (Lp.fourierTransformₗᵢ ℝ ℂ f)] with ξ hξ
    rw [hξ, Gabor.modulateFun_apply]
  simp only [Lp.isPaleyWienerOn_iff]
  constructor <;> intro hf <;> filter_upwards [hf, hF] with ξ h1 h2 hnot
  · change (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0
    have hmul : Complex.exp (2 * Real.pi * Complex.I * (-a : ℝ) * (ξ : ℂ)) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0 := h2.symm.trans (h1 hnot)
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero _)
  · change (Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp a f) : ℝ → ℂ) ξ = 0
    rw [h2, show (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0 from h1 hnot, mul_zero]

private lemma gaborFrameCLM_star {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (hf_star : IsGaborFrameLp (star g) α β)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborFrameCLM hf_star (star f) = star (gaborFrameCLM hf f) := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  have hS_J : HasSum (fun km : ℤ × ℤ ↦ star (⟪gaborSystemLp g α β km, f⟫_ℂ •
      gaborSystemLp g α β km)) (star (gaborFrameCLM hf f)) :=
    (hasSum_gaborFrameCLM hf f).map (AddMonoidHom.mk' star star_add) continuous_star
  have hterm : ∀ k m : ℤ, gaborSystemLp (star g) α β (k, m) =
      star (gaborSystemLp g α β (k, -m)) := fun k m ↦ Lp.ext (by
    filter_upwards [Gabor.coeFn_timeFreqShiftLp (α * k) (β * m) (star g),
      Lp.coeFn_star (Gabor.timeFreqShiftLp (α * k) (β * (-m : ℤ)) g),
      (measurePreserving_sub_right volume (α * k)).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_star g),
      Gabor.coeFn_timeFreqShiftLp (α * k) (β * (-m : ℤ)) g] with t h1 h2 h3 h4
    simp only [gaborSystemLp_apply, Gabor.timeFreqShiftFun_apply, Function.comp_apply,
      Pi.star_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, star_mul', Complex.star_def, ← Complex.exp_conj]
    simp only [Int.cast_neg, mul_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    congr 2; push_cast; ring)
  have hterm_full : ∀ pq : ℤ × ℤ,
      (⟪gaborSystemLp (star g) α β (σ pq), star f⟫_ℂ • gaborSystemLp (star g) α β (σ pq)) =
      star (⟪gaborSystemLp g α β pq, f⟫_ℂ • gaborSystemLp g α β pq) := fun ⟨k, m⟩ ↦ by
    change ⟪gaborSystemLp (star g) α β (k, -m), star f⟫_ℂ •
        gaborSystemLp (star g) α β (k, -m) =
      star (⟪gaborSystemLp g α β (k, m), f⟫_ℂ • gaborSystemLp g α β (k, m))
    rw [hterm k (-m), neg_neg, star_smul, inner_star_lp, Complex.star_def]
  exact (hasSum_gaborFrameCLM hf_star (star f)).unique
    (σ.hasSum_iff.mp (hS_J.congr_fun fun pq ↦ hterm_full pq))

private lemma fourier_star (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (star f) : Lp ℂ 2 volume) =
      Lp.conjReflect (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  have hcont1 : Continuous (fun u : Lp ℂ 2 volume ↦
      (Lp.fourierTransformₗᵢ ℝ ℂ (star u) : Lp ℂ 2 volume)) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp continuous_star
  have hcont2 : Continuous (fun u : Lp ℂ 2 volume ↦
      Lp.conjReflect (Lp.fourierTransformₗᵢ ℝ ℂ u)) :=
    Lp.conjReflect.continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer hcont1 hcont2 (funext fun φ ↦ ?_)) f
  dsimp only [Function.comp_apply]
  let h : ℝ → ℂ := fun t ↦ star (φ t)
  have hh_int : Integrable h volume :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp
      (φ.integrable (μ := volume))
  have hh_mem : MemLp h 2 volume := (φ.memLp 2 (μ := volume)).star
  have hc_eq : star (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume φ) = hh_mem.toLp h :=
    Lp.ext (by
      filter_upwards [Lp.coeFn_star (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
        hh_mem.coeFn_toLp] with t h1 h2 h3
      rw [SchwartzMap.toLpCLM_apply]; exact (h1.trans (congrArg star h2)).trans h3.symm)
  have hFh : ∀ ξ : ℝ, 𝓕 h ξ = star (𝓕 (φ : ℝ → ℂ) (-ξ)) := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourier_eq, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change (𝐞 (-inner ℝ t ξ) : ℂ) * (starRingEnd ℂ) (φ t) =
      (starRingEnd ℂ) ((𝐞 (-inner ℝ t (-ξ)) : ℂ) * φ t)
    rw [map_mul, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1; congr 1; simp [map_ofNat]
  apply Lp.ext; rw [hc_eq, SchwartzMap.toLpCLM_apply]
  have hF_sch : Lp.fourierTransformₗᵢ ℝ ℂ (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := by
    change (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 volume) = _
    exact SchwartzMap.toLp_fourier_eq φ
  have hF_h : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hh_mem.toLp h)) : ℝ → ℂ) =ᵐ[volume] 𝓕 h :=
    hh_int.coeFn_fourier_toLp hh_mem
  rw [hF_sch]
  filter_upwards [hF_h,
    Lp.coeFn_conjReflect ((𝓕 φ).toLp 2 volume),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp 2 volume)] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, hFh ξ, h2, h3, SchwartzMap.fourier_coe]

/-- Reduction of the canonical dual window of `cauchyKernelLp w` (`w.re ≠ 0`) to a real
translation of the canonical dual window at real parameter `w.re`. -/
theorem canonicalDualWindowLp_cauchyKernel_eq_translate {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw) =
      Gabor.translateLp (-w.im)
        (canonicalDualWindowLp
          (isGaborFrameLp_cauchyKernelLp (w := (w.re : ℂ)) hα hβ hαβ
            (by simpa using hw))) := by
  have hwre : ((w.re : ℂ)).re ≠ 0 := by simpa using hw
  have htr : cauchyKernelLp w hw =
      Gabor.translateLp (-w.im) (cauchyKernelLp (w.re : ℂ) hwre) := Lp.ext (by
    filter_upwards [coeFn_cauchyKernelLp w hw,
      Gabor.coeFn_translateLp (-w.im) (cauchyKernelLp (w.re : ℂ) hwre),
      (measurePreserving_sub_right volume (-w.im)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_cauchyKernelLp (w.re : ℂ) hwre)] with t h1 h2 h3
    dsimp only [Function.comp_apply] at h3
    rw [h1, h2, Gabor.translateFun_apply, h3, cauchyKernel_apply, cauchyKernel_apply,
      sub_neg_eq_add]
    congr 1; calc (t : ℂ) - Complex.I * w
        = (t : ℂ) - Complex.I * ((w.re : ℂ) + (w.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = ((t + w.im : ℝ) : ℂ) - Complex.I * (w.re : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring)
  have hf_re := isGaborFrameLp_cauchyKernelLp (w := (w.re : ℂ)) hα hβ hαβ hwre
  have hf_tr := (isGaborFrameLp_translateLp_iff (-w.im)
    (cauchyKernelLp (w.re : ℂ) hwre) α β).mpr hf_re
  have heq : canonicalDualWindowLp hf_tr =
      Gabor.translateLp (-w.im) (canonicalDualWindowLp hf_re) := by
    rw [canonicalDualWindowLp_def]; apply (gaborFrameEquiv hf_tr).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, gaborFrameEquiv_apply,
      gaborFrameCLM_translateLp hf_re, ← gaborFrameEquiv_apply, canonicalDualWindowLp_def hf_re,
      ContinuousLinearEquiv.apply_symm_apply]
  convert heq using 2

/-- Conjugation symmetry of the canonical dual window for negative real parameter `-u` (`u > 0`). -/
theorem canonicalDualWindowLp_cauchyKernel_neg_eq_star {α β u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hu : 0 < u) :
    canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := ((-u : ℝ) : ℂ)) hα hβ hαβ
          (by simpa using neg_ne_zero.mpr hu.ne')) =
      star (canonicalDualWindowLp
        (isGaborFrameLp_cauchyKernelLp (w := (u : ℂ)) hα hβ hαβ
          (by simpa using hu.ne'))) := by
  have hu' : (u : ℂ).re ≠ 0 := by simpa using hu.ne'
  have hneg' : ((-u : ℝ) : ℂ).re ≠ 0 := by simpa using neg_ne_zero.mpr hu.ne'
  have hconj : cauchyKernelLp ((-u : ℝ) : ℂ) hneg' = star (cauchyKernelLp (u : ℂ) hu') := Lp.ext (by
    filter_upwards [coeFn_cauchyKernelLp ((-u : ℝ) : ℂ) hneg',
      Lp.coeFn_star (cauchyKernelLp (u : ℂ) hu'),
      coeFn_cauchyKernelLp (u : ℂ) hu'] with t h1 h2 h3
    rw [h1, h2, Pi.star_apply, h3, cauchyKernel_apply, cauchyKernel_apply, Complex.star_def,
      map_inv₀, map_sub, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring)
  have hf_u := isGaborFrameLp_cauchyKernelLp (w := (u : ℂ)) hα hβ hαβ hu'
  have hf_neg' : IsGaborFrameLp (star (cauchyKernelLp (u : ℂ) hu')) α β := by
    have hneg := isGaborFrameLp_cauchyKernelLp hα hβ hαβ hneg'
    rwa [hconj] at hneg
  have hS := gaborFrameCLM_star hf_u hf_neg' (canonicalDualWindowLp hf_u)
  rw [← gaborFrameEquiv_apply hf_u, canonicalDualWindowLp_def hf_u,
    ContinuousLinearEquiv.apply_symm_apply, ← canonicalDualWindowLp_def hf_u] at hS
  have h2 : canonicalDualWindowLp hf_neg' = star (canonicalDualWindowLp hf_u) := by
    rw [canonicalDualWindowLp_def]; apply (gaborFrameEquiv hf_neg').injective
    rw [ContinuousLinearEquiv.apply_symm_apply, gaborFrameEquiv_apply, hS]
  convert h2 using 2

/-- **General Paley–Wiener support for complex $w \in \mathbb{C} \setminus i\mathbb{R}$**:
for all $\alpha, \beta > 0$ with $\alpha\beta \le 1$ and $w \in \mathbb{C}$ with `w.re ≠ 0`,
`canonicalDualWindowLp` has Fourier transform supported in $[-\alpha^{-1}, \alpha^{-1}]$. -/
theorem isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel_complex {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    Lp.IsPaleyWienerOn (Set.Icc (-α⁻¹) α⁻¹)
      (canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw)) := by
  rw [canonicalDualWindowLp_cauchyKernel_eq_translate hα hβ hαβ hw, isPaleyWienerOn_translateLp_iff]
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · let u : ℝ := -w.re
    have hu : 0 < u := neg_pos.mpr hneg
    have hswap : ∀ (x : ℝ) (hx : (x : ℂ).re ≠ 0), x = w.re →
        canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp (w := (x : ℂ)) hα hβ hαβ hx) =
        canonicalDualWindowLp
          (isGaborFrameLp_cauchyKernelLp (w := (w.re : ℂ)) hα hβ hαβ (by simpa using hw)) := by
      rintro x hx rfl; rfl
    have heq : canonicalDualWindowLp
          (isGaborFrameLp_cauchyKernelLp (w := (w.re : ℂ)) hα hβ hαβ (by simpa using hw)) =
        star (canonicalDualWindowLp
          (isGaborFrameLp_cauchyKernelLp (w := (u : ℂ)) hα hβ hαβ
            (by simpa using hu.ne'))) :=
      (hswap (-u) _ (neg_neg w.re)).symm.trans
        (canonicalDualWindowLp_cauchyKernel_neg_eq_star hα hβ hαβ hu)
    rw [heq, Lp.isPaleyWienerOn_iff]
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    have hpw := (Lp.isPaleyWienerOn_iff).mp
      (isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel hα hβ hαβ hu)
    let hf_u := isGaborFrameLp_cauchyKernelLp (w := (u : ℂ)) hα hβ hαβ (by simpa using hu.ne')
    filter_upwards [fourier_star (canonicalDualWindowLp hf_u) ▸
        Lp.coeFn_conjReflect (Lp.fourierTransformₗᵢ ℝ ℂ (canonicalDualWindowLp hf_u)),
      hqmp.ae hpw] with ξ h1 h2 hnot
    change (Lp.fourierTransformₗᵢ ℝ ℂ (star (canonicalDualWindowLp hf_u)) : ℝ → ℂ) ξ = 0
    have hnot_neg : -ξ ∉ Set.Icc (-α⁻¹) α⁻¹ :=
      fun hm ↦ hnot ⟨by linarith [hm.2], by linarith [hm.1]⟩
    rw [h1, show (Lp.fourierTransformₗᵢ ℝ ℂ (canonicalDualWindowLp hf_u) : ℝ → ℂ) (-ξ) = 0 from
      h2 hnot_neg, star_zero]
  · exact isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel hα hβ hαβ hpos

/-! ### 3. Fourier duality and compact dual support for the one-sided exponential -/

private lemma gaborFrameCLM_fourierTransform {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborFrameCLM ((isGaborFrameLp_fourier_iff g α β).mp hf)
        (Lp.fourierTransformₗᵢ ℝ ℂ f) =
      Lp.fourierTransformₗᵢ ℝ ℂ (gaborFrameCLM hf f) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let hfF := (isGaborFrameLp_fourier_iff g α β).mp hf
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun km ↦ (km.2, -km.1), invFun := fun km ↦ (-km.2, km.1),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hS_F : HasSum (fun km : ℤ × ℤ ↦ ⟪gaborSystemLp g α β km, f⟫_ℂ •
      F (gaborSystemLp g α β km)) (F (gaborFrameCLM hf f)) := by
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul] using
      (hasSum_gaborFrameCLM hf f).map F.toLinearIsometry.toContinuousLinearMap F.continuous
  have hterm : ∀ km : ℤ × ℤ,
      ⟪gaborSystemLp (F g) β α (σ km), F f⟫_ℂ • gaborSystemLp (F g) β α (σ km) =
      ⟪gaborSystemLp g α β km, f⟫_ℂ • F (gaborSystemLp g α β km) := fun ⟨k, m⟩ ↦ by
    let u : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α * k) * (β * m))
    have hu_norm : ‖u‖ = 1 := by
      rw [show u = Complex.exp (((2 * Real.pi * (α * k) * (β * m) : ℝ) : ℂ) * Complex.I) by
          dsimp only [u]
          simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
          ring,
        Complex.norm_exp_ofReal_mul_I]
    have hu_mul : starRingEnd ℂ u * u = 1 := by
      rw [Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
    have hmap : F (gaborSystemLp g α β (k, m)) = u • gaborSystemLp (F g) β α (σ (k, m)) := by
      simp only [gaborSystemLp_apply, σ, Equiv.coe_fn_mk, Int.cast_neg, mul_neg,
        Gabor.fourierTransform_timeFreqShiftLp, F]
      push_cast; rfl
    rw [← F.inner_map_map (gaborSystemLp g α β (k, m)) f, hmap, inner_smul_left, smul_smul]
    congr 1
    calc (⟪gaborSystemLp (F g) β α (σ (k, m)), F f⟫_ℂ)
        = 1 * ⟪gaborSystemLp (F g) β α (σ (k, m)), F f⟫_ℂ := (one_mul _).symm
      _ = (starRingEnd ℂ u * u) * ⟪gaborSystemLp (F g) β α (σ (k, m)), F f⟫_ℂ := by
          rw [hu_mul]
      _ = (starRingEnd ℂ u * ⟪gaborSystemLp (F g) β α (σ (k, m)), F f⟫_ℂ) * u := by ring
  exact (hasSum_gaborFrameCLM hfF (F f)).unique (σ.hasSum_iff.mp (hS_F.congr_fun hterm))

/-- **Fourier intertwining of the canonical dual window**: for any `L²` Gabor frame
`hf : IsGaborFrameLp g α β`, the canonical dual window of `Lp.fourierTransformₗᵢ ℝ ℂ g` at
`(β, α)` equals `Lp.fourierTransformₗᵢ ℝ ℂ (canonicalDualWindowLp hf)`. -/
theorem canonicalDualWindowLp_fourierTransform {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) :
    canonicalDualWindowLp ((isGaborFrameLp_fourier_iff g α β).mp hf) =
      Lp.fourierTransformₗᵢ ℝ ℂ (canonicalDualWindowLp hf) := by
  let hfF := (isGaborFrameLp_fourier_iff g α β).mp hf
  rw [canonicalDualWindowLp_def]; apply (gaborFrameEquiv hfF).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, gaborFrameEquiv_apply,
    gaborFrameCLM_fourierTransform hf, ← gaborFrameEquiv_apply, canonicalDualWindowLp_def hf,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Scaling law for `canonicalDualWindowLp`: scaling the window by `c ≠ 0` scales the canonical
dual window by `(starRingEnd ℂ c)⁻¹`. -/
theorem canonicalDualWindowLp_smul {c : ℂ} (hc : c ≠ 0) {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hf : IsGaborFrameLp g α β) :
    canonicalDualWindowLp ((isGaborFrameLp_smul_iff hc g α β).mpr hf) =
      (starRingEnd ℂ c)⁻¹ • canonicalDualWindowLp hf := by
  let hfc := (isGaborFrameLp_smul_iff hc g α β).mpr hf
  have hS : gaborFrameCLM hfc ((starRingEnd ℂ c)⁻¹ • canonicalDualWindowLp hf) = c • g := by
    have hsum : HasSum (fun km : ℤ × ℤ ↦ c • (⟪gaborSystemLp g α β km,
          canonicalDualWindowLp hf⟫_ℂ • gaborSystemLp g α β km))
        (c • gaborFrameCLM hf (canonicalDualWindowLp hf)) :=
      (hasSum_gaborFrameCLM hf (canonicalDualWindowLp hf)).map
        (c • ContinuousLinearMap.id ℂ _) (continuous_const_smul c)
    rw [← gaborFrameEquiv_apply hf, canonicalDualWindowLp_def hf,
      ContinuousLinearEquiv.apply_symm_apply, ← canonicalDualWindowLp_def hf] at hsum
    refine (hasSum_gaborFrameCLM hfc _).unique (hsum.congr_fun fun km ↦ ?_)
    have hsys : gaborSystemLp (c • g) α β km = c • gaborSystemLp g α β km := by
      simp only [gaborSystemLp_apply, map_smul]
    rw [hsys, inner_smul_left, inner_smul_right, smul_smul, smul_smul]
    congr 1
    have hconj : starRingEnd ℂ c ≠ 0 := star_ne_zero.mpr hc
    field_simp [hconj]
  rw [canonicalDualWindowLp_def]; apply (gaborFrameEquiv hfc).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, gaborFrameEquiv_apply, hS]

/-- **Dual window support for the Fourier transform of the Cauchy kernel (`main.tex:312`)**:
for all $\alpha, \beta > 0$ with $\alpha\beta \le 1$ and $w \in \mathbb{C} \setminus i\mathbb{R}$,
the canonical dual window of `Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp w hw)` on lattice
$(\beta, \alpha)$ vanishes almost everywhere outside $[-\alpha^{-1}, \alpha^{-1}]$. -/
theorem canonicalDualWindowLp_fourier_cauchyKernelLp_support {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Set.Icc (-α⁻¹) α⁻¹ →
      (⇑(canonicalDualWindowLp
          ((isGaborFrameLp_fourier_iff (cauchyKernelLp w hw) α β).mp
            (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw))) : ℝ → ℂ) ξ = 0 := by
  rw [canonicalDualWindowLp_fourierTransform (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw)]
  exact (Lp.isPaleyWienerOn_iff).mp
    (isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel_complex hα hβ hαβ hw)

/-- One-sided exponential window $\xi \mapsto e^{-2\pi w \xi} \chi_{(0, \infty)}(\xi)$
(`main.tex:312`). -/
def oneSidedExpHalfline (w : ℝ) (ξ : ℝ) : ℂ :=
  if 0 < ξ then Complex.exp (-2 * Real.pi * w * ξ) else 0

theorem oneSidedExpHalfline_def (w : ℝ) :
    oneSidedExpHalfline w = fun ξ : ℝ ↦
      if 0 < ξ then Complex.exp (-2 * Real.pi * w * ξ) else 0 := by rfl

@[simp, grind =] theorem oneSidedExpHalfline_apply (w : ℝ) (ξ : ℝ) :
    oneSidedExpHalfline w ξ =
      if 0 < ξ then Complex.exp (-2 * Real.pi * w * ξ) else 0 := by rfl

private lemma oneSidedExpHalfline_eq_smul_oneSidedExpPos (w : ℝ) (ξ : ℝ) :
    oneSidedExpHalfline w ξ = (-2 * Real.pi * Complex.I)⁻¹ * oneSidedExpPos w ξ := by
  have hc : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  by_cases hξ : 0 < ξ
  · simp only [oneSidedExpHalfline_apply, oneSidedExpPos_apply, hξ, ↓reduceIte]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · simp only [oneSidedExpHalfline_apply, oneSidedExpPos_apply, hξ, ↓reduceIte, mul_zero]

/-- For `0 < w`, `oneSidedExpHalfline w` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_two_oneSidedExpHalfline {w : ℝ} (hw : 0 < w) :
    MemLp (oneSidedExpHalfline w) 2 (volume : Measure ℝ) := by
  have hsmul : MemLp (fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I)⁻¹ • oneSidedExpPos w ξ) 2 volume :=
    (memLp_two_oneSidedExpPos hw).const_smul (-2 * Real.pi * Complex.I)⁻¹
  exact hsmul.ae_eq (.of_forall fun ξ ↦ by
    rw [smul_eq_mul, ← oneSidedExpHalfline_eq_smul_oneSidedExpPos])

/-- Bundled `L²(ℝ, ℂ)` window `oneSidedExpHalflineLp` for `0 < w`. -/
def oneSidedExpHalflineLp (w : ℝ) (hw : 0 < w) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_oneSidedExpHalfline hw).toLp (oneSidedExpHalfline w)

theorem oneSidedExpHalflineLp_def (w : ℝ) (hw : 0 < w) :
    oneSidedExpHalflineLp w hw =
      (memLp_two_oneSidedExpHalfline hw).toLp (oneSidedExpHalfline w) := by rfl

/-- Almost-everywhere evaluation of `oneSidedExpHalflineLp`. -/
theorem coeFn_oneSidedExpHalflineLp (w : ℝ) (hw : 0 < w) :
    (⇑(oneSidedExpHalflineLp w hw) : ℝ → ℂ) =ᵐ[volume] oneSidedExpHalfline w :=
  (memLp_two_oneSidedExpHalfline hw).coeFn_toLp

private lemma oneSidedExpHalflineLp_eq_smul_fourier {w : ℝ} (hw : 0 < w) :
    oneSidedExpHalflineLp w hw = (-2 * Real.pi * Complex.I)⁻¹ •
      Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (-w : ℂ) (neg_ne_zero.mpr hw.ne')) := by
  apply Lp.ext
  filter_upwards [coeFn_oneSidedExpHalflineLp w hw,
    Lp.coeFn_smul (-2 * Real.pi * Complex.I)⁻¹
      (Lp.fourierTransformₗᵢ ℝ ℂ (cauchyKernelLp (-w : ℂ) (neg_ne_zero.mpr hw.ne'))),
    coeFn_fourier_cauchyKernelLp_neg hw] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, oneSidedExpHalfline_eq_smul_oneSidedExpPos]

/-- For all $\alpha, \beta, w > 0$ with $\alpha\beta \le 1$, the one-sided exponential
$e^{-2\pi w \xi}\chi_{(0, \infty)}(\xi)$ generates a Gabor frame at $(\beta, \alpha)$
(`main.tex:312`). -/
theorem isGaborFrameLp_oneSidedExpHalfline {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    IsGaborFrameLp (oneSidedExpHalflineLp w hw) β α := by
  rw [oneSidedExpHalflineLp_eq_smul_fourier hw]
  have hc : (-2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  exact (isGaborFrameLp_smul_iff hc _ β α).mpr
    ((isGaborFrameLp_fourier_iff _ α β).mp
      (isGaborFrameLp_cauchyKernelLp (w := (-w : ℂ)) hα hβ hαβ
        (by simpa using neg_ne_zero.mpr hw.ne')))

/-- **Compact dual-window support for the one-sided exponential (`main.tex:312`)**:
for all $\alpha, \beta, w > 0$ with $\alpha\beta \le 1$, the canonical dual window of
$e^{-2\pi w \xi} \chi_{(0, \infty)}(\xi)$ on lattice $(\beta, \alpha)$ vanishes almost
everywhere outside $[-\alpha^{-1}, \alpha^{-1}]$. -/
theorem canonicalDualWindowLp_oneSidedExpHalfline_support {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ Set.Icc (-α⁻¹) α⁻¹ →
      (⇑(canonicalDualWindowLp
          (isGaborFrameLp_oneSidedExpHalfline hα hβ hαβ hw)) : ℝ → ℂ) ξ = 0 := by
  let c : ℂ := (-2 * Real.pi * Complex.I)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hw_neg : (-w : ℂ).re ≠ 0 := by simpa using neg_ne_zero.mpr hw.ne'
  let hfF := (isGaborFrameLp_fourier_iff (cauchyKernelLp (-w : ℂ) hw_neg) α β).mp
    (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw_neg)
  have hcanon : canonicalDualWindowLp (isGaborFrameLp_oneSidedExpHalfline hα hβ hαβ hw) =
      (starRingEnd ℂ c)⁻¹ • canonicalDualWindowLp hfF := by
    have heq : canonicalDualWindowLp ((isGaborFrameLp_smul_iff hc _ β α).mpr hfF) =
        (starRingEnd ℂ c)⁻¹ • canonicalDualWindowLp hfF :=
      canonicalDualWindowLp_smul hc hfF
    convert heq using 2
    exact oneSidedExpHalflineLp_eq_smul_fourier hw
  rw [hcanon]
  filter_upwards [Lp.coeFn_smul (starRingEnd ℂ c)⁻¹ (canonicalDualWindowLp hfF),
    canonicalDualWindowLp_fourier_cauchyKernelLp_support hα hβ hαβ hw_neg] with ξ h1 h2 hnot
  rw [h1, Pi.smul_apply, smul_eq_mul, h2 hnot, mul_zero]

end Papers.arxiv_2212_08915
