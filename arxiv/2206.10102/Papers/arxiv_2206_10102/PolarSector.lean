module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Suzanne Boyd and Alexander J. Mitchell,
"The Boundedness Locus and baby Mandelbrot sets for some generalized McMullen maps",
arXiv:2206.10102 (v3), https://arxiv.org/abs/2206.10102, DOI: 10.1142/S0218127423501079.
Original paper copyright (c) 2022-2023 Suzanne Boyd and Alexander J. Mitchell, licensed under CC
BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Polar Coordinate Map and Open/Closed Polar Sectors

This module develops the geometric, topological, and conformal properties of open and closed polar
sectors in $\mathbb{C}$ underlying the polynomial-like domain constructions and parameter-plane
sectors for generalized McMullen maps $R_{n,a,c}(z) = z^n + a / z^n + c$.

## Main declarations

- `Papers.arxiv_2206_10102.polarMap`: polar coordinate map $(r, \theta) \mapsto r e^{i\theta}$.
- `Papers.arxiv_2206_10102.polarSector`, `Papers.arxiv_2206_10102.closedPolarSector`: open and
  closed polar sectors with openness (`isOpen_polarSector`), closure/interior/frontier
  characterizations, Jordan domain structure (`isJordanDomain_polarSector`), and simple
  connectivity (`isSimplyConnected_polarSector`).

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`): polar sector domains
$\mathbf{U}'_{n,a}$, $\mathbf{U}'_{n,k,a}$, $\mathcal{U}'_{n,a}$ and parameter sectors
$\mathbf{W}_{n,c}$, $\mathbf{W}_{n,a,k}$, $\mathcal{W}_{n,a}$ in Equation (1) and Sections 3–5.
-/

public section

namespace Papers.arxiv_2206_10102

open Complex Filter Metric Set Topology
open scoped Interval

/-! ### Polar coordinate map -/

/-- The polar coordinate map sending `(r, θ) : ℝ × ℝ` to `(r : ℂ) * exp (I * θ)`. -/
noncomputable def polarMap (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))

/-- Unfolding identity for `polarMap`. -/
theorem polarMap_def (p : ℝ × ℝ) :
    polarMap p = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by rfl

/-- Evaluation of `polarMap` on an explicit pair `(r, θ)`. -/
theorem polarMap_apply (r θ : ℝ) :
    polarMap (r, θ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by rfl

@[simp, grind =] theorem polarMap_zero_fst (θ : ℝ) : polarMap (0, θ) = 0 := by simp [polarMap_def]

@[simp, grind =] theorem polarMap_zero_snd (r : ℝ) : polarMap (r, 0) = r := by simp [polarMap_def]

@[simp, grind =] theorem norm_polarMap (p : ℝ × ℝ) : ‖polarMap p‖ = |p.1| := by
  rw [polarMap_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_polarMap_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarMap (r, θ)‖ = r := by
  rw [norm_polarMap, abs_of_nonneg hr]

theorem polarMap_ne_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : polarMap (r, θ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_polarMap]; exact abs_ne_zero.mpr hr

@[simp, grind =] theorem re_polarMap (r θ : ℝ) : (polarMap (r, θ)).re = r * Real.cos θ := by
  rw [polarMap_def, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

@[simp, grind =] theorem im_polarMap (r θ : ℝ) : (polarMap (r, θ)).im = r * Real.sin θ := by
  rw [polarMap_def, mul_comm Complex.I, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

theorem polarMap_mul (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarMap (r₁, θ₁) * polarMap (r₂, θ₂) = polarMap (r₁ * r₂, θ₁ + θ₂) := by
  simp only [polarMap_def, Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

theorem polarMap_pow (r θ : ℝ) (n : ℕ) : polarMap (r, θ) ^ n = polarMap (r ^ n, n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, polarMap_mul, pow_succ]
    congr 1; ext; · rfl
    · push_cast; ring

theorem polarMap_inv (r θ : ℝ) : (polarMap (r, θ))⁻¹ = polarMap (r⁻¹, -θ) := by
  simp only [polarMap_def, mul_inv, Complex.ofReal_inv, Complex.ofReal_neg, mul_neg,
    Complex.exp_neg]

/-- For `r > 0`, `polarMap (r, θ)` equals `exp (log r + θ * I)`. -/
theorem polarMap_eq_exp {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    polarMap (r, θ) = Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
  rw [Complex.exp_add, Complex.ofReal_log hr.le, Complex.exp_log (by exact_mod_cast hr.ne'),
    polarMap_def, mul_comm (θ : ℂ) Complex.I]

/-- Principal argument of `polarMap (r, θ)` when `r > 0` and `θ ∈ (-π, π]`. -/
theorem arg_polarMap {r θ : ℝ} (hr : 0 < r) (hθ₁ : -Real.pi < θ) (hθ₂ : θ ≤ Real.pi) :
    (polarMap (r, θ)).arg = θ := by
  rw [polarMap_def, mul_comm Complex.I, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ₁, hθ₂⟩

@[simp, grind =] theorem polarMap_norm_arg (z : ℂ) : polarMap (‖z‖, z.arg) = z := by
  simpa only [polarMap_def, mul_comm Complex.I] using Complex.norm_mul_exp_arg_mul_I z

/-- Smoothness of `polarMap` on `ℝ × ℝ`. -/
theorem contDiff_polarMap {n : WithTop ℕ∞} : ContDiff ℝ n polarMap :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp

/-- Continuity of `polarMap` on `ℝ × ℝ`. -/
theorem continuous_polarMap : Continuous polarMap := (contDiff_polarMap (n := 0)).continuous

/-- `Complex.exp` is injective on any horizontal strip `univ ×ℂ [θ₀, θ₀ + 2π)`. -/
theorem injOn_exp_strip (θ₀ : ℝ) :
    InjOn Complex.exp (univ ×ℂ Ico θ₀ (θ₀ + 2 * Real.pi)) := by
  intro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hre : z₁.re = z₂.re := by simpa [mul_assoc] using congrArg Complex.re hk
  have him : z₁.im = z₂.im + k * (2 * Real.pi) := by simpa [mul_assoc] using congrArg Complex.im hk
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_lt : (k : ℝ) < 1 := by nlinarith [hz₁.2.2, hz₂.2.1]
  have hk_gt : (-1 : ℝ) < k := by nlinarith [hz₁.2.1, hz₂.2.2]
  have hk0 : k = 0 := by
    have hlt : k < 1 := by exact_mod_cast hk_lt
    have hgt : -1 < k := by exact_mod_cast hk_gt
    omega
  exact Complex.ext hre (by simp [him, hk0])

/-- The polar map is injective on `(0, ∞) × [θ₀, θ₀ + 2π)`. -/
theorem injOn_polarMap (θ₀ : ℝ) :
    InjOn polarMap (Ioi 0 ×ˢ Ico θ₀ (θ₀ + 2 * Real.pi)) := by
  rintro ⟨r₁, θ₁⟩ ⟨hr₁, hθ₁⟩ ⟨r₂, θ₂⟩ ⟨hr₂, hθ₂⟩ heq
  simp only [mem_Ioi] at hr₁ hr₂
  rw [polarMap_eq_exp hr₁, polarMap_eq_exp hr₂] at heq
  have hinj := injOn_exp_strip θ₀
    (x₁ := (Real.log r₁ : ℂ) + (θ₁ : ℂ) * Complex.I) ⟨trivial, by simpa using hθ₁⟩
    (x₂ := (Real.log r₂ : ℂ) + (θ₂ : ℂ) * Complex.I) ⟨trivial, by simpa using hθ₂⟩ heq
  exact Prod.ext (Real.log_injOn_pos hr₁ hr₂ (by simpa using congrArg Complex.re hinj))
    (by simpa using congrArg Complex.im hinj)

/-- The polar map is injective on `[r₁, r₂] × [θ₁, θ₂]` whenever `0 < r₁` and `θ₂ - θ₁ < 2π`. -/
theorem injOn_polarMap_Icc {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hθ : θ₂ - θ₁ < 2 * Real.pi) :
    InjOn polarMap (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) := by
  refine (injOn_polarMap θ₁).mono (Set.prod_mono (fun _ hr ↦ hr₁.trans_le hr.1) fun _ hθ' ↦ ?_)
  exact ⟨hθ'.1, by linarith [hθ'.2]⟩

/-! ### Open and closed polar sectors -/

/-- The open polar sector `{r * exp (I * θ) | r ∈ (r₁, r₂), θ ∈ (θ₁, θ₂)}`. -/
noncomputable def polarSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  polarMap '' (Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)

/-- The closed polar sector `{r * exp (I * θ) | r ∈ [r₁, r₂], θ ∈ [θ₁, θ₂]}`. -/
noncomputable def closedPolarSector (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  polarMap '' (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂)

/-- Unfolding identity for `polarSector`. -/
theorem polarSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarSector r₁ r₂ θ₁ θ₂ = polarMap '' (Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂) := by rfl

/-- Unfolding identity for `closedPolarSector`. -/
theorem closedPolarSector_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    closedPolarSector r₁ r₂ θ₁ θ₂ = polarMap '' (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂) := by rfl

@[simp, grind =] theorem mem_polarSector_iff {r₁ r₂ θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ polarSector r₁ r₂ θ₁ θ₂ ↔ ∃ r ∈ Ioo r₁ r₂, ∃ θ ∈ Ioo θ₁ θ₂, polarMap (r, θ) = z :=
  ⟨fun ⟨⟨r, θ⟩, ⟨hr, hθ⟩, h⟩ ↦ ⟨r, hr, θ, hθ, h⟩, fun ⟨r, hr, θ, hθ, h⟩ ↦ ⟨(r, θ), ⟨hr, hθ⟩, h⟩⟩

@[simp, grind =] theorem mem_closedPolarSector_iff {r₁ r₂ θ₁ θ₂ : ℝ} {z : ℂ} :
    z ∈ closedPolarSector r₁ r₂ θ₁ θ₂ ↔ ∃ r ∈ Icc r₁ r₂, ∃ θ ∈ Icc θ₁ θ₂, polarMap (r, θ) = z :=
  ⟨fun ⟨⟨r, θ⟩, ⟨hr, hθ⟩, h⟩ ↦ ⟨r, hr, θ, hθ, h⟩, fun ⟨r, hr, θ, hθ, h⟩ ↦ ⟨(r, θ), ⟨hr, hθ⟩, h⟩⟩

theorem polarMap_mem_polarSector {r₁ r₂ θ₁ θ₂ r θ : ℝ}
    (hr : r ∈ Ioo r₁ r₂) (hθ : θ ∈ Ioo θ₁ θ₂) : polarMap (r, θ) ∈ polarSector r₁ r₂ θ₁ θ₂ :=
  ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩

theorem polarMap_mem_closedPolarSector {r₁ r₂ θ₁ θ₂ r θ : ℝ}
    (hr : r ∈ Icc r₁ r₂) (hθ : θ ∈ Icc θ₁ θ₂) : polarMap (r, θ) ∈ closedPolarSector r₁ r₂ θ₁ θ₂ :=
  ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩

/-- Every open polar sector is contained in the corresponding closed polar sector. -/
theorem polarSector_subset_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} :
    polarSector r₁ r₂ θ₁ θ₂ ⊆ closedPolarSector r₁ r₂ θ₁ θ₂ :=
  image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- An open polar sector with `r₁ < r₂` and `θ₁ < θ₂` is nonempty. -/
theorem nonempty_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr : r₁ < r₂) (hθ : θ₁ < θ₂) :
    (polarSector r₁ r₂ θ₁ θ₂).Nonempty :=
  ((nonempty_Ioo.mpr hr).prod (nonempty_Ioo.mpr hθ)).image polarMap

theorem norm_mem_Ioo_of_mem_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) {z : ℂ}
    (hz : z ∈ polarSector r₁ r₂ θ₁ θ₂) : ‖z‖ ∈ Ioo r₁ r₂ := by
  obtain ⟨r, hr, θ, _, rfl⟩ := mem_polarSector_iff.mp hz
  rwa [norm_polarMap_of_nonneg (hr₁.trans hr.1.le)]

theorem norm_mem_Icc_of_mem_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) {z : ℂ}
    (hz : z ∈ closedPolarSector r₁ r₂ θ₁ θ₂) : ‖z‖ ∈ Icc r₁ r₂ := by
  obtain ⟨r, hr, θ, _, rfl⟩ := mem_closedPolarSector_iff.mp hz
  rwa [norm_polarMap_of_nonneg (hr₁.trans hr.1)]

theorem ne_zero_of_mem_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) {z : ℂ}
    (hz : z ∈ polarSector r₁ r₂ θ₁ θ₂) : z ≠ 0 := by
  have hnorm := norm_mem_Ioo_of_mem_polarSector hr₁ hz
  exact norm_ne_zero_iff.mp (hr₁.trans_lt hnorm.1).ne'

theorem ne_zero_of_mem_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) {z : ℂ}
    (hz : z ∈ closedPolarSector r₁ r₂ θ₁ θ₂) : z ≠ 0 := by
  have hnorm := norm_mem_Icc_of_mem_closedPolarSector hr₁.le hz
  exact norm_ne_zero_iff.mp (hr₁.trans_le hnorm.1).ne'

/-- Principal-argument characterization of `polarSector` when `[θ₁, θ₂] ⊆ [-π, π]`. -/
theorem mem_polarSector_iff_norm_arg {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hθ₁ : -Real.pi ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi) {z : ℂ} :
    z ∈ polarSector r₁ r₂ θ₁ θ₂ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧ θ₁ < z.arg ∧ z.arg < θ₂ := by
  constructor
  · intro hz
    obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_polarSector_iff.mp hz
    have hrpos : 0 < r := hr₁.trans_lt hr.1
    rw [norm_polarMap_of_nonneg hrpos.le,
      arg_polarMap hrpos (hθ₁.trans_lt hθ.1) (hθ.2.le.trans hθ₂)]
    exact ⟨hr.1, hr.2, hθ.1, hθ.2⟩
  · rintro ⟨hn₁, hn₂, ha₁, ha₂⟩
    exact ⟨(‖z‖, z.arg), ⟨⟨hn₁, hn₂⟩, ⟨ha₁, ha₂⟩⟩, polarMap_norm_arg z⟩

/-- Principal-argument characterization of `closedPolarSector` when `(θ₁, θ₂] ⊆ (-π, π]`. -/
theorem mem_closedPolarSector_iff_norm_arg {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hθ₁ : -Real.pi < θ₁) (hθ₂ : θ₂ ≤ Real.pi) {z : ℂ} :
    z ∈ closedPolarSector r₁ r₂ θ₁ θ₂ ↔ r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ θ₁ ≤ z.arg ∧ z.arg ≤ θ₂ := by
  constructor
  · intro hz
    obtain ⟨r, hr, θ, hθ, rfl⟩ := mem_closedPolarSector_iff.mp hz
    have hrpos : 0 < r := hr₁.trans_le hr.1
    rw [norm_polarMap_of_nonneg hrpos.le,
      arg_polarMap hrpos (hθ₁.trans_le hθ.1) (hθ.2.trans hθ₂)]
    exact ⟨hr.1, hr.2, hθ.1, hθ.2⟩
  · rintro ⟨hn₁, hn₂, ha₁, ha₂⟩
    exact ⟨(‖z‖, z.arg), ⟨⟨hn₁, hn₂⟩, ⟨ha₁, ha₂⟩⟩, polarMap_norm_arg z⟩

/-- The logarithmic open rectangle corresponding to `polarSector r₁ r₂ θ₁ θ₂`. -/
noncomputable def logOpenRect (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  Ioo (Real.log r₁) (Real.log r₂) ×ℂ Ioo θ₁ θ₂

/-- Unfolding identity for `logOpenRect`. -/
theorem logOpenRect_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    logOpenRect r₁ r₂ θ₁ θ₂ = Ioo (Real.log r₁) (Real.log r₂) ×ℂ Ioo θ₁ θ₂ := by rfl

/-- Exponential representation of `polarSector` on `logOpenRect`. -/
theorem polarSector_eq_image_exp {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    polarSector r₁ r₂ θ₁ θ₂ = Complex.exp '' logOpenRect r₁ r₂ θ₁ θ₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  ext z
  simp only [mem_polarSector_iff, logOpenRect, mem_image, Complex.mem_reProdIm, mem_Ioo]
  constructor
  · rintro ⟨r, ⟨h₁, h₂⟩, θ, ⟨h₃, h₄⟩, rfl⟩
    have hrpos : 0 < r := hr₁.trans h₁
    refine ⟨(Real.log r : ℂ) + (θ : ℂ) * Complex.I, ?_, (polarMap_eq_exp hrpos θ).symm⟩
    simp [Real.log_lt_log hr₁ h₁, Real.log_lt_log hrpos h₂, h₃, h₄]
  · rintro ⟨w, ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, rfl⟩
    refine ⟨Real.exp w.re, ⟨?_, ?_⟩, w.im, ⟨h₃, h₄⟩, ?_⟩
    · rwa [← Real.log_lt_iff_lt_exp hr₁]
    · rwa [← Real.lt_log_iff_exp_lt hr₂]
    · rw [polarMap_eq_exp (Real.exp_pos w.re), Real.log_exp, Complex.re_add_im]

private lemma isOpen_logOpenRect (r₁ r₂ θ₁ θ₂ : ℝ) : IsOpen (logOpenRect r₁ r₂ θ₁ θ₂) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

private lemma convex_logOpenRect (r₁ r₂ θ₁ θ₂ : ℝ) : Convex ℝ (logOpenRect r₁ r₂ θ₁ θ₂) :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

private lemma isBounded_logOpenRect (r₁ r₂ θ₁ θ₂ : ℝ) :
    Bornology.IsBounded (logOpenRect r₁ r₂ θ₁ θ₂) := by
  refine ((isCompact_Icc (a := Real.log r₁) (b := Real.log r₂)).reProdIm
    (isCompact_Icc (a := θ₁) (b := θ₂))).isBounded.subset fun w hw ↦ ?_
  exact ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩

private lemma closure_logOpenRect {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ : θ₁ < θ₂) :
    closure (logOpenRect r₁ r₂ θ₁ θ₂) =
      Complex.Rectangle ((Real.log r₁ : ℂ) + (θ₁ : ℂ) * Complex.I)
        ((Real.log r₂ : ℂ) + (θ₂ : ℂ) * Complex.I) := by
  have hlog : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  rw [logOpenRect, Complex.closure_reProdIm, closure_Ioo hlog.ne, closure_Ioo hθ.ne,
    Complex.Rectangle]
  simp [uIcc_of_le hlog.le, uIcc_of_le hθ.le]

private lemma injOn_exp_closure_logOpenRect {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    InjOn Complex.exp (closure (logOpenRect r₁ r₂ θ₁ θ₂)) := by
  rw [closure_logOpenRect hr₁ hr hθ₁, Complex.Rectangle]
  refine (injOn_exp_strip θ₁).mono fun w hw ↦ ?_
  simp only [Complex.mem_reProdIm, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    uIcc_of_le hθ₁.le, mem_Icc] at hw
  exact ⟨trivial, hw.2.1, by linarith [hw.2.2]⟩

/-- A closed polar sector is compact. -/
theorem isCompact_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} :
    IsCompact (closedPolarSector r₁ r₂ θ₁ θ₂) :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_polarMap

/-- A closed polar sector is closed. -/
theorem isClosed_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} :
    IsClosed (closedPolarSector r₁ r₂ θ₁ θ₂) :=
  isCompact_closedPolarSector.isClosed

/-- A closed polar sector is bounded. -/
theorem isBounded_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ} :
    Bornology.IsBounded (closedPolarSector r₁ r₂ θ₁ θ₂) :=
  isCompact_closedPolarSector.isBounded

/-- An open polar sector is bounded. -/
theorem isBounded_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} :
    Bornology.IsBounded (polarSector r₁ r₂ θ₁ θ₂) :=
  isBounded_closedPolarSector.subset polarSector_subset_closedPolarSector

/-- An open polar sector with `0 < r₁` and angular span `< 2π` is open in `ℂ`. -/
theorem isOpen_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hθ : θ₂ - θ₁ < 2 * Real.pi) :
    IsOpen (polarSector r₁ r₂ θ₁ θ₂) := by
  by_cases hne : r₁ < r₂ ∧ θ₁ < θ₂
  · rw [polarSector_eq_image_exp hr₁ hne.1]
    exact TauCeti.isOpen_image_of_differentiableOn_of_injOn
      (isOpen_logOpenRect r₁ r₂ θ₁ θ₂) Complex.differentiable_exp.differentiableOn
      ((injOn_exp_closure_logOpenRect hr₁ hne.1 hne.2 hθ).mono subset_closure)
  · have hemp : polarSector r₁ r₂ θ₁ θ₂ = ∅ := by
      rw [polarSector_def, image_eq_empty, prod_eq_empty_iff]
      push Not at hne
      by_cases hr : r₁ < r₂
      · exact Or.inr (Ioo_eq_empty_iff.mpr (not_lt.mpr (hne hr)))
      · exact Or.inl (Ioo_eq_empty_iff.mpr hr)
    rw [hemp]
    exact isOpen_empty

/-- The closure of a nondegenerate open polar sector is the corresponding closed polar sector. -/
theorem closure_polarSector_eq_closedPolarSector {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr : r₁ < r₂) (hθ : θ₁ < θ₂) :
    closure (polarSector r₁ r₂ θ₁ θ₂) = closedPolarSector r₁ r₂ θ₁ θ₂ := by
  have hcl : closure (Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂) = Icc r₁ r₂ ×ˢ Icc θ₁ θ₂ := by
    rw [closure_prod_eq, closure_Ioo hr.ne, closure_Ioo hθ.ne]
  rw [polarSector_def, closedPolarSector_def, ← hcl]
  exact (image_closure_of_isCompact
    (by rw [hcl]; exact isCompact_Icc.prod isCompact_Icc) continuous_polarMap.continuousOn).symm

/-- The frontier of a polar sector with `0 < r₁ < r₂` and `0 < θ₂ - θ₁ < 2π` is the union of its
bottom ray, outer arc, top ray, and inner arc. -/
theorem frontier_polarSector_eq {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    frontier (polarSector r₁ r₂ θ₁ θ₂) =
      (fun r ↦ polarMap (r, θ₁)) '' Icc r₁ r₂ ∪
        (fun θ ↦ polarMap (r₂, θ)) '' Icc θ₁ θ₂ ∪
        (fun r ↦ polarMap (r, θ₂)) '' Icc r₁ r₂ ∪
        (fun θ ↦ polarMap (r₁, θ)) '' Icc θ₁ θ₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hlog : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  let z₁ : ℂ := (Real.log r₁ : ℂ) + (θ₁ : ℂ) * Complex.I
  let z₂ : ℂ := (Real.log r₂ : ℂ) + (θ₂ : ℂ) * Complex.I
  have hcl : closure (logOpenRect r₁ r₂ θ₁ θ₂) = Complex.Rectangle z₁ z₂ :=
    closure_logOpenRect hr₁ hr hθ₁
  have hz₁re : z₁.re = Real.log r₁ := by simp [z₁]
  have hz₂re : z₂.re = Real.log r₂ := by simp [z₂]
  have hz₁im : z₁.im = θ₁ := by simp [z₁]
  have hz₂im : z₂.im = θ₂ := by simp [z₂]
  have hint : interior (Complex.Rectangle z₁ z₂) = logOpenRect r₁ r₂ θ₁ θ₂ := by
    have h := Complex.interior_rectangle (z := z₁) (w := z₂)
      (by rw [hz₁re, hz₂re]; exact hlog.le) (by rw [hz₁im, hz₂im]; exact hθ₁.le)
    simpa [hz₁re, hz₂re, hz₁im, hz₂im, logOpenRect] using h
  have hfrU : frontier (logOpenRect r₁ r₂ θ₁ θ₂) = frontier (Complex.Rectangle z₁ z₂) := by
    rw [frontier, frontier, (isOpen_logOpenRect r₁ r₂ θ₁ θ₂).interior_eq, ← hcl,
      isClosed_closure.closure_eq, hcl, hint]
  have hinj := injOn_exp_closure_logOpenRect hr₁ hr hθ₁ hθ₂
  have hfr_img := TauCeti.image_frontier_eq_frontier_image
    (isOpen_logOpenRect r₁ r₂ θ₁ θ₂) (isBounded_logOpenRect r₁ r₂ θ₁ θ₂)
    Complex.differentiable_exp.differentiableOn (hinj.mono subset_closure)
    Complex.continuous_exp.continuousOn (eqOn_refl _ _)
  rw [polarSector_eq_image_exp hr₁ hr, ← hfr_img, hfrU, Complex.frontier_rectangle]
  have hreI : [[z₁.re, z₂.re]] = Icc (Real.log r₁) (Real.log r₂) := by
    rw [hz₁re, hz₂re, uIcc_of_le hlog.le]
  have himI : [[z₁.im, z₂.im]] = Icc θ₁ θ₂ := by
    rw [hz₁im, hz₂im, uIcc_of_le hθ₁.le]
  rw [hreI, himI, hz₁re, hz₂re, hz₁im, hz₂im]
  ext z
  simp only [mem_image, mem_union, Complex.mem_reProdIm, mem_Icc, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨w, (⟨⟨hl₁, hl₂⟩, him | him⟩ | ⟨hre | hre, ⟨ha₁, ha₂⟩⟩), rfl⟩
    · left; left; left
      refine ⟨Real.exp w.re, ⟨(Real.log_le_iff_le_exp hr₁).mp hl₁,
        (Real.le_log_iff_exp_le hr₂).mp hl₂⟩, ?_⟩
      rw [polarMap_eq_exp (Real.exp_pos w.re), Real.log_exp, ← him, Complex.re_add_im]
    · left; right
      refine ⟨Real.exp w.re, ⟨(Real.log_le_iff_le_exp hr₁).mp hl₁,
        (Real.le_log_iff_exp_le hr₂).mp hl₂⟩, ?_⟩
      rw [polarMap_eq_exp (Real.exp_pos w.re), Real.log_exp, ← him, Complex.re_add_im]
    · right
      refine ⟨w.im, ⟨ha₁, ha₂⟩, ?_⟩
      rw [polarMap_eq_exp hr₁, ← hre, Complex.re_add_im]
    · left; left; right
      refine ⟨w.im, ⟨ha₁, ha₂⟩, ?_⟩
      rw [polarMap_eq_exp hr₂, ← hre, Complex.re_add_im]
  · rintro (((⟨r, ⟨h₁, h₂⟩, rfl⟩ | ⟨θ, ⟨h₁, h₂⟩, rfl⟩) | ⟨r, ⟨h₁, h₂⟩, rfl⟩) |
      ⟨θ, ⟨h₁, h₂⟩, rfl⟩)
    · have hrpos : 0 < r := hr₁.trans_le h₁
      refine ⟨(Real.log r : ℂ) + (θ₁ : ℂ) * Complex.I, Or.inl ⟨?_, Or.inl (by simp)⟩,
        (polarMap_eq_exp hrpos θ₁).symm⟩
      simp [Real.log_le_log hr₁ h₁, Real.log_le_log hrpos h₂]
    · refine ⟨(Real.log r₂ : ℂ) + (θ : ℂ) * Complex.I, Or.inr ⟨Or.inr (by simp), ?_⟩,
        (polarMap_eq_exp hr₂ θ).symm⟩
      simp [h₁, h₂]
    · have hrpos : 0 < r := hr₁.trans_le h₁
      refine ⟨(Real.log r : ℂ) + (θ₂ : ℂ) * Complex.I, Or.inl ⟨?_, Or.inr (by simp)⟩,
        (polarMap_eq_exp hrpos θ₂).symm⟩
      simp [Real.log_le_log hr₁ h₁, Real.log_le_log hrpos h₂]
    · refine ⟨(Real.log r₁ : ℂ) + (θ : ℂ) * Complex.I, Or.inr ⟨Or.inl (by simp), ?_⟩,
        (polarMap_eq_exp hr₁ θ).symm⟩
      simp [h₁, h₂]

/-- The interior of a closed polar sector with `0 < r₁ < r₂` and `0 < θ₂ - θ₁ < 2π` is the
corresponding open polar sector. -/
theorem interior_closedPolarSector_eq_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    interior (closedPolarSector r₁ r₂ θ₁ θ₂) = polarSector r₁ r₂ θ₁ θ₂ := by
  refine subset_antisymm ?_
    (interior_maximal polarSector_subset_closedPolarSector (isOpen_polarSector hr₁ hθ₂))
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, θ, ⟨hθ_lo, hθ_hi⟩, rfl⟩ :=
    mem_closedPolarSector_iff.mp (interior_subset hz)
  have hrpos : 0 < r := hr₁.trans_le hr_lo
  have hr_ne₁ : r ≠ r₁ := by
    intro hreq
    let δ := min (ε / 2) (r₁ / 2)
    have hδ : 0 < δ := by positivity
    have hmem : polarMap (r₁ - δ, θ) ∈ closedPolarSector r₁ r₂ θ₁ θ₂ := by
      apply hball
      rw [Metric.mem_ball, hreq, dist_eq_norm, polarMap_def, polarMap_def, ← sub_mul, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have : |r₁ - δ - r₁| = δ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      linarith [min_le_left (ε / 2) (r₁ / 2)]
    have hnorm := norm_mem_Icc_of_mem_closedPolarSector hr₁.le hmem
    rw [norm_polarMap_of_nonneg (by linarith [min_le_right (ε / 2) (r₁ / 2)])] at hnorm
    linarith [hnorm.1]
  have hr_ne₂ : r ≠ r₂ := by
    intro hreq
    have hmem : polarMap (r₂ + ε / 2, θ) ∈ closedPolarSector r₁ r₂ θ₁ θ₂ := by
      apply hball
      rw [Metric.mem_ball, hreq, dist_eq_norm, polarMap_def, polarMap_def, ← sub_mul, norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    have hnorm := norm_mem_Icc_of_mem_closedPolarSector hr₁.le hmem
    rw [norm_polarMap_of_nonneg (by linarith)] at hnorm
    linarith [hnorm.2]
  have hθ_ne₁ : θ ≠ θ₁ := by
    intro hθeq
    have hcont : ContinuousAt (fun φ : ℝ ↦ polarMap (r, φ)) θ₁ :=
      (continuous_polarMap.comp (continuous_const.prodMk continuous_id)).continuousAt
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let δ := min (η / 2) ((2 * Real.pi - (θ₂ - θ₁)) / 2)
    have hδ : 0 < δ := lt_min (half_pos hη) (by linarith)
    have hmem : polarMap (r, θ₁ - δ) ∈ closedPolarSector r₁ r₂ θ₁ θ₂ := by
      refine hball ?_
      rw [hθeq]
      refine hη_ball ?_
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      linarith [min_le_left (η / 2) ((2 * Real.pi - (θ₂ - θ₁)) / 2)]
    obtain ⟨r', hr', θ', hθ', heq⟩ := mem_closedPolarSector_iff.mp hmem
    have hinj := injOn_polarMap (θ₁ - δ)
      (x₁ := (r', θ')) ⟨hr₁.trans_le hr'.1, ⟨by linarith [hθ'.1],
        by linarith [hθ'.2, min_le_right (η / 2) ((2 * Real.pi - (θ₂ - θ₁)) / 2)]⟩⟩
      (x₂ := (r, θ₁ - δ)) ⟨hrpos, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩ heq
    have : θ' = θ₁ - δ := congrArg Prod.snd hinj
    linarith [hθ'.1]
  have hθ_ne₂ : θ ≠ θ₂ := by
    intro hθeq
    have hcont : ContinuousAt (fun φ : ℝ ↦ polarMap (r, φ)) θ₂ :=
      (continuous_polarMap.comp (continuous_const.prodMk continuous_id)).continuousAt
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let δ := min (η / 2) ((2 * Real.pi - (θ₂ - θ₁)) / 2)
    have hδ : 0 < δ := lt_min (half_pos hη) (by linarith)
    have hmem : polarMap (r, θ₂ + δ) ∈ closedPolarSector r₁ r₂ θ₁ θ₂ := by
      refine hball ?_
      rw [hθeq]
      refine hη_ball ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      linarith [min_le_left (η / 2) ((2 * Real.pi - (θ₂ - θ₁)) / 2)]
    obtain ⟨r', hr', θ', hθ', heq⟩ := mem_closedPolarSector_iff.mp hmem
    have hinj := injOn_polarMap θ₁
      (x₁ := (r', θ')) ⟨hr₁.trans_le hr'.1, ⟨hθ'.1, by linarith [hθ'.2]⟩⟩
      (x₂ := (r, θ₂ + δ)) ⟨hrpos, ⟨by linarith,
        by linarith [min_le_right (η / 2) ((2 * Real.pi - (θ₂ - θ₁)) / 2)]⟩⟩ heq
    have : θ' = θ₂ + δ := congrArg Prod.snd hinj
    linarith [hθ'.2]
  exact polarMap_mem_polarSector
    ⟨lt_of_le_of_ne hr_lo hr_ne₁.symm, lt_of_le_of_ne hr_hi hr_ne₂⟩
    ⟨lt_of_le_of_ne hθ_lo hθ_ne₁.symm, lt_of_le_of_ne hθ_hi hθ_ne₂⟩

/-- The frontier of a closed polar sector agrees with the frontier of its open polar sector. -/
theorem frontier_closedPolarSector_eq_frontier_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    frontier (closedPolarSector r₁ r₂ θ₁ θ₂) = frontier (polarSector r₁ r₂ θ₁ θ₂) := by
  rw [frontier, frontier, isClosed_closedPolarSector.closure_eq,
    interior_closedPolarSector_eq_polarSector hr₁ hr hθ₁ hθ₂,
    closure_polarSector_eq_closedPolarSector hr hθ₁,
    (isOpen_polarSector hr₁ hθ₂).interior_eq]

/-- An open polar sector with `0 < r₁ < r₂` and `0 < θ₂ - θ₁ < 2π` is a Jordan domain in `ℂ`. -/
theorem isJordanDomain_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    TauCeti.IsJordanDomain (polarSector r₁ r₂ θ₁ θ₂) := by
  have hlog : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr
  have hne : (logOpenRect r₁ r₂ θ₁ θ₂).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hlog
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hθ₁
    refine ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_⟩
    rw [logOpenRect, Complex.mem_reProdIm]
    simpa using ⟨hx, hy⟩
  have hJ_rect : TauCeti.IsJordanDomain (logOpenRect r₁ r₂ θ₁ θ₂) :=
    TauCeti.isJordanDomain_of_convex (convex_logOpenRect r₁ r₂ θ₁ θ₂)
      (isOpen_logOpenRect r₁ r₂ θ₁ θ₂) hne (isBounded_logOpenRect r₁ r₂ θ₁ θ₂)
  have hinj := injOn_exp_closure_logOpenRect hr₁ hr hθ₁ hθ₂
  have hfr := TauCeti.image_frontier_eq_frontier_image
    (isOpen_logOpenRect r₁ r₂ θ₁ θ₂) (isBounded_logOpenRect r₁ r₂ θ₁ θ₂)
    Complex.differentiable_exp.differentiableOn (hinj.mono subset_closure)
    Complex.continuous_exp.continuousOn (eqOn_refl _ _)
  refine ⟨isOpen_polarSector hr₁ hθ₂, ?_, isBounded_polarSector, ?_⟩
  · rw [polarSector_eq_image_exp hr₁ hr]
    exact hJ_rect.isConnected.image _ Complex.continuous_exp.continuousOn
  · rw [polarSector_eq_image_exp hr₁ hr, ← hfr]
    exact hJ_rect.isJordanCurve_frontier.image Complex.continuous_exp.continuousOn
      (hinj.mono frontier_subset_closure)

/-- An open polar sector with `0 < r₁ < r₂` and `0 < θ₂ - θ₁ < 2π` is simply connected. -/
theorem isSimplyConnected_polarSector {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hθ₁ : θ₁ < θ₂) (hθ₂ : θ₂ - θ₁ < 2 * Real.pi) :
    IsSimplyConnected (polarSector r₁ r₂ θ₁ θ₂) :=
  (isJordanDomain_polarSector hr₁ hr hθ₁ hθ₂).isSimplyConnected


end Papers.arxiv_2206_10102

end
