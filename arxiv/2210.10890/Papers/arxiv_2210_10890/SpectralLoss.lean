module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinliang Liu, Bo Xu, Shuhao Cao, Lei Zhang,
   "Mitigating spectral bias for the multiscale operator learning", arXiv:2210.10890 (v1),
   https://arxiv.org/abs/2210.10890v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

/-!
# Discrete Fourier Transform, Discrete $H^1$ Seminorm, and Empirical Spectral Losses

This module formalizes the 2D uniform Cartesian grid, normalized discrete Fourier transform (DFT),
discrete $H^1$ seminorm, empirical $L^2$ and $H^1$ loss functionals, and frequency-wise error
metrics from Sections 3.2--3.3 of Xinliang Liu, Bo Xu, Shuhao Cao, and Lei Zhang, *"Mitigating
spectral bias for the multiscale operator learning"* (`arXiv:2210.10890v1`):

1. **2D uniform Cartesian grid and frequency grid (`Section 3.2`)**: `Grid2D n` (`Fin n × Fin n`)
   representing `𝒢² = {(i h, j h) | i, j = 0, ..., n - 1}` with `h = 1 / n` (`gridPoint`), and
   `FreqGrid2D n` with centered integer frequencies `centeredFreq` (`freqCoord`) and squared
   frequency norm `freqSqNorm` (`|ξ|² = ξ₁² + ξ₂²`), matching `ℤ_n² = {-n / 2 + 1, ..., n / 2}²`
   when `n` is even (`image_centeredFreq_eq_Icc`).
2. **Normalized 2D DFT and discrete Parseval identity (`Equation (8)`, `v2_jcp.tex`
   lines 774--782)**: `dft2D` with prefactor `1 / √n` (and `dft2DUnitary` with prefactor `1 / n`),
   2D DFT inversion (`dft2D_inversion`), exact 2D discrete Parseval identities (`sum_norm_sq_dft2D`
   and `sum_norm_sq_dft2DUnitary`), and constant-function Fourier characterization
   (`eq_const_of_dft2D_eq_zero`).
3. **Discrete $H^1$ seminorm and source erratum (`Section 3.2`, `v2_jcp.tex` line 782)**:
   `discreteH1Seminorm` (`‖u‖_h = (∑_ξ |ξ|² ‖ℱ(u)(ξ)‖²)^{1/2}`), proved to satisfy nonnegativity,
   absolute homogeneity, the triangle inequality (`discreteH1Seminorm_add_le`), and constant-field
   kernel characterization (`discreteH1Seminorm_eq_zero_iff_const`), alongside an explicit `n = 4`
   real-valued grid counterexample (`rawPaperDiscreteH1Sq_counterexample`) showing that omitting
   modulus bars (`(ℱ(u)(ξ))²` instead of `‖ℱ(u)(ξ)‖²`) yields `-32 < 0`.
4. **Empirical $L^2$ / $H^1$ losses and frequency error (`Equation (9)`, `v2_jcp.tex` lines 770,
   780, 943--946)**: `gridL2Norm`, `empiricalL2Loss` (`ℒ^L`), `empiricalH1Loss` (`ℒ^H`, invariant
   under positive DFT scaling `empiricalH1Loss_unitary_eq`), and `freqError` (`ℰ(𝒩; ξ)`).

## Source correspondence

- Section 3.2 (`v2_jcp.tex`, line 748): `Grid2D`, `gridPoint`.
- Section 3.2 (`v2_jcp.tex`, line 770): `gridL2Norm`, `empiricalL2Loss`.
- Section 3.2 (`v2_jcp.tex`, lines 774--775): `FreqGrid2D`, `centeredFreq`,
  `freqCoord`, `freqSqNorm`, `image_centeredFreq_eq_Icc`, `dft2D`, `dft2DUnitary`.
- Section 3.2 (`v2_jcp.tex`, lines 780--783):
  `discreteH1SeminormSq`, `discreteH1Seminorm`, `empiricalH1Loss`, `sum_norm_sq_dft2D`.
- Section 3.3 (`v2_jcp.tex`, lines 943--946): `freqError`.

## Formalization Notes

In `v2_jcp.tex` Section 3.2 (line 782), the discrete $H^1$ seminorm is written as
`‖u‖_h := (∑_{ξ ∈ ℤ_n²} |ξ|² (ℱ(u)(ξ))²)^{1/2}` without modulus bars on the complex DFT
coefficient `ℱ(u)(ξ) ∈ ℂ`. For `n = 4` and the real-valued grid function
`u(i / 4, j / 4) = sin(π i / 2)` (`counterexampleGridFn`), `rawPaperDiscreteH1Sq 4 u = -32`
(strictly negative real part), whereas `discreteH1SeminormSq 4 counterexampleGridFn = 32 > 0`.
Also, with the `1 / √n` prefactor of `dft2D` on `𝒢²` (`|𝒢²| = n²`), 2D Parseval's identity
carries an explicit factor of `n` (`sum_norm_sq_dft2D`), while `dft2DUnitary` (`1 / n` prefactor)
is isometric (`sum_norm_sq_dft2DUnitary`) and both yield the identical relative loss
`empiricalH1Loss` (`empiricalH1Loss_unitary_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10890

section GridAndFrequency

/-- Uniform 2D Cartesian grid `𝒢² = {0, ..., n - 1} × {0, ..., n - 1}` of resolution `n × n`. -/
abbrev Grid2D (n : ℕ) : Type :=
  Fin n × Fin n

/-- Unfolding lemma for `Grid2D`. -/
theorem grid2D_def (n : ℕ) : Grid2D n = (Fin n × Fin n) :=
  rfl

/-- The `n × n` grid `𝒢²` has cardinality `n ^ 2`. -/
theorem card_grid2D (n : ℕ) : Fintype.card (Grid2D n) = n ^ 2 := by
  simp [sq]

/-- Physical spatial coordinates `(i h, j h) ∈ [0, 1)²` (`h = 1 / n`) of a grid point `(i, j)`. -/
noncomputable def gridPoint (n : ℕ) (p : Grid2D n) : ℝ × ℝ :=
  ((p.1.val : ℝ) / (n : ℝ), (p.2.val : ℝ) / (n : ℝ))

/-- 2D discrete frequency index set `ℤ_n²` of size `n × n`. -/
abbrev FreqGrid2D (n : ℕ) : Type :=
  Fin n × Fin n

/-- Unfolding lemma for `FreqGrid2D`. -/
theorem freqGrid2D_def (n : ℕ) : FreqGrid2D n = (Fin n × Fin n) :=
  rfl

/-- Centered signed integer frequency coordinate in `{-⌈n/2⌉ + 1, ..., ⌊n/2⌋}` attached to
`k : Fin n`. When `n` is even, the image is `{-n / 2 + 1, ..., n / 2}`. -/
def centeredFreq (n : ℕ) (k : Fin n) : ℤ :=
  if k.val ≤ n / 2 then (k.val : ℤ) else (k.val : ℤ) - (n : ℤ)

/-- Integer frequency pair `ξ = (ξ₁, ξ₂) ∈ ℤ²` attached to `ξ : FreqGrid2D n`. -/
def freqCoord (n : ℕ) (ξ : FreqGrid2D n) : ℤ × ℤ :=
  (centeredFreq n ξ.1, centeredFreq n ξ.2)

/-- Squared Euclidean frequency norm `|ξ|² = ξ₁² + ξ₂²` on `ℤ_n²`. -/
def freqSqNorm (n : ℕ) (ξ : FreqGrid2D n) : ℝ :=
  (centeredFreq n ξ.1 : ℝ) ^ 2 + (centeredFreq n ξ.2 : ℝ) ^ 2

/-- `centeredFreq n k = 0` if and only if `k.val = 0`. -/
@[simp]
theorem centeredFreq_eq_zero_iff (n : ℕ) (k : Fin n) : centeredFreq n k = 0 ↔ k.val = 0 := by
  simp only [centeredFreq]
  split_ifs with h
  · omega
  · have hk : k.val < n := k.isLt
    omega

/-- `centeredFreq n : Fin n → ℤ` is injective for every `n : ℕ`. -/
theorem centeredFreq_injective (n : ℕ) : Function.Injective (centeredFreq n) := by
  intro k₁ k₂ h
  simp only [centeredFreq] at h
  have hk₁ : k₁.val < n := k₁.isLt
  have hk₂ : k₂.val < n := k₂.isLt
  split_ifs at h with h₁ h₂ h₂
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- Modulo `n`, `centeredFreq n k` represents `k.val : ZMod n`. -/
@[simp]
theorem centeredFreq_zmod_eq (n : ℕ) (k : Fin n) :
    (centeredFreq n k : ZMod n) = (k.val : ZMod n) := by
  simp only [centeredFreq]
  split_ifs
  · simp
  · push_cast
    simp

/-- For positive even `n`, the image of `centeredFreq n` is the exact symmetric integer interval
`{-n / 2 + 1, ..., n / 2}` in `v2_jcp.tex` Equation `(8)`. -/
theorem image_centeredFreq_eq_Icc {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Finset.univ.image (centeredFreq n) = Finset.Icc (-((n : ℤ) / 2) + 1) ((n : ℤ) / 2) := by
  obtain ⟨m, hm⟩ := heven
  have hm_pos : 0 < m := by omega
  have hsub : Finset.univ.image (centeredFreq n) ⊆
      Finset.Icc (-((n : ℤ) / 2) + 1) ((n : ℤ) / 2) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    have hk : k.val < n := k.isLt
    simp only [Finset.mem_Icc, centeredFreq]
    split_ifs <;> omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ (centeredFreq_injective n), Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  omega

/-- `freqSqNorm n ξ` is always nonnegative. -/
theorem freqSqNorm_nonneg (n : ℕ) (ξ : FreqGrid2D n) : 0 ≤ freqSqNorm n ξ := by
  unfold freqSqNorm
  positivity

/-- `freqSqNorm n ξ = 0` if and only if `ξ` is the zero frequency `(0, 0)`. -/
@[simp]
theorem freqSqNorm_eq_zero_iff (n : ℕ) (ξ : FreqGrid2D n) :
    freqSqNorm n ξ = 0 ↔ ξ.1.val = 0 ∧ ξ.2.val = 0 := by
  have hsum :
      (centeredFreq n ξ.1 : ℝ) ^ 2 + (centeredFreq n ξ.2 : ℝ) ^ 2 = 0 ↔
        (centeredFreq n ξ.1 : ℝ) ^ 2 = 0 ∧ (centeredFreq n ξ.2 : ℝ) ^ 2 = 0 :=
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)
  change (centeredFreq n ξ.1 : ℝ) ^ 2 + (centeredFreq n ξ.2 : ℝ) ^ 2 = 0 ↔ _
  rw [hsum]
  simp

end GridAndFrequency

section DiscreteFourier2D

/-- Normalized 2D discrete Fourier transform `ℱ(f)(ξ)` with prefactor `1 / √n` on the `n × n`
grid `𝒢²` (`v2_jcp.tex` Equation `(8)`, line 774). -/
noncomputable def dft2D (n : ℕ) (f : Grid2D n → ℂ) (ξ : FreqGrid2D n) : ℂ :=
  ((1 : ℝ) / Real.sqrt n : ℂ) *
    ∑ x : Grid2D n, f x *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
         (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ))

/-- Unitary 2D discrete Fourier transform with prefactor `1 / n` on `𝒢²`. -/
noncomputable def dft2DUnitary (n : ℕ) (f : Grid2D n → ℂ) (ξ : FreqGrid2D n) : ℂ :=
  ((1 : ℝ) / (n : ℝ) : ℂ) *
    ∑ x : Grid2D n, f x *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
         (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ))

/-- `dft2D` is additive in the grid function. -/
theorem dft2D_add (n : ℕ) (f g : Grid2D n → ℂ) (ξ : FreqGrid2D n) :
    dft2D n (fun x ↦ f x + g x) ξ = dft2D n f ξ + dft2D n g ξ := by
  simp only [dft2D, add_mul, Finset.sum_add_distrib, mul_add]

/-- `dft2D` commutes with complex scalar multiplication. -/
theorem dft2D_smul (n : ℕ) (c : ℂ) (f : Grid2D n → ℂ) (ξ : FreqGrid2D n) :
    dft2D n (fun x ↦ c * f x) ξ = c * dft2D n f ξ := by
  simp only [dft2D]
  have hsum :
      (∑ x : Grid2D n, c * f x *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
           (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ))) =
      c * ∑ x : Grid2D n, f x *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
           (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- `dft2D` of the zero function is zero. -/
@[simp]
theorem dft2D_zero (n : ℕ) (ξ : FreqGrid2D n) : dft2D n (fun _ ↦ 0) ξ = 0 := by
  simp [dft2D]

/-- For `0 < n`, `dft2D n f ξ = √n * dft2DUnitary n f ξ`. -/
theorem dft2D_eq_sqrt_mul_dft2DUnitary {n : ℕ} (hn : 0 < n) (f : Grid2D n → ℂ)
    (ξ : FreqGrid2D n) :
    dft2D n f ξ = (Real.sqrt n : ℂ) * dft2DUnitary n f ξ := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hn_cast : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
    rw [sq]
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
  simp only [dft2D, dft2DUnitary]
  push_cast
  rw [← mul_assoc]
  congr 1
  field_simp [hsqrt, hn_cast]
  exact hsq.symm

private def finZModEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun k := (k.val : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma sum_fin_eq_zmod {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (f : Fin n → M) :
    (∑ k : Fin n, f k) = ∑ z : ZMod n, f ((finZModEquiv n).symm z) :=
  ((finZModEquiv n).symm.sum_comp f).symm

private lemma sum_zmod_eq_fin {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (g : ZMod n → M) :
    (∑ z : ZMod n, g z) = ∑ k : Fin n, g (finZModEquiv n k) :=
  ((finZModEquiv n).sum_comp g).symm

private lemma sum_fin_prod_eq_zmod {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (F : ZMod n → ZMod n → M) :
    (∑ k₁ : Fin n, ∑ k₂ : Fin n, F (finZModEquiv n k₁) (finZModEquiv n k₂)) =
      ∑ z₁ : ZMod n, ∑ z₂ : ZMod n, F z₁ z₂ := by
  rw [sum_fin_eq_zmod]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  rw [sum_fin_eq_zmod]
  simp only [Equiv.apply_symm_apply]

private lemma star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : x = ((x.val : ℤ) : ZMod n) := by simp
  rw [hx, ZMod.stdAddChar_coe, ← Complex.exp_conj]
  have hneg : ((-((x.val : ℤ)) : ℤ) : ZMod n) = -((x.val : ℤ) : ZMod n) := by push_cast; rfl
  rw [← hneg, ZMod.stdAddChar_coe]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Int.cast_neg]
  ring

private lemma sum_norm_sq_zmod_dft (n : ℕ) [NeZero n] (Φ : ZMod n → ℂ) :
    ∑ k : ZMod n, ‖ZMod.dft Φ k‖ ^ 2 = (n : ℝ) * ∑ j : ZMod n, ‖Φ j‖ ^ 2 := by
  have hcomplex :
      (∑ k : ZMod n, ZMod.dft Φ k * starRingEnd ℂ (ZMod.dft Φ k)) =
        (n : ℂ) * ∑ j : ZMod n, Φ j * starRingEnd ℂ (Φ j) := by
    have hterm (k : ZMod n) :
        ZMod.dft Φ k * starRingEnd ℂ (ZMod.dft Φ k) =
          ∑ j₁ : ZMod n, ∑ j₂ : ZMod n,
            Φ j₁ * starRingEnd ℂ (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k) := by
      simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, star_stdAddChar]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hexp :
          ZMod.stdAddChar (-(j₁ * k)) * ZMod.stdAddChar (-(-(j₂ * k))) =
            ZMod.stdAddChar ((j₂ - j₁) * k) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        ZMod.stdAddChar (-(j₁ * k)) * Φ j₁ *
            (ZMod.stdAddChar (-(-(j₂ * k))) * starRingEnd ℂ (Φ j₂))
          = Φ j₁ * starRingEnd ℂ (Φ j₂) *
              (ZMod.stdAddChar (-(j₁ * k)) * ZMod.stdAddChar (-(-(j₂ * k)))) := by ring
        _ = Φ j₁ * starRingEnd ℂ (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k) := by rw [hexp]
    simp_rw [hterm]
    have horth (j₁ j₂ : ZMod n) :
        (∑ k : ZMod n, Φ j₁ * starRingEnd ℂ (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k)) =
          if j₂ = j₁ then (n : ℂ) * (Φ j₁ * starRingEnd ℂ (Φ j₁)) else 0 := by
      rw [← Finset.mul_sum]
      by_cases h : j₂ = j₁
      · subst h
        simp [mul_comm]
      · have hne : j₂ - j₁ ≠ 0 := sub_ne_zero.mpr h
        have hzero : ∑ k : ZMod n, ZMod.stdAddChar ((j₂ - j₁) * k) = 0 :=
          AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hne)
        simp [h, hzero]
    calc
      (∑ k : ZMod n, ∑ j₁ : ZMod n, ∑ j₂ : ZMod n,
          Φ j₁ * starRingEnd ℂ (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k))
        = ∑ j₁ : ZMod n, ∑ k : ZMod n, ∑ j₂ : ZMod n,
            Φ j₁ * starRingEnd ℂ (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k) := Finset.sum_comm
      _ = ∑ j₁ : ZMod n, ∑ j₂ : ZMod n, ∑ k : ZMod n,
            Φ j₁ * starRingEnd ℂ (Φ j₂) * ZMod.stdAddChar ((j₂ - j₁) * k) :=
          Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
      _ = (n : ℂ) * ∑ j : ZMod n, Φ j * starRingEnd ℂ (Φ j) := by
          simp_rw [horth]
          simp [Finset.mul_sum]
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hre
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hre
  exact hre

private lemma exp_2d_eq_stdAddChar {n : ℕ} [NeZero n] (x₁ x₂ : Fin n) (ξ₁ ξ₂ : Fin n) :
    Complex.exp (-2 * Real.pi * Complex.I *
      ((x₁.val : ℂ) * (centeredFreq n ξ₁ : ℂ) +
       (x₂.val : ℂ) * (centeredFreq n ξ₂ : ℂ)) / (n : ℂ)) =
    ZMod.stdAddChar (-(finZModEquiv n x₁ * finZModEquiv n ξ₁)) *
      ZMod.stdAddChar (-(finZModEquiv n x₂ * finZModEquiv n ξ₂)) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsplit :
      -2 * Real.pi * Complex.I *
        ((x₁.val : ℂ) * (centeredFreq n ξ₁ : ℂ) +
         (x₂.val : ℂ) * (centeredFreq n ξ₂ : ℂ)) / (n : ℂ) =
      (2 * Real.pi * Complex.I * ((-((x₁.val : ℤ) * centeredFreq n ξ₁) : ℤ) : ℂ) / (n : ℂ)) +
      (2 * Real.pi * Complex.I * ((-((x₂.val : ℤ) * centeredFreq n ξ₂) : ℤ) : ℂ) / (n : ℂ)) := by
    push_cast
    field_simp [hn]
    ring
  rw [hsplit, Complex.exp_add, ← ZMod.stdAddChar_coe, ← ZMod.stdAddChar_coe]
  congr 2
  · push_cast
    rw [centeredFreq_zmod_eq]
    rfl
  · push_cast
    rw [centeredFreq_zmod_eq]
    rfl

private lemma dft2D_eq_zmod_dft {n : ℕ} [NeZero n] (f : Grid2D n → ℂ) (ξ : FreqGrid2D n) :
    dft2D n f ξ =
      ((1 : ℝ) / Real.sqrt n : ℂ) *
        ZMod.dft (fun z₁ ↦ ZMod.dft (fun z₂ ↦ f ((finZModEquiv n).symm z₁,
          (finZModEquiv n).symm z₂)) (finZModEquiv n ξ.2)) (finZModEquiv n ξ.1) := by
  simp only [dft2D]
  congr 1
  rw [Fintype.sum_prod_type]
  refine (sum_fin_eq_zmod _).trans ?_
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
  refine (sum_fin_eq_zmod _).trans ?_
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [exp_2d_eq_stdAddChar]
  simp only [Equiv.apply_symm_apply]
  ring

private lemma sum_norm_sq_dft2D_aux (n : ℕ) [NeZero n] (f : Grid2D n → ℂ) :
    ∑ ξ : FreqGrid2D n, ‖dft2D n f ξ‖ ^ 2 = (n : ℝ) * ∑ x : Grid2D n, ‖f x‖ ^ 2 := by
  let g : ZMod n → ZMod n → ℂ :=
    fun z₁ z₂ ↦ f ((finZModEquiv n).symm z₁, (finZModEquiv n).symm z₂)
  have h1 :
      (∑ ξ : FreqGrid2D n, ‖dft2D n f ξ‖ ^ 2) =
        ((1 : ℝ) / (n : ℝ)) *
          ∑ z₁ : ZMod n, ∑ z₂ : ZMod n, ‖ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) z₂) z₁‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hcoeff : ‖((1 : ℝ) / Real.sqrt n : ℂ)‖ ^ 2 = (1 : ℝ) / (n : ℝ) := by
      rw [Complex.ofReal_one, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have houter :
        (∑ k₁ : Fin n, ∑ k₂ : Fin n, ‖dft2D n f (k₁, k₂)‖ ^ 2) =
          ((1 : ℝ) / (n : ℝ)) *
            ∑ k₁ : Fin n, ∑ k₂ : Fin n,
              ‖ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) (finZModEquiv n k₂))
                (finZModEquiv n k₁)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [dft2D_eq_zmod_dft, norm_mul, mul_pow, hcoeff]
    rw [houter]
    congr 1
    exact sum_fin_prod_eq_zmod (fun z₁ z₂ ↦ ‖ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) z₂) z₁‖ ^ 2)
  rw [h1]
  have h2 :
      (∑ z₁ : ZMod n, ∑ z₂ : ZMod n, ‖ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) z₂) z₁‖ ^ 2) =
        (n : ℝ) ^ 2 * ∑ z₁ : ZMod n, ∑ z₂ : ZMod n, ‖g z₁ z₂‖ ^ 2 := by
    calc
      (∑ z₁ : ZMod n, ∑ z₂ : ZMod n, ‖ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) z₂) z₁‖ ^ 2)
        = ∑ z₂ : ZMod n, ∑ z₁ : ZMod n, ‖ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) z₂) z₁‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ z₂ : ZMod n, (n : ℝ) * ∑ w₁ : ZMod n, ‖ZMod.dft (g w₁) z₂‖ ^ 2 := by
          refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
          exact sum_norm_sq_zmod_dft n (fun w₁ ↦ ZMod.dft (g w₁) z₂)
      _ = (n : ℝ) * ∑ z₂ : ZMod n, ∑ w₁ : ZMod n, ‖ZMod.dft (g w₁) z₂‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (n : ℝ) * ∑ w₁ : ZMod n, ∑ z₂ : ZMod n, ‖ZMod.dft (g w₁) z₂‖ ^ 2 := by
          congr 1
          exact Finset.sum_comm
      _ = (n : ℝ) * ∑ w₁ : ZMod n, (n : ℝ) * ∑ z₂ : ZMod n, ‖g w₁ z₂‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
          exact sum_norm_sq_zmod_dft n (g w₁)
      _ = (n : ℝ) ^ 2 * ∑ z₁ : ZMod n, ∑ z₂ : ZMod n, ‖g z₁ z₂‖ ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  rw [h2]
  have hgrid :
      (∑ z₁ : ZMod n, ∑ z₂ : ZMod n, ‖g z₁ z₂‖ ^ 2) = ∑ x : Grid2D n, ‖f x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h := sum_fin_prod_eq_zmod (fun z₁ z₂ ↦ ‖g z₁ z₂‖ ^ 2)
    simpa only [g, Equiv.symm_apply_apply] using h.symm
  rw [hgrid]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn_ne]

/-- **2D discrete Parseval / Plancherel identity for `dft2D` (`1 / √n` prefactor)**:
`∑_{ξ ∈ ℤ_n²} ‖ℱ(f)(ξ)‖² = n ∑_{x ∈ 𝒢²} ‖f(x)‖²` for every `n > 0`. -/
theorem sum_norm_sq_dft2D {n : ℕ} (hn : 0 < n) (f : Grid2D n → ℂ) :
    ∑ ξ : FreqGrid2D n, ‖dft2D n f ξ‖ ^ 2 = (n : ℝ) * ∑ x : Grid2D n, ‖f x‖ ^ 2 :=
  @sum_norm_sq_dft2D_aux n ⟨hn.ne'⟩ f

/-- **2D discrete Parseval / Plancherel identity for `dft2DUnitary` (`1 / n` prefactor)**:
`∑_{ξ ∈ ℤ_n²} ‖ℱ_unitary(f)(ξ)‖² = ∑_{x ∈ 𝒢²} ‖f(x)‖²` for every `n > 0`. -/
theorem sum_norm_sq_dft2DUnitary {n : ℕ} (hn : 0 < n) (f : Grid2D n → ℂ) :
    ∑ ξ : FreqGrid2D n, ‖dft2DUnitary n f ξ‖ ^ 2 = ∑ x : Grid2D n, ‖f x‖ ^ 2 := by
  have h := sum_norm_sq_dft2D hn f
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hsum :
      (∑ ξ : FreqGrid2D n, ‖dft2D n f ξ‖ ^ 2) =
        (n : ℝ) * ∑ ξ : FreqGrid2D n, ‖dft2DUnitary n f ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [dft2D_eq_sqrt_mul_dft2DUnitary hn, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt]
  rw [hsum] at h
  exact mul_left_cancel₀ hn_pos.ne' h

/-- Every nonzero frequency mode of a constant function vanishes under `dft2D`. -/
theorem dft2D_eq_zero_of_const {n : ℕ} (f : Grid2D n → ℂ)
    (hconst : ∀ x y : Grid2D n, f x = f y) {ξ : FreqGrid2D n}
    (hξ : ξ.1.val ≠ 0 ∨ ξ.2.val ≠ 0) :
    dft2D n f ξ = 0 := by
  by_cases hn : n = 0
  · subst hn
    exact Fin.elim0 ξ.1
  · let _ : NeZero n := ⟨hn⟩
    rw [dft2D_eq_zmod_dft]
    rcases hξ with hξ₁ | hξ₂
    · have hk₁ : finZModEquiv n ξ.1 ≠ 0 := by
        intro h0
        have hsymm : (finZModEquiv n).symm (finZModEquiv n ξ.1) = (finZModEquiv n).symm 0 :=
          congrArg (finZModEquiv n).symm h0
        rw [Equiv.symm_apply_apply] at hsymm
        have hval : ξ.1.val = ((finZModEquiv n).symm 0).val := congrArg Fin.val hsymm
        exact hξ₁ (by simpa [finZModEquiv] using hval)
      have hinner_const :
          ∀ z₁ : ZMod n,
            ZMod.dft (fun z₂ ↦ f ((finZModEquiv n).symm z₁, (finZModEquiv n).symm z₂))
              (finZModEquiv n ξ.2) =
            ZMod.dft (fun z₂ ↦ f ((finZModEquiv n).symm 0, (finZModEquiv n).symm z₂))
              (finZModEquiv n ξ.2) := by
        intro z₁
        refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
        dsimp only
        rw [smul_eq_mul, smul_eq_mul, hconst _ ((finZModEquiv n).symm 0, (finZModEquiv n).symm z₂)]
      simp_rw [hinner_const, ZMod.dft_apply, smul_eq_mul]
      rw [← Finset.sum_mul]
      have hsum0 : ∑ j : ZMod n, ZMod.stdAddChar (-(j * finZModEquiv n ξ.1)) = 0 := by
        have hprim := ZMod.isPrimitive_stdAddChar n (neg_ne_zero.mpr hk₁)
        have heq :
            (fun j : ZMod n ↦ ZMod.stdAddChar (-(j * finZModEquiv n ξ.1))) =
              fun j : ZMod n ↦ ZMod.stdAddChar ((-finZModEquiv n ξ.1) * j) := by
          ext j; congr 1; ring
        rw [heq]
        exact AddChar.sum_eq_zero_of_ne_one hprim
      rw [hsum0, zero_mul, mul_zero]
    · have hk₂ : finZModEquiv n ξ.2 ≠ 0 := by
        intro h0
        have hsymm : (finZModEquiv n).symm (finZModEquiv n ξ.2) = (finZModEquiv n).symm 0 :=
          congrArg (finZModEquiv n).symm h0
        rw [Equiv.symm_apply_apply] at hsymm
        have hval : ξ.2.val = ((finZModEquiv n).symm 0).val := congrArg Fin.val hsymm
        exact hξ₂ (by simpa [finZModEquiv] using hval)
      have hinner0 (z₁ : ZMod n) :
          ZMod.dft (fun z₂ ↦ f ((finZModEquiv n).symm z₁, (finZModEquiv n).symm z₂))
            (finZModEquiv n ξ.2) = 0 := by
        rw [ZMod.dft_apply]
        have hconst' :
            (∑ j : ZMod n, ZMod.stdAddChar (-(j * finZModEquiv n ξ.2)) •
              f ((finZModEquiv n).symm z₁, (finZModEquiv n).symm j)) =
            (∑ j : ZMod n, ZMod.stdAddChar (-(j * finZModEquiv n ξ.2))) *
              f ((finZModEquiv n).symm z₁, (finZModEquiv n).symm 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_eq_mul, hconst _ ((finZModEquiv n).symm z₁, (finZModEquiv n).symm 0)]
        rw [hconst']
        have hsum0 : ∑ j : ZMod n, ZMod.stdAddChar (-(j * finZModEquiv n ξ.2)) = 0 := by
          have hprim := ZMod.isPrimitive_stdAddChar n (neg_ne_zero.mpr hk₂)
          have heq :
              (fun j : ZMod n ↦ ZMod.stdAddChar (-(j * finZModEquiv n ξ.2))) =
                fun j : ZMod n ↦ ZMod.stdAddChar ((-finZModEquiv n ξ.2) * j) := by
            ext j; congr 1; ring
          rw [heq]
          exact AddChar.sum_eq_zero_of_ne_one hprim
        rw [hsum0, zero_mul]
      have hdft0 :
          ZMod.dft (fun z₁ ↦ ZMod.dft (fun z₂ ↦ f ((finZModEquiv n).symm z₁,
            (finZModEquiv n).symm z₂)) (finZModEquiv n ξ.2)) (finZModEquiv n ξ.1) = 0 := by
        simp [ZMod.dft_apply, hinner0]
      rw [hdft0, mul_zero]

private lemma dft2D_inversion_aux (n : ℕ) [NeZero n] (f : Grid2D n → ℂ) (x : Grid2D n) :
    f x = ((Real.sqrt n / (n : ℝ) ^ 2 : ℝ) : ℂ) *
      ∑ ξ : FreqGrid2D n, dft2D n f ξ *
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
           (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ)) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let g : ZMod n → ZMod n → ℂ :=
    fun z₁ z₂ ↦ f ((finZModEquiv n).symm z₁, (finZModEquiv n).symm z₂)
  have h1d (Φ : ZMod n → ℂ) (w : ZMod n) :
      (∑ k : ZMod n, ZMod.dft Φ k * ZMod.stdAddChar (w * k)) = (n : ℂ) * Φ w := by
    have h := congrFun (ZMod.dft_dft Φ) (-w)
    rw [ZMod.dft_apply] at h
    simpa [mul_comm, nsmul_eq_mul] using h
  have hexp (ξ : FreqGrid2D n) :
      Complex.exp (2 * Real.pi * Complex.I *
        ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
         (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ)) =
      ZMod.stdAddChar (finZModEquiv n x.1 * finZModEquiv n ξ.1) *
        ZMod.stdAddChar (finZModEquiv n x.2 * finZModEquiv n ξ.2) := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hsplit :
        2 * Real.pi * Complex.I *
          ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
           (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ) =
        (2 * Real.pi * Complex.I * (((x.1.val : ℤ) * centeredFreq n ξ.1 : ℤ) : ℂ) / (n : ℂ)) +
        (2 * Real.pi * Complex.I * (((x.2.val : ℤ) * centeredFreq n ξ.2 : ℤ) : ℂ) / (n : ℂ)) := by
      push_cast
      field_simp [hn_ne]
    rw [hsplit, Complex.exp_add, ← ZMod.stdAddChar_coe, ← ZMod.stdAddChar_coe]
    congr 2
    · push_cast; rw [centeredFreq_zmod_eq]; rfl
    · push_cast; rw [centeredFreq_zmod_eq]; rfl
  have hsum :
      (∑ ξ : FreqGrid2D n, dft2D n f ξ *
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
           (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ))) =
      ((1 : ℝ) / Real.sqrt n : ℂ) * ((n : ℂ) * ((n : ℂ) * f x)) := by
    rw [Fintype.sum_prod_type]
    have hterm (k₁ k₂ : Fin n) :
        dft2D n f (k₁, k₂) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((x.1.val : ℂ) * (centeredFreq n k₁ : ℂ) +
             (x.2.val : ℂ) * (centeredFreq n k₂ : ℂ)) / (n : ℂ)) =
        ((1 : ℝ) / Real.sqrt n : ℂ) *
          (ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) (finZModEquiv n k₂)) (finZModEquiv n k₁) *
            ZMod.stdAddChar (finZModEquiv n x.1 * finZModEquiv n k₁) *
            ZMod.stdAddChar (finZModEquiv n x.2 * finZModEquiv n k₂)) := by
      rw [dft2D_eq_zmod_dft, hexp (k₁, k₂)]
      dsimp only
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hcol (k₂ : Fin n) :
        (∑ k₁ : Fin n,
          ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) (finZModEquiv n k₂)) (finZModEquiv n k₁) *
            ZMod.stdAddChar (finZModEquiv n x.1 * finZModEquiv n k₁) *
            ZMod.stdAddChar (finZModEquiv n x.2 * finZModEquiv n k₂)) =
        (n : ℂ) * (ZMod.dft (g (finZModEquiv n x.1)) (finZModEquiv n k₂) *
          ZMod.stdAddChar (finZModEquiv n x.2 * finZModEquiv n k₂)) := by
      rw [← Finset.sum_mul, ← mul_assoc]
      congr 1
      refine (sum_fin_eq_zmod _).trans ?_
      simpa only [Equiv.apply_symm_apply] using
        h1d (fun w₁ ↦ ZMod.dft (g w₁) (finZModEquiv n k₂)) (finZModEquiv n x.1)
    calc
      (∑ k₁ : Fin n, ∑ k₂ : Fin n,
          ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) (finZModEquiv n k₂)) (finZModEquiv n k₁) *
            ZMod.stdAddChar (finZModEquiv n x.1 * finZModEquiv n k₁) *
            ZMod.stdAddChar (finZModEquiv n x.2 * finZModEquiv n k₂))
        = ∑ k₂ : Fin n, ∑ k₁ : Fin n,
            ZMod.dft (fun w₁ ↦ ZMod.dft (g w₁) (finZModEquiv n k₂)) (finZModEquiv n k₁) *
              ZMod.stdAddChar (finZModEquiv n x.1 * finZModEquiv n k₁) *
              ZMod.stdAddChar (finZModEquiv n x.2 * finZModEquiv n k₂) := Finset.sum_comm
      _ = (n : ℂ) * ((n : ℂ) * f x) := by
          simp_rw [hcol, ← Finset.mul_sum]
          congr 1
          refine (sum_fin_eq_zmod _).trans ?_
          have hfin := h1d (g (finZModEquiv n x.1)) (finZModEquiv n x.2)
          simpa [g] using hfin
  rw [hsum]
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast
  field_simp [hsqrt, hn_ne]

/-- **2D discrete Fourier inversion formula** for `dft2D` (`n > 0`). -/
theorem dft2D_inversion {n : ℕ} (hn : 0 < n) (f : Grid2D n → ℂ) (x : Grid2D n) :
    f x = ((Real.sqrt n / (n : ℝ) ^ 2 : ℝ) : ℂ) *
      ∑ ξ : FreqGrid2D n, dft2D n f ξ *
        Complex.exp (2 * Real.pi * Complex.I *
          ((x.1.val : ℂ) * (centeredFreq n ξ.1 : ℂ) +
           (x.2.val : ℂ) * (centeredFreq n ξ.2 : ℂ)) / (n : ℂ)) :=
  @dft2D_inversion_aux n ⟨hn.ne'⟩ f x

/-- If all nonzero Fourier modes of `f` vanish on a positive-size grid, `f` is constant. -/
theorem eq_const_of_dft2D_eq_zero {n : ℕ} (hn : 0 < n) (f : Grid2D n → ℂ)
    (hzero : ∀ ξ : FreqGrid2D n, (ξ.1.val ≠ 0 ∨ ξ.2.val ≠ 0) → dft2D n f ξ = 0) :
    ∀ x y : Grid2D n, f x = f y := by
  let ξ₀ : FreqGrid2D n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hval (x : Grid2D n) :
      f x = ((Real.sqrt n / (n : ℝ) ^ 2 : ℝ) : ℂ) * dft2D n f ξ₀ := by
    rw [dft2D_inversion hn f x]
    congr 1
    rw [Finset.sum_eq_single ξ₀]
    · simp [ξ₀, centeredFreq]
    · intro ξ _ hne
      have hne' : ξ.1.val ≠ 0 ∨ ξ.2.val ≠ 0 := by
        by_contra h
        push Not at h
        exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      simp [hzero ξ hne']
    · intro hmem
      exact absurd (Finset.mem_univ ξ₀) hmem
  intro x y
  rw [hval x, hval y]

end DiscreteFourier2D

section DiscreteH1AndCounterexample

/-- Literal un-modded quadratic expression `∑_{ξ ∈ ℤ_n²} |ξ|² (ℱ(u)(ξ))²` written in
`v2_jcp.tex` Section 3.2 (line 782), which fails to be nonnegative real on oscillatory real
grid functions. -/
noncomputable def rawPaperDiscreteH1Sq (n : ℕ) (u : Grid2D n → ℂ) : ℂ :=
  ∑ ξ : FreqGrid2D n, (freqSqNorm n ξ : ℂ) * (dft2D n u ξ) ^ 2

/-- Real-valued `4 × 4` grid function `u(i / 4, j / 4) = sin(π i / 2)` serving as a counterexample
to the un-modded formula `rawPaperDiscreteH1Sq`. -/
def counterexampleGridFn (x : Grid2D 4) : ℝ :=
  if x.1.val = 1 then 1 else if x.1.val = 3 then -1 else 0

/-- `counterexampleGridFn` equals `sin(π i / 2)` at every grid point `(i / 4, j / 4)`. -/
theorem counterexampleGridFn_eq_sin (x : Grid2D 4) :
    counterexampleGridFn x = Real.sin (Real.pi * (x.1.val : ℝ) / 2) := by
  rcases x with ⟨i, j⟩
  fin_cases i
  · simp [counterexampleGridFn]
  · simp [counterexampleGridFn]
  · simp [counterexampleGridFn]
  · change counterexampleGridFn ((3 : Fin 4), j) =
      Real.sin (Real.pi * (((3 : Fin 4).val : ℝ)) / 2)
    have hval : counterexampleGridFn ((3 : Fin 4), j) = -1 := by
      simp [counterexampleGridFn]
    have harg : Real.pi * (((3 : Fin 4).val : ℝ)) / 2 = Real.pi + Real.pi / 2 := by
      norm_num
      ring
    rw [hval, harg, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    norm_num

private lemma stdAddChar_four_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h : (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) := rfl
  rw [h, ZMod.stdAddChar_coe]
  push_cast
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * 1 / 4 = (Real.pi : ℂ) / 2 * Complex.I := by ring
  rw [hexp, Complex.exp_pi_div_two_mul_I]

private lemma stdAddChar_four_two : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  have h : (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) := rfl
  rw [h, ZMod.stdAddChar_coe]
  push_cast
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * 2 / 4 = (Real.pi : ℂ) * Complex.I := by ring
  rw [hexp, Complex.exp_pi_mul_I]

private lemma stdAddChar_four_three : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
  have h0 : ZMod.stdAddChar (0 : ZMod 4) = 1 := by
    rw [show (0 : ZMod 4) = ((0 : ℤ) : ZMod 4) from rfl, ZMod.stdAddChar_coe]
    simp
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hmul : ZMod.stdAddChar (1 : ZMod 4) * ZMod.stdAddChar (3 : ZMod 4) = 1 := by
    rw [← AddChar.map_add_eq_mul, show (1 : ZMod 4) + 3 = 4 by norm_num, h4, h0]
  rw [stdAddChar_four_one] at hmul
  calc
    ZMod.stdAddChar (3 : ZMod 4)
      = (-Complex.I * Complex.I) * ZMod.stdAddChar (3 : ZMod 4) := by simp
    _ = -Complex.I * (Complex.I * ZMod.stdAddChar (3 : ZMod 4)) := by ring
    _ = -Complex.I := by rw [hmul]; ring

private lemma stdAddChar_four_neg_mul (a b : Fin 4) :
    ZMod.stdAddChar (-(finZModEquiv 4 a * finZModEquiv 4 b)) =
      match (a.val * b.val) % 4 with
      | 0 => 1
      | 1 => -Complex.I
      | 2 => -1
      | _ => Complex.I := by
  have h0 : ZMod.stdAddChar (0 : ZMod 4) = 1 := by
    rw [show (0 : ZMod 4) = ((0 : ℤ) : ZMod 4) from rfl, ZMod.stdAddChar_coe]; simp
  fin_cases a <;> fin_cases b <;>
    first
    | (rw [show -(finZModEquiv 4 _ * finZModEquiv 4 _) = (0 : ZMod 4) by decide]; exact h0)
    | (rw [show -(finZModEquiv 4 _ * finZModEquiv 4 _) = (1 : ZMod 4) by decide]
       exact stdAddChar_four_one)
    | (rw [show -(finZModEquiv 4 _ * finZModEquiv 4 _) = (2 : ZMod 4) by decide]
       exact stdAddChar_four_two)
    | (rw [show -(finZModEquiv 4 _ * finZModEquiv 4 _) = (3 : ZMod 4) by decide]
       exact stdAddChar_four_three)

private lemma dft2D_counterexample_eval (ξ : FreqGrid2D 4) :
    dft2D 4 (fun x ↦ (counterexampleGridFn x : ℂ)) ξ =
      if ξ = ((1 : Fin 4), (0 : Fin 4)) then -4 * Complex.I
      else if ξ = ((3 : Fin 4), (0 : Fin 4)) then 4 * Complex.I
      else 0 := by
  rw [dft2D_eq_zmod_dft]
  have hsqrt4 : ((1 : ℝ) / Real.sqrt (4 : ℕ) : ℂ) = (1 / 2 : ℂ) := by
    have hs : Real.sqrt (4 : ℕ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    push_cast
    norm_num
  rw [hsqrt4]
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [sum_zmod_eq_fin]
  simp_rw [sum_zmod_eq_fin]
  simp only [Fin.sum_univ_four, Equiv.symm_apply_apply, stdAddChar_four_neg_mul]
  rcases ξ with ⟨ξ₁, ξ₂⟩
  fin_cases ξ₁ <;> fin_cases ξ₂ <;>
    simp [counterexampleGridFn] <;> ring

/-- **Erratum counterexample (`v2_jcp.tex` Section 3.2, line 782)**: on the `4 × 4` grid with
the real-valued sine mode `u(i / 4, j / 4) = sin(π i / 2)`, the un-modded formula
`∑_ξ |ξ|² (ℱ(u)(ξ))²` evaluates to `-32 < 0`. -/
theorem rawPaperDiscreteH1Sq_counterexample :
    rawPaperDiscreteH1Sq 4 (fun x ↦ (counterexampleGridFn x : ℂ)) = (-32 : ℂ) := by
  unfold rawPaperDiscreteH1Sq
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, dft2D_counterexample_eval, freqSqNorm, centeredFreq]
  norm_num
  calc
    (4 * Complex.I) ^ 2 + (4 * Complex.I) ^ 2
      = 16 * (Complex.I ^ 2) + 16 * (Complex.I ^ 2) := by ring
    _ = (-32 : ℂ) := by rw [Complex.I_sq]; ring

/-- The real part of the un-modded expression on `counterexampleGridFn` is strictly negative. -/
theorem rawPaperDiscreteH1Sq_counterexample_re_lt_zero :
    (rawPaperDiscreteH1Sq 4 (fun x ↦ (counterexampleGridFn x : ℂ))).re < 0 := by
  rw [rawPaperDiscreteH1Sq_counterexample]
  norm_num

/-- Repaired squared discrete $H^1$ seminorm `∑_{ξ ∈ ℤ_n²} |ξ|² ‖ℱ(u)(ξ)‖²` (`v2_jcp.tex`
line 782 with complex modulus squared). -/
noncomputable def discreteH1SeminormSq (n : ℕ) (u : Grid2D n → ℝ) : ℝ :=
  ∑ ξ : FreqGrid2D n, freqSqNorm n ξ * ‖dft2D n (fun x ↦ (u x : ℂ)) ξ‖ ^ 2

/-- Repaired discrete $H^1$ seminorm `‖u‖_h := (∑_{ξ ∈ ℤ_n²} |ξ|² ‖ℱ(u)(ξ)‖²)^{1/2}`. -/
noncomputable def discreteH1Seminorm (n : ℕ) (u : Grid2D n → ℝ) : ℝ :=
  Real.sqrt (discreteH1SeminormSq n u)

/-- On `counterexampleGridFn`, the repaired squared discrete $H^1$ seminorm evaluates to
`32 > 0`. -/
theorem discreteH1SeminormSq_counterexample :
    discreteH1SeminormSq 4 counterexampleGridFn = 32 := by
  unfold discreteH1SeminormSq
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, dft2D_counterexample_eval, freqSqNorm, centeredFreq]
  norm_num

/-- On `counterexampleGridFn`, the repaired discrete $H^1$ seminorm is strictly positive. -/
theorem discreteH1Seminorm_counterexample_pos :
    0 < discreteH1Seminorm 4 counterexampleGridFn := by
  rw [discreteH1Seminorm, discreteH1SeminormSq_counterexample]
  positivity

/-- `discreteH1SeminormSq` is always nonnegative. -/
theorem discreteH1SeminormSq_nonneg (n : ℕ) (u : Grid2D n → ℝ) :
    0 ≤ discreteH1SeminormSq n u := by
  refine Finset.sum_nonneg fun ξ _ ↦ ?_
  exact mul_nonneg (freqSqNorm_nonneg n ξ) (sq_nonneg _)

/-- `discreteH1Seminorm` is always nonnegative. -/
theorem discreteH1Seminorm_nonneg (n : ℕ) (u : Grid2D n → ℝ) :
    0 ≤ discreteH1Seminorm n u :=
  Real.sqrt_nonneg _

/-- `discreteH1Seminorm` vanishes at `0`. -/
@[simp]
theorem discreteH1Seminorm_zero (n : ℕ) : discreteH1Seminorm n 0 = 0 := by
  simp [discreteH1Seminorm, discreteH1SeminormSq]

/-- `discreteH1Seminorm` is positively homogeneous of degree `1` (`‖c • u‖_h = |c| ‖u‖_h`). -/
theorem discreteH1Seminorm_smul (n : ℕ) (c : ℝ) (u : Grid2D n → ℝ) :
    discreteH1Seminorm n (c • u) = |c| * discreteH1Seminorm n u := by
  have hsq : discreteH1SeminormSq n (c • u) = c ^ 2 * discreteH1SeminormSq n u := by
    simp only [discreteH1SeminormSq, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [dft2D_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [discreteH1Seminorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    discreteH1Seminorm]

/-- `discreteH1Seminorm` is symmetric (`‖-u‖_h = ‖u‖_h`). -/
@[simp]
theorem discreteH1Seminorm_neg (n : ℕ) (u : Grid2D n → ℝ) :
    discreteH1Seminorm n (-u) = discreteH1Seminorm n u := by
  have h : -u = (-1 : ℝ) • u := by ext x; simp
  rw [h, discreteH1Seminorm_smul]
  simp

/-- `discreteH1Seminorm` satisfies the triangle inequality (`‖u + v‖_h ≤ ‖u‖_h + ‖v‖_h`). -/
theorem discreteH1Seminorm_add_le (n : ℕ) (u v : Grid2D n → ℝ) :
    discreteH1Seminorm n (u + v) ≤ discreteH1Seminorm n u + discreteH1Seminorm n v := by
  let vec (w : Grid2D n → ℝ) : EuclideanSpace ℝ (FreqGrid2D n) :=
    WithLp.toLp 2 (fun ξ ↦ Real.sqrt (freqSqNorm n ξ) * ‖dft2D n (fun x ↦ (w x : ℂ)) ξ‖)
  have hnorm (w : Grid2D n → ℝ) : ‖vec w‖ = discreteH1Seminorm n w := by
    have hsq : ‖vec w‖ ^ 2 = discreteH1SeminormSq n w := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp only [vec, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (freqSqNorm_nonneg n ξ)]
    have hnonneg : 0 ≤ ‖vec w‖ := norm_nonneg _
    rw [discreteH1Seminorm, ← hsq, Real.sqrt_sq hnonneg]
  have hcomp : ‖vec (u + v)‖ ≤ ‖vec u + vec v‖ := by
    have hsq : ‖vec (u + v)‖ ^ 2 ≤ ‖vec u + vec v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun ξ _ ↦ ?_
      have htri :
          ‖dft2D n (fun x ↦ ((u + v) x : ℂ)) ξ‖ ≤
            ‖dft2D n (fun x ↦ (u x : ℂ)) ξ‖ + ‖dft2D n (fun x ↦ (v x : ℂ)) ξ‖ := by
        have hlin :
            dft2D n (fun x ↦ ((u + v) x : ℂ)) ξ =
              dft2D n (fun x ↦ (u x : ℂ)) ξ + dft2D n (fun x ↦ (v x : ℂ)) ξ := by
          simpa [Pi.add_apply, Complex.ofReal_add] using
            dft2D_add n (fun x ↦ (u x : ℂ)) (fun x ↦ (v x : ℂ)) ξ
        rw [hlin]
        exact norm_add_le _ _
      have hle :
          Real.sqrt (freqSqNorm n ξ) * ‖dft2D n (fun x ↦ ((u + v) x : ℂ)) ξ‖ ≤
            Real.sqrt (freqSqNorm n ξ) * ‖dft2D n (fun x ↦ (u x : ℂ)) ξ‖ +
              Real.sqrt (freqSqNorm n ξ) * ‖dft2D n (fun x ↦ (v x : ℂ)) ξ‖ := by
        calc
          Real.sqrt (freqSqNorm n ξ) * ‖dft2D n (fun x ↦ ((u + v) x : ℂ)) ξ‖
            ≤ Real.sqrt (freqSqNorm n ξ) *
                (‖dft2D n (fun x ↦ (u x : ℂ)) ξ‖ + ‖dft2D n (fun x ↦ (v x : ℂ)) ξ‖) :=
              mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
          _ = _ := by ring
      have h0 : 0 ≤ Real.sqrt (freqSqNorm n ξ) * ‖dft2D n (fun x ↦ ((u + v) x : ℂ)) ξ‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      simp only [vec, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ h0 hle 2
    nlinarith [norm_nonneg (vec (u + v)), norm_nonneg (vec u + vec v)]
  rw [← hnorm (u + v), ← hnorm u, ← hnorm v]
  exact hcomp.trans (norm_add_le _ _)

/-- Kernel characterization: on any positive-size grid `𝒢²` (`n > 0`), `‖u‖_h = 0` if and only if
`u` is spatially constant on `𝒢²`. -/
theorem discreteH1Seminorm_eq_zero_iff_const {n : ℕ} (hn : 0 < n) (u : Grid2D n → ℝ) :
    discreteH1Seminorm n u = 0 ↔ ∀ x y : Grid2D n, u x = u y := by
  rw [discreteH1Seminorm, Real.sqrt_eq_zero (discreteH1SeminormSq_nonneg n u),
    discreteH1SeminormSq,
    Finset.sum_eq_zero_iff_of_nonneg (fun ξ _ ↦ mul_nonneg (freqSqNorm_nonneg n ξ) (sq_nonneg _))]
  constructor
  · intro h
    have hdft : ∀ ξ : FreqGrid2D n, (ξ.1.val ≠ 0 ∨ ξ.2.val ≠ 0) →
        dft2D n (fun x ↦ (u x : ℂ)) ξ = 0 := by
      intro ξ hξ
      have hmul := h ξ (Finset.mem_univ ξ)
      rcases mul_eq_zero.mp hmul with hfreq | hnorm
      · exfalso
        have h0 := (freqSqNorm_eq_zero_iff n ξ).mp hfreq
        rcases hξ with h1 | h2
        · exact h1 h0.1
        · exact h2 h0.2
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hconst := eq_const_of_dft2D_eq_zero hn (fun x ↦ (u x : ℂ)) hdft
    intro x y
    exact Complex.ofReal_injective (hconst x y)
  · intro hconst ξ _
    rw [mul_eq_zero]
    by_cases hξ : ξ.1.val = 0 ∧ ξ.2.val = 0
    · left
      exact (freqSqNorm_eq_zero_iff n ξ).mpr hξ
    · right
      have hξ' : ξ.1.val ≠ 0 ∨ ξ.2.val ≠ 0 := by
        by_contra h
        push Not at h
        exact hξ h
      rw [dft2D_eq_zero_of_const (fun x ↦ (u x : ℂ)) (fun x y ↦ by rw [hconst x y]) hξ']
      simp

end DiscreteH1AndCounterexample

section EmpiricalLosses

/-- Canonical grid `l²` norm `‖u‖_{l²} = (∑_{x ∈ 𝒢²} u(x)²)^{1/2}` (`v2_jcp.tex` line 770). -/
noncomputable def gridL2Norm (n : ℕ) (u : Grid2D n → ℝ) : ℝ :=
  Real.sqrt (∑ x : Grid2D n, u x ^ 2)

/-- `gridL2Norm` is always nonnegative. -/
theorem gridL2Norm_nonneg (n : ℕ) (u : Grid2D n → ℝ) : 0 ≤ gridL2Norm n u :=
  Real.sqrt_nonneg _

/-- Empirical relative $L^2$ loss `ℒ^L({(a_j, u_j)}_{j=1}^N; θ)` (`v2_jcp.tex` line 770). -/
noncomputable def empiricalL2Loss {A Θ : Type*} (n N : ℕ) (dataset : Fin N → A × (Grid2D n → ℝ))
    (net : A → Θ → Grid2D n → ℝ) (θ : Θ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ j : Fin N, gridL2Norm n ((dataset j).2 - net (dataset j).1 θ) /
      gridL2Norm n (dataset j).2

/-- Empirical relative $H^1$ loss `ℒ^H({(a_j, u_j)}_{j=1}^N; θ)` (`v2_jcp.tex` Equation `(9)`,
line 780). -/
noncomputable def empiricalH1Loss {A Θ : Type*} (n N : ℕ) (dataset : Fin N → A × (Grid2D n → ℝ))
    (net : A → Θ → Grid2D n → ℝ) (θ : Θ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ j : Fin N, discreteH1Seminorm n ((dataset j).2 - net (dataset j).1 θ) /
      discreteH1Seminorm n (dataset j).2

/-- Mean absolute frequency prediction error `ℰ(𝒩; ξ)` at frequency `ξ ∈ ℤ_n²`
(`v2_jcp.tex` Section 3.3, lines 943--946). -/
noncomputable def freqError {A : Type*} (n N : ℕ) (dataset : Fin N → A × (Grid2D n → ℝ))
    (net : A → Grid2D n → ℝ) (ξ : FreqGrid2D n) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ j : Fin N, ‖dft2D n (fun x ↦ (((dataset j).2 - net (dataset j).1) x : ℂ)) ξ‖

/-- `empiricalL2Loss` is always nonnegative. -/
theorem empiricalL2Loss_nonneg {A Θ : Type*} (n N : ℕ)
    (dataset : Fin N → A × (Grid2D n → ℝ)) (net : A → Θ → Grid2D n → ℝ) (θ : Θ) :
    0 ≤ empiricalL2Loss n N dataset net θ := by
  unfold empiricalL2Loss
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact div_nonneg (gridL2Norm_nonneg _ _) (gridL2Norm_nonneg _ _)

/-- `empiricalH1Loss` is always nonnegative. -/
theorem empiricalH1Loss_nonneg {A Θ : Type*} (n N : ℕ)
    (dataset : Fin N → A × (Grid2D n → ℝ)) (net : A → Θ → Grid2D n → ℝ) (θ : Θ) :
    0 ≤ empiricalH1Loss n N dataset net θ := by
  unfold empiricalH1Loss
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact div_nonneg (discreteH1Seminorm_nonneg _ _) (discreteH1Seminorm_nonneg _ _)

/-- `freqError` is always nonnegative. -/
theorem freqError_nonneg {A : Type*} (n N : ℕ) (dataset : Fin N → A × (Grid2D n → ℝ))
    (net : A → Grid2D n → ℝ) (ξ : FreqGrid2D n) :
    0 ≤ freqError n N dataset net ξ := by
  unfold freqError
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)

/-- Exact prediction on all dataset samples yields zero `empiricalL2Loss`. -/
theorem empiricalL2Loss_eq_zero_of_eq {A Θ : Type*} (n N : ℕ)
    (dataset : Fin N → A × (Grid2D n → ℝ)) (net : A → Θ → Grid2D n → ℝ) (θ : Θ)
    (h : ∀ j : Fin N, net (dataset j).1 θ = (dataset j).2) :
    empiricalL2Loss n N dataset net θ = 0 := by
  have h0 (j : Fin N) : gridL2Norm n ((dataset j).2 - net (dataset j).1 θ) = 0 := by
    simp [gridL2Norm, h j]
  simp only [empiricalL2Loss, h0, zero_div, Finset.sum_const_zero, mul_zero]

/-- Sample-wise constant prediction error yields zero `empiricalH1Loss`. -/
theorem empiricalH1Loss_eq_zero_of_const_diff {A Θ : Type*} (n N : ℕ)
    (dataset : Fin N → A × (Grid2D n → ℝ)) (net : A → Θ → Grid2D n → ℝ) (θ : Θ)
    (h : ∀ j : Fin N, ∀ x y : Grid2D n,
      ((dataset j).2 - net (dataset j).1 θ) x = ((dataset j).2 - net (dataset j).1 θ) y) :
    empiricalH1Loss n N dataset net θ = 0 := by
  by_cases hn : n = 0
  · subst hn
    have h0 (u : Grid2D 0 → ℝ) : discreteH1Seminorm 0 u = 0 := by
      simp [discreteH1Seminorm, discreteH1SeminormSq]
    simp only [empiricalH1Loss, h0, zero_div, Finset.sum_const_zero, mul_zero]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h0 (j : Fin N) : discreteH1Seminorm n ((dataset j).2 - net (dataset j).1 θ) = 0 :=
      (discreteH1Seminorm_eq_zero_iff_const hn_pos _).mpr (h j)
    simp only [empiricalH1Loss, h0, zero_div, Finset.sum_const_zero, mul_zero]

/-- Exact prediction on all dataset samples yields zero `empiricalH1Loss`. -/
theorem empiricalH1Loss_eq_zero_of_eq {A Θ : Type*} (n N : ℕ)
    (dataset : Fin N → A × (Grid2D n → ℝ)) (net : A → Θ → Grid2D n → ℝ) (θ : Θ)
    (h : ∀ j : Fin N, net (dataset j).1 θ = (dataset j).2) :
    empiricalH1Loss n N dataset net θ = 0 :=
  empiricalH1Loss_eq_zero_of_const_diff n N dataset net θ fun j x y ↦ by simp [h j]

/-- Scaling invariance of `empiricalH1Loss`: replacing `dft2D` (`1 / √n` prefactor) by
`dft2DUnitary` (`1 / n` prefactor) leaves the relative $H^1$ loss invariant. -/
theorem empiricalH1Loss_unitary_eq {A Θ : Type*} {n : ℕ} (hn : 0 < n) (N : ℕ)
    (dataset : Fin N → A × (Grid2D n → ℝ)) (net : A → Θ → Grid2D n → ℝ) (θ : Θ) :
    empiricalH1Loss n N dataset net θ =
      (1 / (N : ℝ)) *
        ∑ j : Fin N,
          Real.sqrt (∑ ξ : FreqGrid2D n,
            freqSqNorm n ξ *
              ‖dft2DUnitary n (fun x ↦ (((dataset j).2 - net (dataset j).1 θ) x : ℂ)) ξ‖ ^ 2) /
            Real.sqrt (∑ ξ : FreqGrid2D n,
              freqSqNorm n ξ * ‖dft2DUnitary n (fun x ↦ ((dataset j).2 x : ℂ)) ξ‖ ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hscale (w : Grid2D n → ℝ) :
      discreteH1Seminorm n w =
        Real.sqrt n *
          Real.sqrt (∑ ξ : FreqGrid2D n,
            freqSqNorm n ξ * ‖dft2DUnitary n (fun x ↦ (w x : ℂ)) ξ‖ ^ 2) := by
    have hsq :
        discreteH1SeminormSq n w =
          (Real.sqrt n) ^ 2 *
            ∑ ξ : FreqGrid2D n, freqSqNorm n ξ * ‖dft2DUnitary n (fun x ↦ (w x : ℂ)) ξ‖ ^ 2 := by
      unfold discreteH1SeminormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [dft2D_eq_sqrt_mul_dft2DUnitary hn, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le]
      ring
    have hsum_nonneg :
        0 ≤ ∑ ξ : FreqGrid2D n, freqSqNorm n ξ * ‖dft2DUnitary n (fun x ↦ (w x : ℂ)) ξ‖ ^ 2 :=
      Finset.sum_nonneg fun ξ _ ↦ mul_nonneg (freqSqNorm_nonneg n ξ) (sq_nonneg _)
    rw [discreteH1Seminorm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsqrt_pos.le]
  unfold empiricalH1Loss
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hscale, hscale, mul_div_mul_left _ _ hsqrt_pos.ne']

end EmpiricalLosses

end Papers.arxiv_2210_10890
