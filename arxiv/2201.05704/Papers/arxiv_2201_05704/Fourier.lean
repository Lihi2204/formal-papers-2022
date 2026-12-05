module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2201_05704.Moments
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Exponential and Sine-Cosine Fourier Identities, Parseval Bounds, and Series Tail Estimates

This module formalizes the Fourier-analytic setup for Erdős' minimum overlap problem
(`arXiv:2201.05704v1`) under standard Lean axioms: exponential Fourier transforms on `[-2, 2]` and
`[-1, 1]`, the bridge to `fourierCoeffOn` on `AddCircle 2`, the cross-correlation Fourier identity,
reflection and complementation symmetries, sharp `2 / π` coefficient bounds, `L^2` Parseval
identities on `[-1, 1]`, sine-cosine Fourier relations between `f` and `overlapFunction f`, and
Cauchy–Schwarz series tail bounds.

## Source correspondence

* Section 2 (`minimum_overlap_7.tex`, line 121, ): nonpositive even cosine moments.
* Section 3.1 (`minimum_overlap_7.tex`, lines 135–231, , ,
  , ): Lemmas 2–4 and Parseval's identity.
* Section 5 (`minimum_overlap_7.tex`, lines 405–408, 420, 508–511, ): finite-tail
  splits, `|c_k|, |d_k| ≤ 2 / π`, and reflection/complementation symmetries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Exponential Fourier transforms on `[-2, 2]` and `[-1, 1]` -/

/-- Exponential Fourier transform `(1 / 4) ∫_{-2}^2 e^{-i π k x / 2} h(x) dx` on `[-2, 2]`. -/
noncomputable def expFourier2 (h : ℝ → ℝ) (k : ℤ) : ℂ :=
  (1 / 4 : ℂ) * ∫ x in (-2 : ℝ)..2,
    Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / 2) * (h x : ℂ)

/-- Unapplied definitional expansion for `expFourier2`. -/
theorem expFourier2_def (h : ℝ → ℝ) : expFourier2 h = fun k : ℤ ↦ (1 / 4 : ℂ) * ∫ x in (-2 : ℝ)..2,
    Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / 2) * (h x : ℂ) := by rfl

/-- Pointwise definitional evaluation for `expFourier2`. -/
@[simp] theorem expFourier2_apply (h : ℝ → ℝ) (k : ℤ) : expFourier2 h k =
    (1 / 4 : ℂ) * ∫ x in (-2 : ℝ)..2,
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / 2) * (h x : ℂ) := by rfl

/-- Exponential Fourier transform `(1 / 2) ∫_{-1}^1 e^{-i π k x} h(x) dx` on `[-1, 1]`. -/
noncomputable def expFourier1 (h : ℝ → ℝ) (k : ℤ) : ℂ :=
  (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
    Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) * (h x : ℂ)

/-- Unapplied definitional expansion for `expFourier1`. -/
theorem expFourier1_def (h : ℝ → ℝ) : expFourier1 h = fun k : ℤ ↦ (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
    Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) * (h x : ℂ) := by rfl

/-- Pointwise definitional evaluation for `expFourier1`. -/
@[simp] theorem expFourier1_apply (h : ℝ → ℝ) (k : ℤ) : expFourier1 h k =
    (1 / 2 : ℂ) * ∫ x in (-1 : ℝ)..1,
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ)) * (h x : ℂ) := by rfl

/-- Equality of `expFourier1 f k` with Mathlib's `fourierCoeffOn` on `(-1, 1]` (`AddCircle 2`). -/
theorem expFourier1_eq_fourierCoeffOn (f : ℝ → ℝ) (k : ℤ) :
    expFourier1 f k = fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x ↦ (f x : ℂ)) k := by
  rw [fourierCoeffOn_eq_integral, expFourier1_apply, Complex.real_smul]
  have hlen : (1 : ℝ) - -1 = 2 := by norm_num
  congr 1; · push_cast; norm_num
  · exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast [hlen]; ring

private lemma intervalIntegrable_ofReal {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : IntervalIntegrable (fun x ↦ (g x : ℂ)) volume a b :=
  intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrable_comp (intervalIntegrable_iff.mp hg))

private lemma intervalIntegrable_cont_mul {a b : ℝ} {h φ : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b) (hφ : Continuous φ) :
    IntervalIntegrable (fun x ↦ φ x * h x) volume a b := by
  simpa [mul_comm] using hh.continuousOn_mul hφ.continuousOn

private lemma integral_exp_neg_I_mul_ofReal {a b : ℝ} {θ h : ℝ → ℝ}
    (hθ : Continuous θ) (hh : IntervalIntegrable h volume a b) :
    ∫ x in a..b, Complex.exp (-Complex.I * (θ x : ℂ)) * (h x : ℂ) =
      ((∫ x in a..b, Real.cos (θ x) * h x : ℝ) : ℂ) -
        Complex.I * ((∫ x in a..b, Real.sin (θ x) * h x : ℝ) : ℂ) := by
  have heuler (x : ℝ) : Complex.exp (-Complex.I * (θ x : ℂ)) * (h x : ℂ) =
      ((Real.cos (θ x) * h x : ℝ) : ℂ) - Complex.I * ((Real.sin (θ x) * h x : ℝ) : ℂ) := by
    rw [show -Complex.I * (θ x : ℂ) = ((-θ x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hcos := intervalIntegrable_ofReal
    (intervalIntegrable_cont_mul hh (by fun_prop : Continuous fun x ↦ Real.cos (θ x)))
  have hsin := intervalIntegrable_ofReal
    (intervalIntegrable_cont_mul hh (by fun_prop : Continuous fun x ↦ Real.sin (θ x)))
  simp_rw [heuler]; rw [intervalIntegral.integral_sub hcos (hsin.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

private lemma expFourier2_eq_cos_sin {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-2) 2)
    (k : ℤ) : expFourier2 h k = (1 / 4 : ℂ) *
      (((∫ x in (-2 : ℝ)..2, Real.cos ((k : ℝ) * Real.pi * x / 2) * h x : ℝ) : ℂ) -
        Complex.I *
          ((∫ x in (-2 : ℝ)..2, Real.sin ((k : ℝ) * Real.pi * x / 2) * h x : ℝ) : ℂ)) := by
  rw [expFourier2_apply, show (fun x : ℝ ↦
      Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / 2) * (h x : ℂ)) =
      fun x : ℝ ↦ Complex.exp (-Complex.I * (((k : ℝ) * Real.pi * x / 2 : ℝ) : ℂ)) * (h x : ℂ) by
        ext x; congr 2; push_cast; ring, integral_exp_neg_I_mul_ofReal (by fun_prop) hh]

private lemma integral_Icc_of_zeroExtendIcc (φ f : ℝ → ℝ) :
    ∫ x in (-2 : ℝ)..2, φ x * zeroExtendIcc f x = ∫ x in (-1 : ℝ)..1, φ x * f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    show (fun x ↦ φ x * zeroExtendIcc f x) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x ↦ φ x * f x) by
        ext x; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx],
    MeasureTheory.integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num))]

private lemma integral_odd_symm {φ : ℝ → ℝ} (hodd : ∀ x : ℝ, φ (-x) = -φ x) :
    ∫ x in (-1 : ℝ)..1, φ x = 0 := by
  have h := intervalIntegral.integral_comp_neg φ (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h; linarith

private lemma integral_cos_mul_Icc {α : ℝ} (hα : α ≠ 0) :
    ∫ x in (-1 : ℝ)..1, Real.cos (α * x) = 2 * Real.sin α / α := by
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hα, integral_cos]
  simp only [mul_one, mul_neg, Real.sin_neg, smul_eq_mul]; ring

/-- Exponential Fourier transform on `[-2, 2]` of the indicator of `[-1, 1]` for `k ≠ 0`. -/
theorem expFourier2_indicator_Icc {k : ℤ} (hk : k ≠ 0) :
    expFourier2 (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) k =
      ((Real.sin ((k : ℝ) * Real.pi / 2) / ((k : ℝ) * Real.pi) : ℝ) : ℂ) := by
  have hint : IntervalIntegrable (zeroExtendIcc (fun _ : ℝ ↦ (1 : ℝ))) volume (-2) 2 := by
    rw [show zeroExtendIcc (fun _ : ℝ ↦ (1 : ℝ)) = fun x ↦ 2 * zeroExtendIcc constHalfDensity x by
      ext x; rw [zeroExtendIcc_def, zeroExtendIcc_def, constHalfDensity_def]
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]]
    exact isAdmissibleDensity_constHalfDensity.integrable_zeroExtendIcc.intervalIntegrable.const_mul
      2
  have harg (x : ℝ) : (k : ℝ) * Real.pi * x / 2 = ((k : ℝ) * Real.pi / 2) * x := by ring
  rw [← zeroExtendIcc_def, expFourier2_eq_cos_sin hint k, integral_Icc_of_zeroExtendIcc,
    integral_Icc_of_zeroExtendIcc]; simp_rw [mul_one, harg]
  rw [integral_cos_mul_Icc (div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero)
      two_ne_zero), integral_odd_symm (fun x ↦ by rw [mul_neg, Real.sin_neg])]
  have hkp : ((k : ℂ) * Real.pi) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast; field_simp [hkp]; ring

/-! ### Cross-correlation exponential Fourier identity -/

private lemma integral_bilinear_overlap {f φ : ℝ → ℝ} (A₁ B₁ A₂ B₂ : ℝ → ℝ)
    (hf : IsAdmissibleDensity f) (hφ : Continuous φ) (hA₁ : Continuous A₁) (hB₁ : Continuous B₁)
    (hA₂ : Continuous A₂) (hB₂ : Continuous B₂)
    (hadd : ∀ u t : ℝ, φ (u - t) = A₁ t * B₁ u + A₂ t * B₂ u) :
    ∫ x in (-2 : ℝ)..2, φ x * overlapFunction f x =
      (∫ t in (-1 : ℝ)..1, A₁ t * f t) * (∫ u in (-1 : ℝ)..1, B₁ u * complementaryDensity f u) +
      (∫ t in (-1 : ℝ)..1, A₂ t * f t) * (∫ u in (-1 : ℝ)..1, B₂ u * complementaryDensity f u) := by
  have hswap : ∫ x in (-2 : ℝ)..2, φ x * overlapFunction f x =
      ∫ t in (-1 : ℝ)..1, f t * ∫ u in (-1 : ℝ)..1, φ (u - t) * complementaryDensity f u := by
    rw [intervalIntegral.integral_congr fun x _ ↦ show φ x * overlapFunction f x =
        ∫ t in (-1 : ℝ)..1, φ x * (f t * complementaryDensity f (x + t)) by
          rw [overlapFunction_apply, intervalIntegral.integral_const_mul],
      intervalIntegral_intervalIntegral_swap (integrableOn_prod_overlap hf φ hφ)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [show (∫ x in (-2 : ℝ)..2, φ x * (f t * complementaryDensity f (x + t))) =
        f t * ∫ x in (-2 : ℝ)..2, φ ((x + t) - t) * complementaryDensity f (x + t) by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by rw [add_sub_cancel_right]; ring,
      integral_shifted_complementary_window ht (fun u ↦ φ (u - t))]
  set I₁ := ∫ u in (-1 : ℝ)..1, B₁ u * complementaryDensity f u
  set I₂ := ∫ u in (-1 : ℝ)..1, B₂ u * complementaryDensity f u
  have hgI := hf.integrable_complementaryDensity.intervalIntegrable (a := -1) (b := 1)
  have hin (t : ℝ) : ∫ u in (-1 : ℝ)..1, φ (u - t) * complementaryDensity f u =
      A₁ t * I₁ + A₂ t * I₂ := by
    rw [intervalIntegral.integral_congr fun u _ ↦ show φ (u - t) * complementaryDensity f u =
        A₁ t * (B₁ u * complementaryDensity f u) + A₂ t * (B₂ u * complementaryDensity f u) by
          rw [hadd]; ring,
      intervalIntegral.integral_add ((intervalIntegrable_cont_mul hgI hB₁).const_mul _)
        ((intervalIntegrable_cont_mul hgI hB₂).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hswap, intervalIntegral.integral_congr fun t _ ↦ show
      f t * ∫ u in (-1 : ℝ)..1, φ (u - t) * complementaryDensity f u =
        I₁ * (A₁ t * f t) + I₂ * (A₂ t * f t) by rw [hin]; ring,
    intervalIntegral.integral_add ((intervalIntegrable_cont_mul hf.intervalIntegrable hA₁).const_mul
      I₁) ((intervalIntegrable_cont_mul hf.intervalIntegrable hA₂).const_mul I₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- Cross-correlation factorization of `expFourier2 (overlapFunction f) k`. -/
theorem expFourier2_overlapFunction_eq_four_mul_conj_mul {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (k : ℤ) : expFourier2 (overlapFunction f) k =
      4 * starRingEnd ℂ (expFourier2 (zeroExtendIcc f) k) *
        expFourier2 (complementaryDensity f) k := by
  rw [expFourier2_eq_cos_sin (intervalIntegrable_overlapFunction hf (-2) 2) k,
    expFourier2_eq_cos_sin hf.integrable_zeroExtendIcc.intervalIntegrable k,
    expFourier2_eq_cos_sin hf.integrable_complementaryDensity.intervalIntegrable k]
  have hg_red (ψ : ℝ → ℝ) : ∫ x in (-2 : ℝ)..2, ψ x * complementaryDensity f x =
      ∫ x in (-1 : ℝ)..1, ψ x * complementaryDensity f x := by
    have hge : complementaryDensity f = zeroExtendIcc (complementaryDensity f) := by
      ext x; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
    have h1 := integral_Icc_of_zeroExtendIcc ψ (complementaryDensity f); rwa [← hge] at h1
  let c : ℝ → ℝ := fun x ↦ Real.cos ((k : ℝ) * Real.pi * x / 2)
  let s : ℝ → ℝ := fun x ↦ Real.sin ((k : ℝ) * Real.pi * x / 2)
  have hc : Continuous c := by fun_prop
  have hs : Continuous s := by fun_prop
  rw [integral_Icc_of_zeroExtendIcc, integral_Icc_of_zeroExtendIcc, hg_red, hg_red,
    integral_bilinear_overlap c c s s hf hc hc hc hs hs (fun u t ↦ by
      dsimp [c, s]; rw [show (k : ℝ) * Real.pi * (u - t) / 2 =
        (k : ℝ) * Real.pi * u / 2 - (k : ℝ) * Real.pi * t / 2 by ring, Real.cos_sub]; ring),
    integral_bilinear_overlap c s (fun t ↦ -s t) c hf hs hc hs hs.neg hc (fun u t ↦ by
      dsimp [c, s]; rw [show (k : ℝ) * Real.pi * (u - t) / 2 =
        (k : ℝ) * Real.pi * u / 2 - (k : ℝ) * Real.pi * t / 2 by ring, Real.sin_sub]; ring)]
  dsimp [c, s]; simp only [neg_mul, intervalIntegral.integral_neg, map_mul, map_div₀, map_one,
    map_ofNat, map_sub, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf
  rw [Complex.I_sq]; ring

/-- Exponential Fourier transform of `overlapFunction f` on `[-2, 2]` for nonzero `k : ℤ`. -/
theorem expFourier2_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) {k : ℤ} (hk : k ≠ 0) :
    expFourier2 (overlapFunction f) k =
      ((4 * Real.sin ((k : ℝ) * Real.pi / 2) / ((k : ℝ) * Real.pi) : ℝ) : ℂ) *
        starRingEnd ℂ (expFourier2 (zeroExtendIcc f) k) -
      4 * ((‖expFourier2 (zeroExtendIcc f) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [expFourier2_overlapFunction_eq_four_mul_conj_mul hf k]
  have hsum : expFourier2 (zeroExtendIcc f) k + expFourier2 (complementaryDensity f) k =
      expFourier2 (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) k := by
    rw [expFourier2_apply, expFourier2_apply, expFourier2_apply, ← mul_add]; congr 1
    let ψ : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * Real.pi * (k : ℂ) * (x : ℂ) / 2)
    have hψ : Continuous ψ := by fun_prop
    have hF : IntervalIntegrable (fun x ↦ ψ x * (zeroExtendIcc f x : ℂ)) volume (-2) 2 := by
      simpa [mul_comm] using (intervalIntegrable_ofReal
        hf.integrable_zeroExtendIcc.intervalIntegrable).continuousOn_mul hψ.continuousOn
    have hG : IntervalIntegrable (fun x ↦ ψ x * (complementaryDensity f x : ℂ)) volume (-2) 2 := by
      simpa [mul_comm] using (intervalIntegrable_ofReal
        hf.integrable_complementaryDensity.intervalIntegrable).continuousOn_mul hψ.continuousOn
    rw [← intervalIntegral.integral_add hF hG]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [← mul_add, ← Complex.ofReal_add, zeroExtendIcc_add_complementaryDensity]
  have hnorm : starRingEnd ℂ (expFourier2 (zeroExtendIcc f) k) * expFourier2 (zeroExtendIcc f) k =
      ((‖expFourier2 (zeroExtendIcc f) k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [eq_sub_of_add_eq' hsum, expFourier2_indicator_Icc hk, mul_sub,
    mul_assoc 4 _ (expFourier2 (zeroExtendIcc f) k), hnorm]
  set S : ℝ := Real.sin ((k : ℝ) * Real.pi / 2)
  rw [show ((4 * S / ((k : ℝ) * Real.pi) : ℝ) : ℂ) =
    4 * ((S / ((k : ℝ) * Real.pi) : ℝ) : ℂ) by push_cast; ring]; ring

/-! ### Real Fourier coefficient relations, symmetries, and sharp `2 / π` bounds -/

/-- Domain reduction of `cosCoeff2 (zeroExtendIcc f) m` from `[-2, 2]` to `[-1, 1]`. -/
theorem cosCoeff2_zeroExtendIcc (f : ℝ → ℝ) (m : ℕ) : cosCoeff2 (zeroExtendIcc f) m =
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x / 2) * f x := by
  rw [cosCoeff2_apply, integral_Icc_of_zeroExtendIcc]

/-- Domain reduction of `sinCoeff2 (zeroExtendIcc f) m` from `[-2, 2]` to `[-1, 1]`. -/
theorem sinCoeff2_zeroExtendIcc (f : ℝ → ℝ) (m : ℕ) : sinCoeff2 (zeroExtendIcc f) m =
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * x / 2) * f x := by
  rw [sinCoeff2_apply, integral_Icc_of_zeroExtendIcc]

/-- Relation `2 * expFourier2 h m = cosCoeff2 h m - I * sinCoeff2 h m` on `[-2, 2]`. -/
theorem two_mul_expFourier2_natCast {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-2) 2)
    (m : ℕ) :
    2 * expFourier2 h (m : ℤ) = (cosCoeff2 h m : ℂ) - Complex.I * (sinCoeff2 h m : ℂ) := by
  rw [expFourier2_eq_cos_sin hh (m : ℤ), cosCoeff2_apply, sinCoeff2_apply]
  simp only [Int.cast_natCast]; push_cast; ring

/-- Relation `2 * expFourier2 h (-m) = cosCoeff2 h m + I * sinCoeff2 h m` on `[-2, 2]`. -/
theorem two_mul_expFourier2_neg_natCast {h : ℝ → ℝ} (hh : IntervalIntegrable h volume (-2) 2)
    (m : ℕ) :
    2 * expFourier2 h (-(m : ℤ)) = (cosCoeff2 h m : ℂ) + Complex.I * (sinCoeff2 h m : ℂ) := by
  rw [expFourier2_eq_cos_sin hh (-(m : ℤ)), cosCoeff2_apply, sinCoeff2_apply]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, Real.cos_neg, Real.sin_neg,
    intervalIntegral.integral_neg]; push_cast; ring

/-- Zero-frequency evaluation `expFourier1 f 0 = cosCoeff1 f 0`. -/
theorem expFourier1_zero (f : ℝ → ℝ) : expFourier1 f 0 = (cosCoeff1 f 0 : ℂ) := by
  rw [expFourier1_apply, cosCoeff1_zero]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    intervalIntegral.integral_ofReal]; push_cast; ring

private lemma expFourier1_eq_cos_sin {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (n : ℤ) : expFourier1 f n = (1 / 2 : ℂ) *
      (((∫ x in (-1 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x) * f x : ℝ) : ℂ) -
        Complex.I * ((∫ x in (-1 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * f x : ℝ) : ℂ)) := by
  rw [expFourier1_apply, show (fun x : ℝ ↦
      Complex.exp (-Complex.I * Real.pi * (n : ℂ) * (x : ℂ)) * (f x : ℂ)) =
      fun x : ℝ ↦ Complex.exp (-Complex.I * (((n : ℝ) * Real.pi * x : ℝ) : ℂ)) * (f x : ℂ) by
        ext x; congr 2; push_cast; ring, integral_exp_neg_I_mul_ofReal (by fun_prop) hf]

/-- Relation `2 * expFourier1 f k = cosCoeff1 f k - I * sinCoeff1 f k` for `1 ≤ k`. -/
theorem two_mul_expFourier1_natCast {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * expFourier1 f (k : ℤ) = (cosCoeff1 f k : ℂ) - Complex.I * (sinCoeff1 f k : ℂ) := by
  rw [expFourier1_eq_cos_sin hf (k : ℤ), cosCoeff1_of_pos f (by omega), sinCoeff1_apply]
  simp only [Int.cast_natCast]; ring

/-- Relation `2 * expFourier1 f (-k) = cosCoeff1 f k + I * sinCoeff1 f k` for `1 ≤ k`. -/
theorem two_mul_expFourier1_neg_natCast {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    2 * expFourier1 f (-(k : ℤ)) = (cosCoeff1 f k : ℂ) + Complex.I * (sinCoeff1 f k : ℂ) := by
  rw [expFourier1_eq_cos_sin hf (-(k : ℤ)), cosCoeff1_of_pos f (by omega), sinCoeff1_apply]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg,
    intervalIntegral.integral_neg]; push_cast; ring

private lemma expFourier1_natCast_re_im {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    expFourier1 f (k : ℤ) =
      ((cosCoeff1 f k / 2 : ℝ) : ℂ) + ((-sinCoeff1 f k / 2 : ℝ) : ℂ) * Complex.I ∧
    expFourier1 f (-(k : ℤ)) =
      ((cosCoeff1 f k / 2 : ℝ) : ℂ) + ((sinCoeff1 f k / 2 : ℝ) : ℂ) * Complex.I :=
  ⟨calc expFourier1 f (k : ℤ) = (2 * expFourier1 f (k : ℤ)) / 2 := by ring
      _ = _ := by rw [two_mul_expFourier1_natCast hf hk]; push_cast; ring,
   calc expFourier1 f (-(k : ℤ)) = (2 * expFourier1 f (-(k : ℤ))) / 2 := by ring
      _ = _ := by rw [two_mul_expFourier1_neg_natCast hf hk]; push_cast; ring⟩

/-- Squared-norm identity `‖expFourier1 f k‖^2 + ‖expFourier1 f (-k)‖^2 = (c_k^2 + d_k^2) / 2`. -/
theorem norm_sq_expFourier1_add_neg {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {k : ℕ} (hk : 1 ≤ k) : ‖expFourier1 f (k : ℤ)‖ ^ 2 + ‖expFourier1 f (-(k : ℤ))‖ ^ 2 =
      ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) / 2 := by
  obtain ⟨hp, hm⟩ := expFourier1_natCast_re_im hf hk
  rw [hp, hm, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]; ring

/-- Reflection invariance of `cosCoeff1`. -/
theorem cosCoeff1_reflectDensity (f : ℝ → ℝ) (k : ℕ) :
    cosCoeff1 (reflectDensity f) k = cosCoeff1 f k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [cosCoeff1_zero, cosCoeff1_zero]; congr 1
    simpa only [reflectDensity_apply, neg_neg] using
      intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  · rw [cosCoeff1_of_pos _ (Nat.pos_of_ne_zero hk), cosCoeff1_of_pos _ (Nat.pos_of_ne_zero hk)]
    simpa only [reflectDensity_apply, neg_neg, mul_neg, Real.cos_neg] using
      intervalIntegral.integral_comp_neg
        (fun x ↦ Real.cos ((k : ℝ) * Real.pi * x) * f x) (a := (-1 : ℝ)) (b := 1)

/-- Reflection antisymmetry of `sinCoeff1`. -/
theorem sinCoeff1_reflectDensity (f : ℝ → ℝ) (k : ℕ) :
    sinCoeff1 (reflectDensity f) k = -sinCoeff1 f k := by
  rw [sinCoeff1_apply, sinCoeff1_apply]
  have h := intervalIntegral.integral_comp_neg
    (fun x ↦ Real.sin ((k : ℝ) * Real.pi * x) * f x) (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg, mul_neg, Real.sin_neg, neg_mul, intervalIntegral.integral_neg] at h
  simp only [reflectDensity_apply]; linarith

private lemma integral_mul_complementaryDensity {f θ : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hθ : Continuous θ) : ∫ x in (-1 : ℝ)..1, θ x * complementaryDensity f x =
      (∫ x in (-1 : ℝ)..1, θ x) - ∫ x in (-1 : ℝ)..1, θ x * f x := by
  rw [intervalIntegral.integral_congr fun x hx ↦ show θ x * complementaryDensity f x =
      θ x - θ x * f x by
        rw [Set.uIcc_of_le (by norm_num)] at hx; rw [complementaryDensity_of_mem f hx]; ring,
    intervalIntegral.integral_sub (hθ.intervalIntegrable _ _)
      (intervalIntegrable_cont_mul hf.intervalIntegrable hθ)]

/-- Complementation antisymmetry `cosCoeff1 (complementaryDensity f) k = -cosCoeff1 f k` for
`1 ≤ k`. -/
theorem cosCoeff1_complementaryDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {k : ℕ} (hk : 1 ≤ k) : cosCoeff1 (complementaryDensity f) k = -cosCoeff1 f k := by
  rw [cosCoeff1_of_pos _ (by omega), cosCoeff1_of_pos _ (by omega),
    integral_mul_complementaryDensity hf (by fun_prop),
    integral_cos_mul_Icc (mul_ne_zero (by positivity) Real.pi_ne_zero), Real.sin_nat_mul_pi]; ring

/-- Complementation antisymmetry `sinCoeff1 (complementaryDensity f) k = -sinCoeff1 f k`. -/
theorem sinCoeff1_complementaryDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (k : ℕ) :
    sinCoeff1 (complementaryDensity f) k = -sinCoeff1 f k := by
  rw [sinCoeff1_apply, sinCoeff1_apply, integral_mul_complementaryDensity hf (by fun_prop),
    integral_odd_symm (fun x ↦ by rw [mul_neg, Real.sin_neg]), zero_sub]

private lemma periodic_intervalIntegral_mul_nat {g : ℝ → ℝ} {p : ℝ}
    (hper : Function.Periodic g p) (hg : Continuous g) (a : ℝ) (n : ℕ) :
    ∫ u in a..(a + (n : ℝ) * p), g u = (n : ℝ) * ∫ u in (0 : ℝ)..p, g u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a + ((n + 1 : ℕ) : ℝ) * p = (a + (n : ℝ) * p) + p by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _), ih, hper.intervalIntegral_add_eq (a + (n : ℝ) * p) 0, zero_add]
    push_cast; ring

private lemma abs_integral_periodic_trig_le {f ψ : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {k : ℕ} (hk : 1 ≤ k) (hψ : Continuous ψ)
    (hzero : ∫ x in (-1 : ℝ)..1, ψ ((k : ℝ) * Real.pi * x) = 0)
    (hper : Function.Periodic (fun u ↦ |ψ u|) Real.pi)
    (h0pi : ∫ u in (0 : ℝ)..Real.pi, |ψ u| = 2) :
    |∫ x in (-1 : ℝ)..1, ψ ((k : ℝ) * Real.pi * x) * f x| ≤ 2 / Real.pi := by
  let θ : ℝ → ℝ := fun x ↦ ψ ((k : ℝ) * Real.pi * x)
  have hθ : Continuous θ := by fun_prop
  have hα : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
  rw [show (∫ x in (-1 : ℝ)..1, θ x * f x) = ∫ x in (-1 : ℝ)..1, θ x * (f x - 1 / 2) by
    rw [show (fun x ↦ θ x * (f x - 1 / 2)) = fun x ↦ θ x * f x - θ x * (1 / 2) by ext x; ring,
      intervalIntegral.integral_sub (intervalIntegrable_cont_mul hf.intervalIntegrable hθ)
        ((hθ.intervalIntegrable _ _).mul_const _), intervalIntegral.integral_mul_const, hzero]
    ring]
  have h1 : IntervalIntegrable (fun x ↦ |θ x * (f x - 1 / 2)|) volume (-1) 1 := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegrable_cont_mul (hf.intervalIntegrable.sub intervalIntegrable_const) hθ).norm
  have h2 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * |θ x|) volume (-1) 1 :=
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)).mul hθ.abs).intervalIntegrable _ _
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    ((intervalIntegral.integral_mono_on (by norm_num) h1 h2 fun x hx ↦ ?_).trans (le_of_eq ?_))
  · obtain ⟨h0, h1⟩ := hf.mem_Icc hx; rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ |ψ u|) hα]
    simp only [mul_one, mul_neg, smul_eq_mul]
    have hp := periodic_intervalIntegral_mul_nat hper hψ.abs (-((k : ℝ) * Real.pi)) (2 * k)
    rw [show -((k : ℝ) * Real.pi) + ((2 * k : ℕ) : ℝ) * Real.pi = (k : ℝ) * Real.pi by
      push_cast; ring] at hp
    rw [hp, h0pi]; have hk_ne : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hk_ne, Real.pi_ne_zero]

/-- Sharp bound `|cosCoeff1 f k| ≤ 2 / π` for every admissible density `f` and `1 ≤ k`. -/
theorem abs_cosCoeff1_le_two_div_pi {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {k : ℕ} (hk : 1 ≤ k) : |cosCoeff1 f k| ≤ 2 / Real.pi := by
  rw [cosCoeff1_of_pos f (by omega)]
  refine abs_integral_periodic_trig_le hf hk Real.continuous_cos
    (by rw [integral_cos_mul_Icc (mul_ne_zero (by positivity) Real.pi_ne_zero),
          Real.sin_nat_mul_pi]; ring)
    (fun u ↦ by dsimp only; rw [Real.cos_add_pi, abs_neg]) ?_
  have hL : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.cos u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩)
  have hR : ∫ u in (Real.pi / 2)..Real.pi, |Real.cos u| =
      ∫ u in (Real.pi / 2)..Real.pi, -Real.cos u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hp : 0 ≤ Real.cos (Real.pi - u) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1]⟩
      exact abs_of_nonpos (by linarith [Real.cos_pi_sub u])
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (Real.continuous_cos.abs.intervalIntegrable _ _)
    (Real.continuous_cos.abs.intervalIntegrable _ _),
    hL, hR, intervalIntegral.integral_neg, integral_cos, integral_cos,
    Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi]; ring

/-- Sharp bound `|sinCoeff1 f k| ≤ 2 / π` for every admissible density `f` and `1 ≤ k`. -/
theorem abs_sinCoeff1_le_two_div_pi {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {k : ℕ} (hk : 1 ≤ k) : |sinCoeff1 f k| ≤ 2 / Real.pi := by
  rw [sinCoeff1_apply]
  refine abs_integral_periodic_trig_le hf hk Real.continuous_sin
    (integral_odd_symm fun x ↦ by rw [mul_neg, Real.sin_neg])
    (fun u ↦ by dsimp only; rw [Real.sin_add_pi, abs_neg]) ?_
  have hS : ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| = ∫ u in (0 : ℝ)..Real.pi, Real.sin u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hu; exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hu)
  rw [hS, integral_sin, Real.cos_pi, Real.cos_zero]; ring

private lemma integral_mul_leftHalfIndicator (φ : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1, φ x * leftHalfIndicator x = ∫ x in (-1 : ℝ)..0, φ x := by
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    show (fun x ↦ φ x * leftHalfIndicator x) = Set.indicator (Set.Icc (-1 : ℝ) 0) φ by
      ext x; rw [leftHalfIndicator_def]; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 0 <;> simp [hx],
    MeasureTheory.integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl (by norm_num))]

/-- Vanishing `cosCoeff1 leftHalfIndicator k = 0` for `1 ≤ k`. -/
theorem cosCoeff1_leftHalfIndicator {k : ℕ} (hk : 1 ≤ k) : cosCoeff1 leftHalfIndicator k = 0 := by
  rw [cosCoeff1_of_pos _ (by omega), integral_mul_leftHalfIndicator,
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u)
      (mul_ne_zero (by positivity) Real.pi_ne_zero), integral_cos]; simp [Real.sin_nat_mul_pi]

/-- Explicit sine Fourier coefficients of `leftHalfIndicator` for `1 ≤ k`. -/
theorem sinCoeff1_leftHalfIndicator {k : ℕ} (hk : 1 ≤ k) :
    sinCoeff1 leftHalfIndicator k = ((-1 : ℝ) ^ k - 1) / ((k : ℝ) * Real.pi) := by
  rw [sinCoeff1_apply, integral_mul_leftHalfIndicator,
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u)
      (mul_ne_zero (by positivity) Real.pi_ne_zero), integral_sin]
  simp only [mul_zero, mul_neg, mul_one, Real.cos_zero, Real.cos_neg, Real.cos_nat_mul_pi,
    smul_eq_mul]; ring

/-- Extremal first sine Fourier coefficient `sinCoeff1 leftHalfIndicator 1 = -2 / π`. -/
theorem sinCoeff1_leftHalfIndicator_one : sinCoeff1 leftHalfIndicator 1 = -2 / Real.pi := by
  rw [sinCoeff1_leftHalfIndicator le_rfl]; norm_num

/-! ### `L^2` Parseval inner-product and energy identities on `[-1, 1]` -/

private lemma hasSum_nat_fold_int {F : ℤ → ℝ} {S : ℝ} (hF : HasSum F S) :
    HasSum (fun k : ℕ ↦ if k = 0 then F 0 else F (k : ℤ) + F (-(k : ℤ))) S := by
  have hshift := (hasSum_nat_add_iff' 1).mpr hF.nat_add_neg
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero] at hshift
  simpa [show F 0 + (S + F 0 - (F 0 + F 0)) = S by ring] using
    hshift.zero_add (f := fun k : ℕ ↦ if k = 0 then F 0 else F (k : ℤ) + F (-(k : ℤ)))

private lemma memLp_two_ofReal_of_admissible {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  refine MemLp.of_bound
    (Complex.continuous_ofReal.measurable.comp hf.measurable).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  obtain ⟨h0, h1⟩ := hf.mem_Icc (Set.Ioc_subset_Icc_self hx)
  rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact h1

private lemma memLp_two_ofReal_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp (fun x ↦ (g x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound (Complex.continuous_ofReal.comp hg).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Complex.norm_real] using hC x (Set.Ioc_subset_Icc_self hx)

private lemma intervalIntegrable_sq_of_memLp {h : ℝ → ℝ}
    (hh : MemLp (fun x ↦ (h x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :
    IntervalIntegrable (fun x ↦ (h x) ^ 2) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact (Complex.reCLM.integrable_comp (hh.integrable_mul hh)).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [sq])

/-- Real `L^2` Parseval inner-product formula on `[-1, 1]` via polarization on `AddCircle 2`. -/
theorem hasSum_cosCoeff1_mul_add_sinCoeff1_mul {f g : ℝ → ℝ}
    (hf : MemLp (fun x ↦ (f x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hg : MemLp (fun x ↦ (g x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :
    HasSum (fun k : ℕ ↦ if k = 0 then 2 * cosCoeff1 f 0 * cosCoeff1 g 0
      else cosCoeff1 f k * cosCoeff1 g k + sinCoeff1 f k * sinCoeff1 g k)
      (∫ x in (-1 : ℝ)..1, f x * g x) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hfI : IntervalIntegrable f volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (Complex.reCLM.integrable_comp (hf.integrable one_le_two))
  have hgI : IntervalIntegrable g volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (Complex.reCLM.integrable_comp (hg.integrable one_le_two))
  have haddL2 : MemLp (fun x ↦ ((f x + g x : ℝ) : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    rw [show (fun x ↦ ((f x + g x : ℝ) : ℂ)) = (fun x ↦ (f x : ℂ)) + fun x ↦ (g x : ℂ) by
      ext x; simp]; exact hf.add hg
  have hsubL2 : MemLp (fun x ↦ ((f x - g x : ℝ) : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    rw [show (fun x ↦ ((f x - g x : ℝ) : ℂ)) = (fun x ↦ (f x : ℂ)) - fun x ↦ (g x : ℂ) by
      ext x; simp]; exact hf.sub hg
  have hP1 := hasSum_sq_fourierCoeffOn hab haddL2
  have hP2 := hasSum_sq_fourierCoeffOn hab hsubL2
  simp_rw [← expFourier1_eq_fourierCoeffOn, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hP1 hP2
  have hpol := (hP1.sub hP2).const_smul (1 / 2 : ℝ); simp only [smul_eq_mul] at hpol
  rw [show (1 / 2 : ℝ) * (((1 - -1 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, (f x + g x) ^ 2) -
        ((1 - -1 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, (f x - g x) ^ 2)) =
      ∫ x in (-1 : ℝ)..1, f x * g x by
    rw [show (1 - -1 : ℝ)⁻¹ * (∫ x in (-1 : ℝ)..1, (f x + g x) ^ 2) -
          (1 - -1 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, (f x - g x) ^ 2 =
        (1 / 2 : ℝ) * ((∫ x in (-1 : ℝ)..1, (f x + g x) ^ 2) -
          ∫ x in (-1 : ℝ)..1, (f x - g x) ^ 2) by norm_num; ring,
      ← intervalIntegral.integral_sub (intervalIntegrable_sq_of_memLp haddL2)
        (intervalIntegrable_sq_of_memLp hsubL2), ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring] at hpol
  refine (hasSum_nat_fold_int hpol).congr_fun fun k ↦ ?_
  have hexp_add (n : ℤ) : expFourier1 (fun x ↦ f x + g x) n =
      expFourier1 f n + expFourier1 g n := by
    simp_rw [expFourier1_eq_fourierCoeffOn]
    simpa [Complex.ofReal_add] using TauCeti.fourierCoeffOn_add hab
      (intervalIntegrable_ofReal hfI) (intervalIntegrable_ofReal hgI) n
  have hexp_sub (n : ℤ) : expFourier1 (fun x ↦ f x - g x) n =
      expFourier1 f n - expFourier1 g n := by
    simp_rw [expFourier1_eq_fourierCoeffOn]
    simpa [Complex.ofReal_sub] using TauCeti.fourierCoeffOn_sub hab
      (intervalIntegrable_ofReal hfI) (intervalIntegrable_ofReal hgI) n
  have hnorm_pol (u v : ℂ) : (1 / 2 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) =
      2 * (u.re * v.re + u.im * v.im) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, hexp_add, hexp_sub, expFourier1_zero, hnorm_pol,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  · obtain ⟨hfp, hfm⟩ := expFourier1_natCast_re_im hfI (Nat.one_le_iff_ne_zero.mpr hk)
    obtain ⟨hgp, hgm⟩ := expFourier1_natCast_re_im hgI (Nat.one_le_iff_ne_zero.mpr hk)
    simp only [hk, ↓reduceIte, hexp_add, hexp_sub, hnorm_pol, hfp, hfm, hgp, hgm,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

/-- Parseval's identity for the sine-cosine Fourier coefficients of an admissible density `f`. -/
theorem hasSum_cosCoeff1_sq_add_sinCoeff1_sq {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2)
      ((∫ x in (-1 : ℝ)..1, (f x) ^ 2) - 1 / 2) := by
  have hsub := (hasSum_cosCoeff1_mul_add_sinCoeff1_mul (memLp_two_ofReal_of_admissible hf)
    (memLp_two_ofReal_of_admissible hf)).sub (hasSum_ite_eq (0 : ℕ) (1 / 2 : ℝ))
  rw [show (∫ x in (-1 : ℝ)..1, (f x) ^ 2) = ∫ x in (-1 : ℝ)..1, f x * f x from
    intervalIntegral.integral_congr fun x _ ↦ sq (f x)]
  exact hsub.congr_fun fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*, cosCoeff1_zero_of_admissible hf, sq]

/-- Summability of `(cosCoeff1 f k)^2 + (sinCoeff1 f k)^2` for any admissible density `f`. -/
theorem summable_cosCoeff1_sq_add_sinCoeff1_sq {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) :=
  (hasSum_cosCoeff1_sq_add_sinCoeff1_sq hf).summable

/-- Total Parseval energy bound `∑'_{k ≥ 1} (c_k^2 + d_k^2) ≤ 1 / 2` for any admissible `f`. -/
theorem tsum_cosCoeff1_sq_add_sinCoeff1_sq_le_half {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    (∑' k : ℕ, if k = 0 then (0 : ℝ) else (cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) ≤ 1 / 2 := by
  have hsq : ∫ x in (-1 : ℝ)..1, (f x) ^ 2 ≤ 1 :=
    (intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_sq_of_memLp (memLp_two_ofReal_of_admissible hf)) hf.intervalIntegrable
      fun x hx ↦ by obtain ⟨h0, h1⟩ := hf.mem_Icc hx; nlinarith).trans_eq hf.integral_eq_one
  rw [(hasSum_cosCoeff1_sq_add_sinCoeff1_sq hf).tsum_eq]; linarith

/-- Finite Parseval energy bound `∑_{k = 1}^T (c_k^2 + d_k^2) ≤ 1 / 2` for any admissible `f`. -/
theorem sum_cosCoeff1_sq_add_sinCoeff1_sq_le_half {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (T : ℕ) : ∑ k ∈ Finset.Icc 1 T, ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) ≤ 1 / 2 := by
  rw [show ∑ k ∈ Finset.Icc 1 T, ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) =
      ∑ k ∈ Finset.Icc 1 T,
        (if k = 0 then (0 : ℝ) else (cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) from
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; simp [show k ≠ 0 by omega]]
  exact ((summable_cosCoeff1_sq_add_sinCoeff1_sq hf).sum_le_tsum (Finset.Icc 1 T)
    fun k _ ↦ by split_ifs <;> positivity).trans (tsum_cosCoeff1_sq_add_sinCoeff1_sq_le_half hf)

private lemma tsum_eq_zero_add_sum_Icc_add_tail {a : ℕ → ℝ} (ha : Summable a) (T : ℕ) :
    (∑' k, a k) = a 0 + (∑ k ∈ Finset.Icc 1 T, a k) + ∑' k, a (T + 1 + k) := by
  rw [← ha.sum_add_tsum_nat_add (T + 1), show Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), tsum_congr fun k ↦ by rw [add_comm]]

private lemma summable_and_tsum_energy_tail {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (T : ℕ) :
    Summable (fun k : ℕ ↦ (cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2) ∧
      (∑' k : ℕ, ((cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2)) ≤
        1 / 2 - ∑ k ∈ Finset.Icc 1 T, ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2
  have ha : Summable a := summable_cosCoeff1_sq_add_sinCoeff1_sq hf
  have hsplit := tsum_eq_zero_add_sum_Icc_add_tail ha T
  simp only [a, ↓reduceIte, zero_add] at hsplit
  rw [show ∑ k ∈ Finset.Icc 1 T,
      (if k = 0 then (0 : ℝ) else (cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) =
    ∑ k ∈ Finset.Icc 1 T, ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) from
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hsplit
  have heq : (fun k : ℕ ↦ (cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2) =
      fun k : ℕ ↦ a (k + (T + 1)) := by
    ext k; change _ = if k + (T + 1) = 0 then _ else _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_comm (T + 1) k]
  have heq2 : (∑' k : ℕ, (if T + 1 + k = 0 then (0 : ℝ)
        else (cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2)) =
      ∑' k : ℕ, ((cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2) :=
    tsum_congr fun k ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  exact ⟨heq ▸ (summable_nat_add_iff (T + 1)).mpr ha,
    by linarith [tsum_cosCoeff1_sq_add_sinCoeff1_sq_le_half hf]⟩

/-- Tail `L^2` bound `∑'_{k = 0}^∞ c_{T + 1 + k}^2 ≤ 1 / 2 - ∑_{k = 1}^T (c_k^2 + d_k^2)`. -/
theorem tsum_cosCoeff1_sq_tail_le_half_sub {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (T : ℕ) :
    (∑' k : ℕ, (cosCoeff1 f (T + 1 + k)) ^ 2) ≤
      1 / 2 - ∑ k ∈ Finset.Icc 1 T, ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) := by
  obtain ⟨hsum, hle⟩ := summable_and_tsum_energy_tail hf T
  have hdom : ∀ k : ℕ, (cosCoeff1 f (T + 1 + k)) ^ 2 ≤
      (cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2 := fun _ ↦
    le_add_of_nonneg_right (sq_nonneg _)
  exact (Summable.tsum_le_tsum hdom
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom hsum) hsum).trans hle

/-- Tail `L^2` bound `∑'_{k = 0}^∞ d_{T + 1 + k}^2 ≤ 1 / 2 - ∑_{k = 1}^T (c_k^2 + d_k^2)`. -/
theorem tsum_sinCoeff1_sq_tail_le_half_sub {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (T : ℕ) :
    (∑' k : ℕ, (sinCoeff1 f (T + 1 + k)) ^ 2) ≤
      1 / 2 - ∑ k ∈ Finset.Icc 1 T, ((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) := by
  obtain ⟨hsum, hle⟩ := summable_and_tsum_energy_tail hf T
  have hdom : ∀ k : ℕ, (sinCoeff1 f (T + 1 + k)) ^ 2 ≤
      (cosCoeff1 f (T + 1 + k)) ^ 2 + (sinCoeff1 f (T + 1 + k)) ^ 2 := fun _ ↦
    le_add_of_nonneg_left (sq_nonneg _)
  exact (Summable.tsum_le_tsum hdom
    (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom hsum) hsum).trans hle

/-- Tail `L^2` bound `∑'_{k = 0}^∞ c_{T + 1 + k}^2 ≤ 1 / 2` for any admissible density `f`. -/
theorem tsum_cosCoeff1_sq_tail_le_half {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (T : ℕ) :
    (∑' k : ℕ, (cosCoeff1 f (T + 1 + k)) ^ 2) ≤ 1 / 2 :=
  (tsum_cosCoeff1_sq_tail_le_half_sub hf T).trans
    (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- Tail `L^2` bound `∑'_{k = 0}^∞ d_{T + 1 + k}^2 ≤ 1 / 2` for any admissible density `f`. -/
theorem tsum_sinCoeff1_sq_tail_le_half {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (T : ℕ) :
    (∑' k : ℕ, (sinCoeff1 f (T + 1 + k)) ^ 2) ≤ 1 / 2 :=
  (tsum_sinCoeff1_sq_tail_le_half_sub hf T).trans
    (sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-! ### Sine-cosine Fourier series relations between `f` and `overlapFunction f` -/

/-- Even-frequency identity `cosCoeff2 (zeroExtendIcc f) (2 * m) = (1 / 2) * cosCoeff1 f m`. -/
theorem cosCoeff2_zeroExtendIcc_two_mul (f : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    cosCoeff2 (zeroExtendIcc f) (2 * m) = (1 / 2 : ℝ) * cosCoeff1 f m := by
  rw [cosCoeff2_zeroExtendIcc, cosCoeff1_of_pos f (by omega)]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by congr 2; push_cast; ring

/-- Even-frequency identity `sinCoeff2 (zeroExtendIcc f) (2 * m) = (1 / 2) * sinCoeff1 f m`. -/
theorem sinCoeff2_zeroExtendIcc_two_mul (f : ℝ → ℝ) (m : ℕ) :
    sinCoeff2 (zeroExtendIcc f) (2 * m) = (1 / 2 : ℝ) * sinCoeff1 f m := by
  rw [sinCoeff2_zeroExtendIcc, sinCoeff1_apply]; congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by congr 2; push_cast; ring

private lemma odd_sub_two_mul_ne_zero {m : ℕ} (hm : Odd m) (k : ℕ) :
    (m : ℝ) - 2 * (k : ℝ) ≠ 0 := by
  obtain ⟨r, rfl⟩ := hm; exact_mod_cast (by omega : ((2 * r + 1 : ℕ) : ℤ) - 2 * (k : ℤ) ≠ 0)

private lemma odd_add_two_mul_ne_zero {m : ℕ} (hm : Odd m) (k : ℕ) :
    (m : ℝ) + 2 * (k : ℝ) ≠ 0 := by obtain ⟨r, rfl⟩ := hm; positivity

private lemma odd_sq_sub_four_mul_sq_ne_zero {m : ℕ} (hm : Odd m) (k : ℕ) :
    (m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2 ≠ 0 := by
  rw [show (m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2 = ((m : ℝ) - 2 * (k : ℝ)) * ((m : ℝ) + 2 * (k : ℝ))
    by ring]
  exact mul_ne_zero (odd_sub_two_mul_ne_zero hm k) (odd_add_two_mul_ne_zero hm k)

private lemma sin_add_nat_mul_pi (θ : ℝ) (k : ℕ) :
    Real.sin (θ + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.sin θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show θ + ((k + 1 : ℕ) : ℝ) * Real.pi = (θ + (k : ℝ) * Real.pi) + Real.pi by
      push_cast; ring, Real.sin_add_pi, ih, pow_succ]; ring

private lemma odd_sin_half_pi_ne_zero {m : ℕ} (hm : Odd m) :
    Real.sin (Real.pi * (m : ℝ) / 2) ≠ 0 := by
  obtain ⟨r, rfl⟩ := hm
  rw [show Real.pi * ((2 * r + 1 : ℕ) : ℝ) / 2 = Real.pi / 2 + (r : ℝ) * Real.pi by push_cast; ring,
    sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  exact pow_ne_zero r (by norm_num)

private lemma integral_cos_sin_half_odd {m : ℕ} (hm : Odd m) (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x / 2) * Real.cos ((k : ℝ) * Real.pi * x) =
      4 * (m : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2) /
        (Real.pi * ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2))) ∧
    (∫ x in (-1 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * x / 2) * Real.sin ((k : ℝ) * Real.pi * x) =
      8 * (k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2) /
        (Real.pi * ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2))) := by
  let α₁ : ℝ := ((m : ℝ) - 2 * (k : ℝ)) * Real.pi / 2
  let α₂ : ℝ := ((m : ℝ) + 2 * (k : ℝ)) * Real.pi / 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm1 := odd_sub_two_mul_ne_zero hm k; have hm2 := odd_add_two_mul_ne_zero hm k
  have hs1 : Real.sin α₁ = (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2) := by
    rw [show α₁ = -((-Real.pi * (m : ℝ) / 2) + (k : ℝ) * Real.pi) by dsimp [α₁]; ring,
      Real.sin_neg, sin_add_nat_mul_pi, show -Real.pi * (m : ℝ) / 2 = -(Real.pi * (m : ℝ) / 2) by
        ring, Real.sin_neg]; ring
  have hs2 : Real.sin α₂ = (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2) := by
    rw [show α₂ = Real.pi * (m : ℝ) / 2 + (k : ℝ) * Real.pi by dsimp [α₂]; ring, sin_add_nat_mul_pi]
  have hi1 : IntervalIntegrable (fun x ↦ Real.cos (α₁ * x)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ Real.cos (α₂ * x)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hI₁ : ∫ x in (-1 : ℝ)..1, Real.cos (α₁ * x) =
      2 * ((-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) / α₁ := by
    rw [integral_cos_mul_Icc (div_ne_zero (mul_ne_zero hm1 hpi) two_ne_zero), hs1]
  have hI₂ : ∫ x in (-1 : ℝ)..1, Real.cos (α₂ * x) =
      2 * ((-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) / α₂ := by
    rw [integral_cos_mul_Icc (div_ne_zero (mul_ne_zero hm2 hpi) two_ne_zero), hs2]
  have hfac : (m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2 =
      ((m : ℝ) - 2 * (k : ℝ)) * ((m : ℝ) + 2 * (k : ℝ)) := by ring
  have ha1 (x : ℝ) : α₁ * x = (m : ℝ) * Real.pi * x / 2 - (k : ℝ) * Real.pi * x := by
    dsimp [α₁]; ring
  have ha2 (x : ℝ) : α₂ * x = (m : ℝ) * Real.pi * x / 2 + (k : ℝ) * Real.pi * x := by
    dsimp [α₂]; ring
  constructor
  · rw [intervalIntegral.integral_congr fun x _ ↦ show Real.cos ((m : ℝ) * Real.pi * x / 2) *
        Real.cos ((k : ℝ) * Real.pi * x) = (1 / 2 : ℝ) * (Real.cos (α₁ * x) + Real.cos (α₂ * x)) by
        rw [ha1, ha2, Real.cos_sub, Real.cos_add]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, hI₁, hI₂, hfac]
    dsimp [α₁, α₂]; field_simp [hpi, hm1, hm2]; ring
  · rw [intervalIntegral.integral_congr fun x _ ↦ show Real.sin ((m : ℝ) * Real.pi * x / 2) *
        Real.sin ((k : ℝ) * Real.pi * x) = (1 / 2 : ℝ) * (Real.cos (α₁ * x) - Real.cos (α₂ * x)) by
        rw [ha1, ha2, Real.cos_sub, Real.cos_add]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2, hI₁, hI₂, hfac]
    dsimp [α₁, α₂]; field_simp [hpi, hm1, hm2]; ring

private lemma hasSum_cosCoeff2_zeroExtendIcc_odd_aux {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) :
    HasSum (fun k : ℕ ↦ (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        (((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * cosCoeff1 f k))
      (cosCoeff2 (zeroExtendIcc f) m) := by
  let g : ℝ → ℝ := fun x ↦ Real.cos ((m : ℝ) * Real.pi * x / 2)
  have hg : Continuous g := by fun_prop
  have hinner := (hasSum_cosCoeff1_mul_add_sinCoeff1_mul (memLp_two_ofReal_of_admissible hf)
    (memLp_two_ofReal_of_continuous hg)).const_smul (1 / 2 : ℝ)
  simp only [smul_eq_mul] at hinner
  rw [cosCoeff2_zeroExtendIcc, show (1 / 2 : ℝ) *
      (∫ x in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x / 2) * f x) =
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x * g x by
      congr 1; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _]
  refine hinner.congr_fun fun k ↦ ?_
  have hsin_g : sinCoeff1 g k = 0 := by
    rw [sinCoeff1_apply]; exact integral_odd_symm fun x ↦ by
      dsimp [g]; rw [show (k : ℝ) * Real.pi * -x = -((k : ℝ) * Real.pi * x) by ring,
        show (m : ℝ) * Real.pi * -x / 2 = -((m : ℝ) * Real.pi * x / 2) by ring,
        Real.sin_neg, Real.cos_neg]; ring
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, cosCoeff1_zero g]
    have h0 := (integral_cos_sin_half_odd hm 0).1; have hd := odd_sq_sub_four_mul_sq_ne_zero hm 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, pow_zero] at h0 hd ⊢
    rw [show (∫ x in (-1 : ℝ)..1, g x) =
      ∫ x in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x / 2) from rfl, h0]
    field_simp [Real.pi_ne_zero, hd]; ring
  · simp only [hk, ↓reduceIte, hsin_g, mul_zero, add_zero]
    rw [cosCoeff1_of_pos g (Nat.pos_of_ne_zero hk),
      intervalIntegral.integral_congr fun x _ ↦ mul_comm (Real.cos ((k : ℝ) * Real.pi * x)) (g x),
      (integral_cos_sin_half_odd hm k).1]
    field_simp [Real.pi_ne_zero, odd_sq_sub_four_mul_sq_ne_zero hm k]; ring

/-- Summability of `((-1)^k / (m^2 - 4 k^2)) * cosCoeff1 f k` for admissible `f` and odd `m`. -/
theorem summable_cosCoeff2_zeroExtendIcc_odd {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) :
    Summable (fun k : ℕ ↦ ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * cosCoeff1 f k) := by
  have hm_pos : (m : ℝ) ≠ 0 := by obtain ⟨r, rfl⟩ := hm; positivity
  have hc : 2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm_pos) (odd_sin_half_pi_ne_zero hm))
      Real.pi_ne_zero
  exact ((hasSum_cosCoeff2_zeroExtendIcc_odd_aux hf hm).summable.mul_left _⁻¹).congr
    fun _ ↦ inv_mul_cancel_left₀ hc _

/-- Odd-frequency cosine Fourier series expansion of `cosCoeff2 (zeroExtendIcc f) m`. -/
theorem cosCoeff2_zeroExtendIcc_odd {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) : cosCoeff2 (zeroExtendIcc f) m =
      (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        ∑' k : ℕ, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * cosCoeff1 f k := by
  rw [← tsum_mul_left, (hasSum_cosCoeff2_zeroExtendIcc_odd_aux hf hm).tsum_eq]

private lemma hasSum_sinCoeff2_zeroExtendIcc_odd_aux {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) :
    HasSum (fun k : ℕ ↦ (4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        (if k = 0 then 0
          else ((k : ℝ) * (-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * sinCoeff1 f k))
      (sinCoeff2 (zeroExtendIcc f) m) := by
  let g : ℝ → ℝ := fun x ↦ Real.sin ((m : ℝ) * Real.pi * x / 2)
  have hg : Continuous g := by fun_prop
  have hinner := (hasSum_cosCoeff1_mul_add_sinCoeff1_mul (memLp_two_ofReal_of_admissible hf)
    (memLp_two_ofReal_of_continuous hg)).const_smul (1 / 2 : ℝ)
  simp only [smul_eq_mul] at hinner
  rw [sinCoeff2_zeroExtendIcc, show (1 / 2 : ℝ) *
      (∫ x in (-1 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * x / 2) * f x) =
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x * g x by
      congr 1; exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _]
  refine hinner.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [↓reduceIte, cosCoeff1_zero]
    rw [integral_odd_symm (φ := g) fun x ↦ by
      dsimp [g]; rw [show (m : ℝ) * Real.pi * -x / 2 = -((m : ℝ) * Real.pi * x / 2) by ring,
        Real.sin_neg]]; ring
  · simp only [hk, ↓reduceIte]
    have hcos_g : cosCoeff1 g k = 0 := by
      rw [cosCoeff1_of_pos g (Nat.pos_of_ne_zero hk)]; exact integral_odd_symm fun x ↦ by
        dsimp [g]; rw [show (k : ℝ) * Real.pi * -x = -((k : ℝ) * Real.pi * x) by ring,
          show (m : ℝ) * Real.pi * -x / 2 = -((m : ℝ) * Real.pi * x / 2) by ring,
          Real.cos_neg, Real.sin_neg]; ring
    rw [hcos_g, mul_zero, zero_add, sinCoeff1_apply g,
      intervalIntegral.integral_congr fun x _ ↦ mul_comm (Real.sin ((k : ℝ) * Real.pi * x)) (g x),
      (integral_cos_sin_half_odd hm k).2]
    field_simp [Real.pi_ne_zero, odd_sq_sub_four_mul_sq_ne_zero hm k]; ring

/-- Summability of `(k * (-1)^k / (m^2 - 4 k^2)) * sinCoeff1 f k` for admissible `f` and odd `m`. -/
theorem summable_sinCoeff2_zeroExtendIcc_odd {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) :
    Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ)
      else ((k : ℝ) * (-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * sinCoeff1 f k) := by
  have hc : 4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (odd_sin_half_pi_ne_zero hm)) Real.pi_ne_zero
  exact ((hasSum_sinCoeff2_zeroExtendIcc_odd_aux hf hm).summable.mul_left _⁻¹).congr
    fun _ ↦ inv_mul_cancel_left₀ hc _

/-- Odd-frequency sine Fourier series expansion of `sinCoeff2 (zeroExtendIcc f) m`. -/
theorem sinCoeff2_zeroExtendIcc_odd {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) : sinCoeff2 (zeroExtendIcc f) m =
      (4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        ∑' k : ℕ, (if k = 0 then 0
          else ((k : ℝ) * (-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * sinCoeff1 f k) := by
  rw [← tsum_mul_left, (hasSum_sinCoeff2_zeroExtendIcc_odd_aux hf hm).tsum_eq]

/-- Shifted `k + 1` indexing of `sinCoeff2_zeroExtendIcc_odd` for odd `m`. -/
theorem sinCoeff2_zeroExtendIcc_odd_succ {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) : sinCoeff2 (zeroExtendIcc f) m =
      (4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) * (-1 : ℝ) ^ (k + 1) /
          ((m : ℝ) ^ 2 - 4 * ((k + 1 : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (k + 1)) := by
  rw [sinCoeff2_zeroExtendIcc_odd hf hm]; congr 1
  rw [(summable_sinCoeff2_zeroExtendIcc_odd hf hm).tsum_eq_zero_add]; simp

private lemma cos_sub_I_sin_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : 1 ≤ m) :
    (cosCoeff2 (overlapFunction f) m : ℂ) - Complex.I * (sinCoeff2 (overlapFunction f) m : ℂ) =
      (((4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) *
          cosCoeff2 (zeroExtendIcc f) m -
          2 * ((cosCoeff2 (zeroExtendIcc f) m) ^ 2 + (sinCoeff2 (zeroExtendIcc f) m) ^ 2) : ℝ) :
        ℂ) +
      Complex.I * (((4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) *
        sinCoeff2 (zeroExtendIcc f) m : ℝ) : ℂ) := by
  rw [← two_mul_expFourier2_natCast (intervalIntegrable_overlapFunction hf (-2) 2) m,
    expFourier2_overlapFunction hf (by positivity : (m : ℤ) ≠ 0)]; simp only [Int.cast_natCast]
  set S : ℝ := 4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)
  set a : ℝ := cosCoeff2 (zeroExtendIcc f) m; set b : ℝ := sinCoeff2 (zeroExtendIcc f) m
  have hf_exp : expFourier2 (zeroExtendIcc f) (m : ℤ) =
      ((a / 2 : ℝ) : ℂ) + ((-b / 2 : ℝ) : ℂ) * Complex.I :=
    calc expFourier2 (zeroExtendIcc f) (m : ℤ) =
        (2 * expFourier2 (zeroExtendIcc f) (m : ℤ)) / 2 := by ring
      _ = _ := by
        rw [two_mul_expFourier2_natCast hf.integrable_zeroExtendIcc.intervalIntegrable m]
        dsimp [a, b]; push_cast; ring
  rw [hf_exp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Real cosine Fourier coefficient identity for `overlapFunction f` on `[-2, 2]` for `1 ≤ m`. -/
theorem cosCoeff2_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) {m : ℕ} (hm : 1 ≤ m) :
    cosCoeff2 (overlapFunction f) m =
      (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) *
        cosCoeff2 (zeroExtendIcc f) m -
      2 * ((cosCoeff2 (zeroExtendIcc f) m) ^ 2 + (sinCoeff2 (zeroExtendIcc f) m) ^ 2) := by
  have h := congr_arg Complex.re (cos_sub_I_sin_overlapFunction hf hm)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_re] at h; linarith

/-- Exact formula `cosCoeff2 (overlapFunction f) (2 * m) = -(1 / 2) * (c_m^2 + d_m^2)`. -/
theorem cosCoeff2_overlapFunction_two_mul {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : 1 ≤ m) : cosCoeff2 (overlapFunction f) (2 * m) =
      -((1 / 2 : ℝ) * ((cosCoeff1 f m) ^ 2 + (sinCoeff1 f m) ^ 2)) := by
  rw [cosCoeff2_overlapFunction hf (by omega), cosCoeff2_zeroExtendIcc_two_mul f hm,
    sinCoeff2_zeroExtendIcc_two_mul f m,
    show ((2 * m : ℕ) : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]; ring

/-- Nonpositivity `cosCoeff2 (overlapFunction f) (2 * m) ≤ 0` of even cosine coefficients. -/
theorem cosCoeff2_overlapFunction_two_mul_nonpos {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : 1 ≤ m) : cosCoeff2 (overlapFunction f) (2 * m) ≤ 0 := by
  rw [cosCoeff2_overlapFunction_two_mul hf hm]
  nlinarith [sq_nonneg (cosCoeff1 f m), sq_nonneg (sinCoeff1 f m)]

/-- Exact evaluation `∫_{-2}^2 cos(π k x) M(x) dx = -(c_k^2 + d_k^2)` for `1 ≤ k`. -/
theorem integral_cos_pi_mul_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (-2 : ℝ)..2, Real.cos (Real.pi * (k : ℝ) * x) * overlapFunction f x =
      -((cosCoeff1 f k) ^ 2 + (sinCoeff1 f k) ^ 2) := by
  have h := cosCoeff2_overlapFunction_two_mul hf hk
  rw [cosCoeff2_apply, intervalIntegral.integral_congr fun x _ ↦ show
    Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * x / 2) * overlapFunction f x =
      Real.cos (Real.pi * (k : ℝ) * x) * overlapFunction f x by congr 2; push_cast; ring] at h
  linarith

/-- Nonpositivity `∫_{-2}^2 cos(π k x) M(x) dx ≤ 0` for every admissible density `f` and `1 ≤ k`. -/
theorem integral_cos_pi_mul_overlapFunction_nonpos {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (-2 : ℝ)..2, Real.cos (Real.pi * (k : ℝ) * x) * overlapFunction f x ≤ 0 := by
  rw [integral_cos_pi_mul_overlapFunction hf hk]
  nlinarith [sq_nonneg (cosCoeff1 f k), sq_nonneg (sinCoeff1 f k)]

/-- Real sine Fourier coefficient identity for `overlapFunction f` on `[-2, 2]` for `1 ≤ m`. -/
theorem sinCoeff2_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) {m : ℕ} (hm : 1 ≤ m) :
    sinCoeff2 (overlapFunction f) m =
      -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) *
        sinCoeff2 (zeroExtendIcc f) m := by
  have h := congr_arg Complex.im (cos_sub_I_sin_overlapFunction hf hm)
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.add_im] at h
  linarith [show (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) *
      sinCoeff2 (zeroExtendIcc f) m = (4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) *
      sinCoeff2 (zeroExtendIcc f) m by ring]

/-- Vanishing `sinCoeff2 (overlapFunction f) (2 * m) = 0` of even sine coefficients. -/
theorem sinCoeff2_overlapFunction_two_mul {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (m : ℕ) :
    sinCoeff2 (overlapFunction f) (2 * m) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · exact sinCoeff2_zero _
  · rw [sinCoeff2_overlapFunction hf (by omega),
      show ((2 * m : ℕ) : ℝ) * Real.pi / 2 = (m : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]; ring

/-! ### Truncation decompositions and Cauchy–Schwarz series tail bounds -/

private lemma summable_and_tsum_le_of_telescope (u g : ℕ → ℝ) (hu0 : ∀ k, 0 ≤ u k)
    (hg0 : ∀ k, 0 ≤ g k) (hterm : ∀ k, u k ≤ g k - g (k + 1)) :
    Summable u ∧ (∑' k, u k) ≤ g 0 := by
  have hrange (N : ℕ) : ∑ k ∈ Finset.range N, u k ≤ g 0 := by
    have h1 := (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (Finset.sum_range_sub' g N)
    linarith [hg0 N]
  exact ⟨summable_of_sum_range_le hu0 hrange, Real.tsum_le_of_sum_range_le hu0 hrange⟩

private lemma tsum_inv_sq_tail_le {T : ℕ} (hT : 1 ≤ T) :
    Summable (fun k : ℕ ↦ (1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) ∧
      (∑' k : ℕ, (1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) ≤ 1 / (T : ℝ) := by
  simpa using summable_and_tsum_le_of_telescope
    (fun k ↦ (1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) (fun k ↦ 1 / ((T + k : ℕ) : ℝ))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) fun k ↦ by
      set a : ℝ := ((T + k : ℕ) : ℝ); have ha : 0 < a := by dsimp [a]; positivity
      rw [show ((T + 1 + k : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring,
        show ((T + (k + 1) : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring, div_pow, one_pow,
        show 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) by
          field_simp [ha.ne', (by positivity : a + 1 ≠ 0)]; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma tsum_inv_pow_four_tail_le {T : ℕ} (hT : 1 ≤ T) :
    Summable (fun k : ℕ ↦ ((1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) ^ 2) ∧
      (∑' k : ℕ, ((1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) ^ 2) ≤ 1 / (3 * (T : ℝ) ^ 3) := by
  have h := summable_and_tsum_le_of_telescope
    (fun k ↦ ((1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) ^ 2) (fun k ↦ 1 / (3 * ((T + k : ℕ) : ℝ) ^ 3))
    (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) fun k ↦ by
      set a : ℝ := ((T + k : ℕ) : ℝ); have ha : 0 < a := by dsimp [a]; positivity
      rw [show ((T + 1 + k : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring,
        show ((T + (k + 1) : ℕ) : ℝ) = a + 1 by dsimp [a]; push_cast; ring]
      have hdiff : (1 / (3 * a ^ 3) - 1 / (3 * (a + 1) ^ 3)) - ((1 / (a + 1)) ^ 2) ^ 2 =
          (6 * a ^ 2 + 4 * a + 1) / (3 * a ^ 3 * (a + 1) ^ 4) := by
        field_simp [ha.ne', (by positivity : a + 1 ≠ 0)]; ring
      linarith [show 0 ≤ (6 * a ^ 2 + 4 * a + 1) / (3 * a ^ 3 * (a + 1) ^ 4) by positivity]
  simpa using h

private lemma abs_tsum_le_of_norm_le (u a b : ℕ → ℝ) {C B : ℝ} (hC : 0 ≤ C)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) (hu : ∀ k, ‖u k‖ ≤ C * (a k * b k))
    (ha : Summable fun k ↦ (a k) ^ 2) (ha_le : (∑' k, (a k) ^ 2) ≤ 1 / 2)
    (hb : Summable fun k ↦ (b k) ^ 2) (hb_le : (∑' k, (b k) ^ 2) ≤ B) :
    |∑' k, u k| ≤ C * Real.sqrt ((1 / 2) * B) := by
  have hrange (N : ℕ) : ∑ k ∈ Finset.range N, a k * b k ≤
      Real.sqrt (∑' k, (a k) ^ 2) * Real.sqrt (∑' k, (b k) ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) a b).trans (mul_le_mul
      (Real.sqrt_le_sqrt (ha.sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_le_sqrt (hb.sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hab_sum := summable_of_sum_range_le (fun k ↦ mul_nonneg (ha0 k) (hb0 k)) hrange
  have hab_le := Real.tsum_le_of_sum_range_le (fun k ↦ mul_nonneg (ha0 k) (hb0 k)) hrange
  have hu_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu (hab_sum.mul_left C)
  have h1 : |∑' k, u k| ≤ C * ∑' k, a k * b k :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hu_sum)
      (by rw [← tsum_mul_left]; exact Summable.tsum_le_tsum hu hu_sum (hab_sum.mul_left C))
  have h2 : Real.sqrt (∑' k, (a k) ^ 2) * Real.sqrt (∑' k, (b k) ^ 2) ≤ Real.sqrt ((1 / 2) * B) :=
    (mul_le_mul (Real.sqrt_le_sqrt ha_le) (Real.sqrt_le_sqrt hb_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.sqrt_mul (by norm_num) B).symm
  exact h1.trans (mul_le_mul_of_nonneg_left (hab_le.trans h2) hC)

private lemma four_sub_div_sq_pos {T m : ℕ} (hmT : m < 2 * T) :
    0 < 4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2 := by
  have hT0 : 0 < T := by omega
  have hT_pos : 0 < (T : ℝ) ^ 2 := by positivity
  have hm_lt : (m : ℝ) < 2 * (T : ℝ) := by exact_mod_cast hmT
  rw [sub_pos, div_lt_iff₀ hT_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma abs_odd_kernel_le {T m : ℕ} (hmT : m < 2 * T) (n : ℕ) (hn : T + 1 ≤ n) (θ : ℝ) :
    |(-1 : ℝ) ^ n * Real.sin θ / ((m : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2)| ≤
      (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) * (1 / (n : ℝ)) ^ 2 := by
  have hT0 : 0 < T := by omega
  have hTR : 0 < (T : ℝ) := by positivity
  have hn_ge : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : T ≤ n)
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hTR hn_ge
  have h2 : 1 ≤ (n : ℝ) ^ 2 / (T : ℝ) ^ 2 := (one_le_div (by positivity)).mpr (by nlinarith)
  have hle : (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2) * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    linarith [le_mul_of_one_le_right (sq_nonneg (m : ℝ)) h2,
      show (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        4 * (n : ℝ) ^ 2 - (m : ℝ) ^ 2 * ((n : ℝ) ^ 2 / (T : ℝ) ^ 2) by ring]
  have hp := mul_pos (four_sub_div_sq_pos hmT) (by positivity : 0 < (n : ℝ) ^ 2)
  have hpos := lt_of_lt_of_le hp hle
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_neg (by linarith : (m : ℝ) ^ 2 - 4 * (n : ℝ) ^ 2 < 0), neg_sub, div_pow, one_pow,
    show (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) * (1 / (n : ℝ) ^ 2) =
      1 / ((4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2) * (n : ℝ) ^ 2) by
        rw [one_div_mul_one_div]]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) hpos.le).trans
    (one_div_le_one_div_of_le hp hle)

/-- Cauchy–Schwarz tail bound for the truncated cosine Fourier series of `zeroExtendIcc f`. -/
theorem abs_tsum_cosCoeff1_tail_le {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {T : ℕ} (hT : 1 ≤ T) {m : ℕ} (_hm1 : 1 ≤ m) (hmT : m < 2 * T) :
    |(2 * (m : ℝ) / Real.pi) *
        ∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * (m : ℝ) / 2) /
          ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * cosCoeff1 f (T + 1 + k)| ≤
      (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (2 * (m : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3))) := by
  let C : ℝ := 1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)
  have hC_pos : 0 < C := one_div_pos.mpr (four_sub_div_sq_pos hmT)
  obtain ⟨hE_sum, _⟩ := summable_and_tsum_energy_tail hf T
  obtain ⟨hb_sum, hb_le⟩ := tsum_inv_pow_four_tail_le hT
  have htsum := abs_tsum_le_of_norm_le
    (fun k ↦ ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * (m : ℝ) / 2) /
      ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * cosCoeff1 f (T + 1 + k))
    (fun k ↦ |cosCoeff1 f (T + 1 + k)|) (fun k ↦ (1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) hC_pos.le
    (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hk := mul_le_mul_of_nonneg_right
        (abs_odd_kernel_le hmT (T + 1 + k) (by omega) (Real.pi * (m : ℝ) / 2))
        (abs_nonneg (cosCoeff1 f (T + 1 + k)))
      dsimp [C]; linarith [show (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (|cosCoeff1 f (T + 1 + k)| * (1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) =
        ((1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) * (1 / ((T + 1 + k : ℕ) : ℝ)) ^ 2) *
        |cosCoeff1 f (T + 1 + k)| by ring])
    (by simp_rw [sq_abs]; exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)) hE_sum)
    (by simpa [sq_abs] using tsum_cosCoeff1_sq_tail_le_half hf T) hb_sum hb_le
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) / Real.pi)]
  refine (mul_le_mul_of_nonneg_left htsum (by positivity)).trans_eq ?_
  rw [show (1 / 2 : ℝ) * (1 / (3 * (T : ℝ) ^ 3)) = 1 / (6 * (T : ℝ) ^ 3) by ring,
    Real.sqrt_div zero_le_one, Real.sqrt_one]; dsimp [C]; ring

/-- Cauchy–Schwarz tail bound for the truncated sine Fourier series of `zeroExtendIcc f`. -/
theorem abs_tsum_sinCoeff1_tail_le {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {T : ℕ} (hT : 1 ≤ T) {m : ℕ} (_hm1 : 1 ≤ m) (hmT : m < 2 * T) :
    |(4 / Real.pi) *
        ∑' k : ℕ, (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
          Real.sin (Real.pi * (m : ℝ) / 2) /
          ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (T + 1 + k)| ≤
      (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (4 / (Real.pi * Real.sqrt (2 * (T : ℝ)))) := by
  let C : ℝ := 1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)
  have hC_pos : 0 < C := one_div_pos.mpr (four_sub_div_sq_pos hmT)
  obtain ⟨hE_sum, _⟩ := summable_and_tsum_energy_tail hf T
  obtain ⟨hb_sum, hb_le⟩ := tsum_inv_sq_tail_le hT
  have htsum := abs_tsum_le_of_norm_le
    (fun k ↦ (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
      Real.sin (Real.pi * (m : ℝ) / 2) /
      ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (T + 1 + k))
    (fun k ↦ |sinCoeff1 f (T + 1 + k)|) (fun k ↦ 1 / ((T + 1 + k : ℕ) : ℝ)) hC_pos.le
    (fun _ ↦ abs_nonneg _) (fun _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _))
    (fun k ↦ by
      set n : ℝ := ((T + 1 + k : ℕ) : ℝ); have hn_pos : 0 < n := by dsimp [n]; positivity
      rw [Real.norm_eq_abs, show n * (-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * (m : ℝ) / 2) /
          ((m : ℝ) ^ 2 - 4 * n ^ 2) * sinCoeff1 f (T + 1 + k) =
        n * ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * (m : ℝ) / 2) /
          ((m : ℝ) ^ 2 - 4 * n ^ 2)) * sinCoeff1 f (T + 1 + k) by ring,
        abs_mul, abs_mul, abs_of_pos hn_pos]
      have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_odd_kernel_le hmT (T + 1 + k) (by omega) (Real.pi * (m : ℝ) / 2)) hn_pos.le)
        (abs_nonneg (sinCoeff1 f (T + 1 + k)))
      dsimp [C]; linarith [show n * ((1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) * (1 / n) ^ 2) *
          |sinCoeff1 f (T + 1 + k)| =
        (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) * (|sinCoeff1 f (T + 1 + k)| * (1 / n)) by
          field_simp [hn_pos.ne']])
    (by simp_rw [sq_abs]; exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          (fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)) hE_sum)
    (by simpa [sq_abs] using tsum_sinCoeff1_sq_tail_le_half hf T) hb_sum hb_le
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / Real.pi)]
  refine (mul_le_mul_of_nonneg_left htsum (by positivity)).trans_eq ?_
  rw [show (1 / 2 : ℝ) * (1 / (T : ℝ)) = 1 / (2 * (T : ℝ)) by ring,
    Real.sqrt_div zero_le_one, Real.sqrt_one]; dsimp [C]; ring

/-- Finite-plus-tail truncation split for `cosCoeff2 (zeroExtendIcc f) m` at odd `m`. -/
theorem cosCoeff2_zeroExtendIcc_odd_split {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) (T : ℕ) : cosCoeff2 (zeroExtendIcc f) m =
      (2 * (m : ℝ) / Real.pi) *
        (∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * (m : ℝ) / 2) /
          ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * cosCoeff1 f (T + 1 + k)) +
      (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        (1 / (2 * (m : ℝ) ^ 2) + ∑ k ∈ Finset.Icc 1 T,
          ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * cosCoeff1 f k) := by
  rw [cosCoeff2_zeroExtendIcc_odd hf hm,
    tsum_eq_zero_add_sum_Icc_add_tail (summable_cosCoeff2_zeroExtendIcc_odd hf hm) T]
  simp only [pow_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero, cosCoeff1_zero_of_admissible hf]
  rw [mul_add, show (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
      (∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) /
        ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * cosCoeff1 f (T + 1 + k)) =
    (2 * (m : ℝ) / Real.pi) *
      (∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * (m : ℝ) / 2) /
        ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * cosCoeff1 f (T + 1 + k)) by
      rw [show 2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi =
        (2 * (m : ℝ) / Real.pi) * Real.sin (Real.pi * (m : ℝ) / 2) by ring, mul_assoc]
      congr 1; rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring,
    show (1 : ℝ) / (m : ℝ) ^ 2 * (1 / 2) = 1 / (2 * (m : ℝ) ^ 2) by ring, add_comm]

/-- Finite-plus-tail truncation split for `sinCoeff2 (zeroExtendIcc f) m` at odd `m`. -/
theorem sinCoeff2_zeroExtendIcc_odd_split {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {m : ℕ} (hm : Odd m) (T : ℕ) : sinCoeff2 (zeroExtendIcc f) m =
      (4 / Real.pi) *
        (∑' k : ℕ, (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
          Real.sin (Real.pi * (m : ℝ) / 2) /
          ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (T + 1 + k)) +
      (4 / Real.pi) * ∑ k ∈ Finset.Icc 1 T,
        (((k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) /
          ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * sinCoeff1 f k := by
  rw [sinCoeff2_zeroExtendIcc_odd hf hm,
    tsum_eq_zero_add_sum_Icc_add_tail (summable_sinCoeff2_zeroExtendIcc_odd hf hm) T]
  simp only [↓reduceIte, zero_add]
  rw [mul_add, show (4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
      ∑ k ∈ Finset.Icc 1 T, (if k = 0 then (0 : ℝ)
        else ((k : ℝ) * (-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * sinCoeff1 f k) =
    (4 / Real.pi) * ∑ k ∈ Finset.Icc 1 T,
      (((k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) /
        ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * sinCoeff1 f k by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; ring,
    show (4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
      (∑' k : ℕ, if T + 1 + k = 0 then (0 : ℝ)
        else (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) /
          ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (T + 1 + k)) =
    (4 / Real.pi) *
      (∑' k : ℕ, (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
        Real.sin (Real.pi * (m : ℝ) / 2) /
        ((m : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (T + 1 + k)) by
      rw [show 4 * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi =
        (4 / Real.pi) * Real.sin (Real.pi * (m : ℝ) / 2) by ring, mul_assoc]
      congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; ring, add_comm]

/-- Sign evaluation `sin(π (2 m - 1) / 2) = (-1)^(m + 1)` for `1 ≤ m`. -/
theorem sin_pi_mul_two_mul_sub_one_div_two {m : ℕ} (hm : 1 ≤ m) :
    Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) = (-1 : ℝ) ^ (m + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
    show Real.pi * ((2 * r + 1 : ℕ) : ℝ) / 2 = Real.pi / 2 + (r : ℝ) * Real.pi by push_cast; ring,
    sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, show r + 1 + 1 = r + 2 by omega,
    pow_add, sq]; ring

end Papers.arxiv_2201_05704
