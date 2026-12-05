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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Core Definitions, Escape Loci, and Symmetries for Generalized McMullen Maps

This module formalizes the core dynamical objects, escape-radius and escape-annulus bounds, and
dynamical and parameter-plane symmetries for the family of generalized McMullen rational maps
$$R_{n,a,c}(z) = z^n + \frac{a}{z^n} + c$$
studied by Boyd and Mitchell (`arXiv:2206.10102v3`).

## Main declarations

- `Papers.arxiv_2206_10102.genMcMullen`: the generalized McMullen map
  $z \mapsto z^n + a / z^n + c$.
- `Papers.arxiv_2206_10102.sqrtC`, `Papers.arxiv_2206_10102.nthRootC`: principal complex
  square root and $n$-th root extended by $0$ at the origin.
- `Papers.arxiv_2206_10102.critPt`, `Papers.arxiv_2206_10102.critValPlus`,
  `Papers.arxiv_2206_10102.critValMinus`: the $2n$ critical points of $R_{n,a,c}$ and the two
  critical values $v_\pm = c \pm 2\sqrt{a}$.
- `Papers.arxiv_2206_10102.involution`, `Papers.arxiv_2206_10102.genMcMullen_involution`: the
  involution $h_a(z) = a^{1/n} / z$ and invariance $R_{n,a,c}(h_a(z)) = R_{n,a,c}(z)$.
- `Papers.arxiv_2206_10102.escapingSet`, `Papers.arxiv_2206_10102.filledJuliaSet`,
  `Papers.arxiv_2206_10102.boundednessLocusA`, `Papers.arxiv_2206_10102.boundednessLocusC`,
  `Papers.arxiv_2206_10102.openDisc`, `Papers.arxiv_2206_10102.annulus`: escaping set
  (accounting for preimages of the pole $0$), filled Julia set, $a$-plane and $c$-plane boundedness
  loci, open discs $\mathbb{D}(z_0, r)$, and open concentric annuli $\mathbb{A}(r, R)$.

## Source correspondence

Corresponds to `Boyd_Mitchell_arxiv_June_2023.tex` (`arXiv:2206.10102v3`), Section 2 (Preliminaries,
Lemma 2.4, and disc/annulus notations): `genMcMullen`, `sqrtC`, `critValPlus`, `critValMinus`,
`nthRootC`, `critPt`, `involution`, `genMcMullen_involution`, `openDisc`, `annulus`, `escapingSet`,
`filledJuliaSet`, `boundednessLocusA`, `boundednessLocusC`.
-/

public section

namespace Papers.arxiv_2206_10102

open Filter Function Metric Set
open scoped ComplexConjugate Topology

/-! ### Generalized McMullen map and principal roots -/

/-- The generalized McMullen map $R_{n,a,c}(z) = z^n + a / z^n + c$ on $\mathbb{C}$. -/
noncomputable def genMcMullen (n : ℕ) (a c z : ℂ) : ℂ :=
  z ^ n + a / z ^ n + c

/-- Definitional unfolding of `genMcMullen`. -/
theorem genMcMullen_def (n : ℕ) (a c z : ℂ) :
    genMcMullen n a c z = z ^ n + a / z ^ n + c := by rfl

/-- When $a = 0$, `genMcMullen n 0 c` reduces to the unicritical polynomial $z \mapsto z^n + c$. -/
@[simp, grind =] theorem genMcMullen_zero_a (n : ℕ) (c z : ℂ) :
    genMcMullen n 0 c z = z ^ n + c := by
  simp [genMcMullen]

/-- Principal complex square root $\sqrt{a} = \exp(\mathrm{Log}(a) / 2)$, with $\sqrt{0} = 0$. -/
noncomputable def sqrtC (a : ℂ) : ℂ :=
  if a = 0 then 0 else Complex.exp (Complex.log a / 2)

/-- Definitional unfolding of `sqrtC`. -/
theorem sqrtC_def (a : ℂ) :
    sqrtC a = if a = 0 then 0 else Complex.exp (Complex.log a / 2) := by rfl

/-- Evaluation of `sqrtC` at $0$. -/
@[simp, grind =] theorem sqrtC_zero : sqrtC 0 = 0 := by
  simp [sqrtC]

/-- Evaluation of `sqrtC` at $1$. -/
@[simp, grind =] theorem sqrtC_one : sqrtC 1 = 1 := by
  simp [sqrtC]

/-- `sqrtC a` vanishes if and only if $a = 0$. -/
@[simp, grind =] theorem sqrtC_eq_zero_iff (a : ℂ) : sqrtC a = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [sqrtC, ha, Complex.exp_ne_zero]

/-- For nonzero $a$, `sqrtC a` is nonzero. -/
theorem sqrtC_ne_zero {a : ℂ} (ha : a ≠ 0) : sqrtC a ≠ 0 :=
  (sqrtC_eq_zero_iff a).not.mpr ha

/-- Squaring `sqrtC a` recovers $a$ for every $a \in \mathbb{C}$. -/
@[simp, grind =] theorem sqrtC_sq (a : ℂ) : (sqrtC a) ^ 2 = a := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [sqrtC, ha, ↓reduceIte, sq, ← Complex.exp_add, add_halves]
    exact Complex.exp_log ha

/-- The norm of `sqrtC a` equals $\sqrt{\lVert a \rVert}$. -/
@[simp, grind =] theorem norm_sqrtC (a : ℂ) : ‖sqrtC a‖ = Real.sqrt ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [sqrtC_def, ite_eq_right ha, Complex.norm_exp]
    have hre : (Complex.log a / 2).re = Real.log ‖a‖ / 2 := by
      simp [Complex.log_re]
    rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    ring_nf

/-- On nonnegative reals, `sqrtC` agrees with `Real.sqrt`. -/
theorem sqrtC_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    sqrtC (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [sqrtC_def, ite_eq_right hr0, ← Complex.ofReal_log hr]
    have hdiv : ((Real.log r : ℂ) / 2) = ((Real.log r / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    ring_nf

/-- On negative reals, `sqrtC r` equals $i \sqrt{-r}$. -/
theorem sqrtC_ofReal_neg {r : ℝ} (hr : r < 0) :
    sqrtC (r : ℂ) = Complex.I * (Real.sqrt (-r) : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have hpos : 0 < -r := neg_pos.mpr hr
  rw [sqrtC_def, ite_eq_right hr0]
  have hlog : Complex.log (r : ℂ) = (Real.log (-r) : ℂ) + Real.pi * Complex.I := by
    rw [Complex.log, Complex.norm_real, Real.norm_of_nonpos hr.le,
      Complex.arg_ofReal_of_neg hr]
  rw [hlog]
  have hsplit : ((Real.log (-r) : ℂ) + Real.pi * Complex.I) / 2 =
      ((Real.log (-r) / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_div_two_mul_I,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  ring_nf

/-- `sqrtC` is complex differentiable at every point of `Complex.slitPlane`. -/
theorem differentiableAt_sqrtC {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ sqrtC a := by
  have hfun : sqrtC =ᶠ[𝓝 a] (fun z ↦ Complex.exp (Complex.log z / 2)) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds ha] with z hz
    rw [sqrtC_def, ite_eq_right (Complex.slitPlane_ne_zero hz)]
  exact (((Complex.differentiableAt_log ha).div_const 2).cexp).congr_of_eventuallyEq hfun

/-- Polar decomposition $\sqrt{a} = \sqrt{\lVert a \rVert}\, \exp(i\,\mathrm{arg}(a)/2)$ for
$a \ne 0$. -/
theorem sqrtC_eq_polar {a : ℂ} (ha : a ≠ 0) :
    sqrtC a = (Real.sqrt ‖a‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg a / 2)) := by
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [sqrtC_def, ite_eq_right ha]
  have hlog : Complex.log a / 2 =
      ((Real.log ‖a‖ / 2 : ℝ) : ℂ) + Complex.I * (Complex.arg a / 2) := by
    rw [Complex.log]
    push_cast
    ring
  rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  ring_nf

/-! ### Critical values, principal $n$-th root, critical points, and involution -/

/-- The critical value $v_+ = c + 2\sqrt{a}$ of `genMcMullen n a c`. -/
noncomputable def critValPlus (a c : ℂ) : ℂ :=
  c + 2 * sqrtC a

/-- Definitional unfolding of `critValPlus`. -/
theorem critValPlus_def (a c : ℂ) : critValPlus a c = c + 2 * sqrtC a := by rfl

/-- The critical value $v_- = c - 2\sqrt{a}$ of `genMcMullen n a c`. -/
noncomputable def critValMinus (a c : ℂ) : ℂ :=
  c - 2 * sqrtC a

/-- Definitional unfolding of `critValMinus`. -/
theorem critValMinus_def (a c : ℂ) : critValMinus a c = c - 2 * sqrtC a := by rfl

/-- At $a = 0$, `critValPlus 0 c` equals $c$. -/
@[simp, grind =] theorem critValPlus_zero_left (c : ℂ) : critValPlus 0 c = c := by
  simp [critValPlus]

/-- At $a = 0$, `critValMinus 0 c` equals $c$. -/
@[simp, grind =] theorem critValMinus_zero_left (c : ℂ) : critValMinus 0 c = c := by
  simp [critValMinus]

/-- Principal complex $n$-th root $a^{1/n} = \exp(\mathrm{Log}(a) / n)$, with $0^{1/n} = 0$. -/
noncomputable def nthRootC (n : ℕ) (a : ℂ) : ℂ :=
  if a = 0 then 0 else Complex.exp (Complex.log a / n)

/-- Definitional unfolding of `nthRootC`. -/
theorem nthRootC_def (n : ℕ) (a : ℂ) :
    nthRootC n a = if a = 0 then 0 else Complex.exp (Complex.log a / n) := by rfl

/-- Evaluation of `nthRootC n` at $0$. -/
@[simp, grind =] theorem nthRootC_zero_right (n : ℕ) : nthRootC n 0 = 0 := by
  simp [nthRootC]

/-- `nthRootC n a` vanishes if and only if $a = 0$. -/
@[simp, grind =] theorem nthRootC_eq_zero_iff (n : ℕ) (a : ℂ) :
    nthRootC n a = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [nthRootC, ha, Complex.exp_ne_zero]

/-- Raising `nthRootC n a` to the $n$-th power recovers $a$ when $n \ne 0$. -/
@[simp, grind =] theorem nthRootC_pow {n : ℕ} (hn : n ≠ 0) (a : ℂ) :
    (nthRootC n a) ^ n = a := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hn]
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [nthRootC_def, ite_eq_right ha, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hnC,
      Complex.exp_log ha]

/-- For $n \ne 0$, the norm of `nthRootC n a` equals $\lVert a \rVert^{1/n}$. -/
@[simp, grind =] theorem norm_nthRootC {n : ℕ} (hn : n ≠ 0) (a : ℂ) :
    ‖nthRootC n a‖ = ‖a‖ ^ ((1 : ℝ) / n) := by
  by_cases ha : a = 0
  · have hnR : ((n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
    simp [ha, Real.zero_rpow hnR]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [nthRootC_def, ite_eq_right ha, Complex.norm_exp]
    have hre : (Complex.log a / (n : ℂ)).re = Real.log ‖a‖ * ((1 : ℝ) / n) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.log_re, mul_one_div]
    rw [hre, Real.rpow_def_of_pos hpos]

/-- On nonnegative reals and $n \ne 0$, `nthRootC n` agrees with the real $n$-th root. -/
theorem nthRootC_ofReal_nonneg {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    nthRootC n (r : ℂ) = ((r ^ ((1 : ℝ) / n) : ℝ) : ℂ) := by
  rcases hr.eq_or_lt with rfl | hpos
  · have hnR : ((n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
    simp [Real.zero_rpow hnR]
  · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [nthRootC_def, ite_eq_right hr0, ← Complex.ofReal_log hr]
    have hdiv : (Real.log r : ℂ) / (n : ℂ) = ((Real.log r * ((1 : ℝ) / n) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiv, ← Complex.ofReal_exp, Real.rpow_def_of_pos hpos]

/-- The $k$-th critical point $\exp((\mathrm{Log}(a) + 2\pi i k) / (2n))$ of `genMcMullen n a c`,
extended by $0$ when $a = 0$. -/
noncomputable def critPt (n : ℕ) (a : ℂ) (k : ℕ) : ℂ :=
  if a = 0 then 0
  else Complex.exp ((Complex.log a + 2 * Real.pi * Complex.I * (k : ℂ)) / (2 * n))

/-- Definitional unfolding of `critPt`. -/
theorem critPt_def (n : ℕ) (a : ℂ) (k : ℕ) :
    critPt n a k = if a = 0 then 0
      else Complex.exp ((Complex.log a + 2 * Real.pi * Complex.I * (k : ℂ)) / (2 * n)) := by rfl

/-- At $a = 0$, `critPt n 0 k` vanishes. -/
@[simp, grind =] theorem critPt_zero_a (n k : ℕ) : critPt n 0 k = 0 := by
  simp [critPt]

/-- `critPt n a k` vanishes if and only if $a = 0$. -/
@[simp, grind =] theorem critPt_eq_zero_iff (n : ℕ) (a : ℂ) (k : ℕ) :
    critPt n a k = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [critPt, ha, Complex.exp_ne_zero]

/-- For nonzero $a$, every critical point `critPt n a k` is nonzero. -/
theorem critPt_ne_zero (n : ℕ) {a : ℂ} (ha : a ≠ 0) (k : ℕ) : critPt n a k ≠ 0 :=
  (critPt_eq_zero_iff n a k).not.mpr ha

/-- Raising `critPt n a k` to the $n$-th power yields $(-1)^k \sqrt{a}$ when $n \ne 0$. -/
theorem critPt_pow {n : ℕ} (hn : n ≠ 0) (a : ℂ) (k : ℕ) :
    (critPt n a k) ^ n = (-1) ^ k * sqrtC a := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hn]
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [critPt_def, ite_eq_right ha, sqrtC_def, ite_eq_right ha, ← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * ((Complex.log a + 2 * Real.pi * Complex.I * (k : ℂ)) / (2 * n)) =
        (k : ℂ) * (Real.pi * Complex.I) + Complex.log a / 2 := by
      field_simp [hnC]
      ring
    rw [hmul, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- Every `critPt n a k` satisfies `(critPt n a k) ^ (2 * n) = a` when $n \ne 0$. -/
@[simp, grind =] theorem critPt_pow_two_mul {n : ℕ} (hn : n ≠ 0) (a : ℂ) (k : ℕ) :
    (critPt n a k) ^ (2 * n) = a := by
  rw [mul_comm 2 n, pow_mul, critPt_pow hn, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  simp [sqrtC_sq]

/-- For $n \ne 0$, the norm of `critPt n a k` equals $\lVert a \rVert^{1/(2n)}$. -/
@[simp, grind =] theorem norm_critPt {n : ℕ} (hn : n ≠ 0) (a : ℂ) (k : ℕ) :
    ‖critPt n a k‖ = ‖a‖ ^ ((1 : ℝ) / (2 * n)) := by
  by_cases ha : a = 0
  · have h2n : ((n : ℝ))⁻¹ * 2⁻¹ ≠ 0 := by positivity
    simp [ha, Real.zero_rpow h2n]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [critPt_def, ite_eq_right ha, Complex.norm_exp]
    have h2nR : (2 * (n : ℂ)) = ((2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hre : ((Complex.log a + 2 * Real.pi * Complex.I * (k : ℂ)) / (2 * n)).re =
        Real.log ‖a‖ * ((1 : ℝ) / (2 * n)) := by
      rw [h2nR, Complex.div_ofReal_re]
      have him : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)).re = 0 := by
        have hcast : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hcast, Complex.mul_re]
        simp
      rw [Complex.add_re, Complex.log_re, him, add_zero, mul_one_div]
    rw [hre, Real.rpow_def_of_pos hpos]

/-- Complex derivative of `genMcMullen n a c` at any nonzero point $z \ne 0$. -/
theorem hasDerivAt_genMcMullen (n : ℕ) (a c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (genMcMullen n a c) ((n : ℂ) * z ^ (n - 1) - (n : ℂ) * a / z ^ (n + 1)) z := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hconst : genMcMullen 0 a c = fun _ ↦ 1 + a + c := by
      ext w; simp [genMcMullen]
    rw [hconst]
    simpa using hasDerivAt_const z (1 + a + c)
  · have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z := hasDerivAt_pow n z
    have h2 : HasDerivAt (fun w : ℂ ↦ a / w ^ n) (-((n : ℂ) * a / z ^ (n + 1))) z := by
      have hinv := (hasDerivAt_pow n z).inv hzn
      have hmul : HasDerivAt (fun w : ℂ ↦ a * (w ^ n)⁻¹)
          (a * (-((n : ℂ) * z ^ (n - 1)) / (z ^ n) ^ 2)) z := hinv.const_mul a
      have hfn : (fun w : ℂ ↦ a / w ^ n) = (fun w : ℂ ↦ a * (w ^ n)⁻¹) := by
        ext w; rw [div_eq_mul_inv]
      have hval : a * (-((n : ℂ) * z ^ (n - 1)) / (z ^ n) ^ 2) =
          -((n : ℂ) * a / z ^ (n + 1)) := by
        have hexp : z ^ (n - 1) * z ^ (n + 1) = (z ^ n) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          congr 1
          omega
        have hz1 : z ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hz
        field_simp [hzn, hz1]
        rw [mul_assoc, hexp]
      rw [hfn, ← hval]
      exact hmul
    have hsum : HasDerivAt (fun w : ℂ ↦ w ^ n + a / w ^ n + c)
        ((n : ℂ) * z ^ (n - 1) - (n : ℂ) * a / z ^ (n + 1)) z := by
      simpa only [Pi.add_apply, sub_eq_add_neg] using (h1.add h2).add_const c
    exact hsum

/-- Formula for `deriv (genMcMullen n a c) z` at any $z \ne 0$. -/
theorem deriv_genMcMullen (n : ℕ) (a c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (genMcMullen n a c) z = (n : ℂ) * z ^ (n - 1) - (n : ℂ) * a / z ^ (n + 1) :=
  (hasDerivAt_genMcMullen n a c hz).deriv

/-- `genMcMullen n a c` is complex differentiable at every nonzero point $z \ne 0$. -/
theorem differentiableAt_genMcMullen (n : ℕ) (a c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (genMcMullen n a c) z :=
  (hasDerivAt_genMcMullen n a c hz).differentiableAt

/-- For $n \ne 0$ and $z \ne 0$, the derivative of `genMcMullen n a c` at $z$ vanishes if and only
if $z^{2n} = a$. -/
theorem deriv_genMcMullen_eq_zero_iff {n : ℕ} (hn : n ≠ 0) (a c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    deriv (genMcMullen n a c) z = 0 ↔ z ^ (2 * n) = a := by
  rw [deriv_genMcMullen n a c hz, sub_eq_zero]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hz1 : z ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hz
  rw [eq_div_iff hz1]
  have hexp : z ^ (n - 1) * z ^ (n + 1) = z ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    omega
  constructor
  · intro h
    apply mul_left_cancel₀ hnC
    linear_combination h - (n : ℂ) * hexp
  · intro h
    linear_combination (n : ℂ) * hexp + (n : ℂ) * h

/-- Every critical point `critPt n a k` is a zero of `deriv (genMcMullen n a c)` when $n \ne 0$ and
$a \ne 0$. -/
@[simp, grind =] theorem deriv_genMcMullen_critPt {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (c : ℂ) (k : ℕ) :
    deriv (genMcMullen n a c) (critPt n a k) = 0 :=
  (deriv_genMcMullen_eq_zero_iff hn a c (critPt_ne_zero n ha k)).mpr (critPt_pow_two_mul hn a k)

/-- Even-indexed critical points `critPt n a (2 * k)` map to `critValPlus a c` when $n \ne 0$. -/
@[simp, grind =] theorem genMcMullen_critPt_even {n : ℕ} (hn : n ≠ 0) (a c : ℂ) (k : ℕ) :
    genMcMullen n a c (critPt n a (2 * k)) = critValPlus a c := by
  rw [genMcMullen_def, critValPlus_def, critPt_pow hn]
  have heven : ((-1 : ℂ) ^ (2 * k)) = 1 := by simp [pow_mul]
  rw [heven, one_mul]
  by_cases ha : a = 0
  · simp [ha]
  · have hs : sqrtC a ≠ 0 := sqrtC_ne_zero ha
    have hdiv : a / sqrtC a = sqrtC a := by
      rw [div_eq_iff hs, ← sq, sqrtC_sq]
    rw [hdiv]
    ring

/-- Odd-indexed critical points `critPt n a (2 * k + 1)` map to `critValMinus a c` when
$n \ne 0$. -/
@[simp, grind =] theorem genMcMullen_critPt_odd {n : ℕ} (hn : n ≠ 0) (a c : ℂ) (k : ℕ) :
    genMcMullen n a c (critPt n a (2 * k + 1)) = critValMinus a c := by
  rw [genMcMullen_def, critValMinus_def, critPt_pow hn]
  have hodd : ((-1 : ℂ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
  rw [hodd, neg_one_mul]
  by_cases ha : a = 0
  · simp [ha]
  · have hs : sqrtC a ≠ 0 := sqrtC_ne_zero ha
    have hdiv : a / (-sqrtC a) = -sqrtC a := by
      rw [div_neg, neg_inj, div_eq_iff hs, ← sq, sqrtC_sq]
    rw [hdiv]
    ring

/-- Each critical-point branch `a ↦ critPt n a k` is complex differentiable on
`Complex.slitPlane`. -/
theorem differentiableAt_critPt (n k : ℕ) {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun w ↦ critPt n w k) a := by
  have hfun : (fun w ↦ critPt n w k) =ᶠ[𝓝 a]
      (fun w ↦ Complex.exp ((Complex.log w + 2 * Real.pi * Complex.I * (k : ℂ)) / (2 * n))) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds ha] with w hw
    rw [critPt_def, ite_eq_right (Complex.slitPlane_ne_zero hw)]
  exact ((((Complex.differentiableAt_log ha).add_const _).div_const _).cexp).congr_of_eventuallyEq
    hfun

/-- The involution $h_a(z) = a^{1/n} / z$ on $\mathbb{C} \setminus \{0\}$. -/
noncomputable def involution (n : ℕ) (a z : ℂ) : ℂ :=
  nthRootC n a / z

/-- Definitional unfolding of `involution`. -/
theorem involution_def (n : ℕ) (a z : ℂ) : involution n a z = nthRootC n a / z := by rfl

/-- For nonzero $a$ and $z$, `involution n a z` is nonzero. -/
theorem involution_ne_zero (n : ℕ) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    involution n a z ≠ 0 :=
  div_ne_zero ((nthRootC_eq_zero_iff n a).not.mpr ha) hz

/-- For $n \ne 0$, the norm of `involution n a z` equals
$\lVert a \rVert^{1/n} / \lVert z \rVert$. -/
@[simp, grind =] theorem norm_involution {n : ℕ} (hn : n ≠ 0) (a z : ℂ) :
    ‖involution n a z‖ = ‖a‖ ^ ((1 : ℝ) / n) / ‖z‖ := by
  rw [involution_def, norm_div, norm_nthRootC hn]

/-- `involution n a` is involutive on $\mathbb{C} \setminus \{0\}$ whenever $a \ne 0$. -/
theorem involution_involution (n : ℕ) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    involution n a (involution n a z) = z := by
  have hr : nthRootC n a ≠ 0 := (nthRootC_eq_zero_iff n a).not.mpr ha
  rw [involution_def, involution_def]
  field_simp [hr, hz]

/-- `genMcMullen n a c` is invariant under `involution n a` on $\mathbb{C} \setminus \{0\}$ for
$n \ne 0$ and $a \ne 0$. -/
theorem genMcMullen_involution {n : ℕ} (hn : n ≠ 0) {a c z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    genMcMullen n a c (involution n a z) = genMcMullen n a c z := by
  have hzn : z ^ n ≠ 0 := pow_ne_zero n hz
  rw [genMcMullen_def, genMcMullen_def, involution_def, div_pow, nthRootC_pow hn]
  field_simp [ha, hzn]
  ring

/-! ### Annuli, escaping set, filled Julia set, and boundedness loci -/

/-- The open disc $\mathbb{D}(z_0, r) = \{z \in \mathbb{C} \mid \lVert z - z_0 \rVert < r\}$,
agreeing with `Metric.ball z₀ r`. -/
noncomputable def openDisc (z₀ : ℂ) (r : ℝ) : Set ℂ :=
  Metric.ball z₀ r

/-- Definitional unfolding of `openDisc` as `Metric.ball`. -/
theorem openDisc_def (z₀ : ℂ) (r : ℝ) : openDisc z₀ r = Metric.ball z₀ r := by rfl

@[simp, grind =] theorem mem_openDisc_iff {z₀ z : ℂ} {r : ℝ} :
    z ∈ openDisc z₀ r ↔ ‖z - z₀‖ < r := by
  rw [openDisc_def, Metric.mem_ball, dist_eq_norm]

/-- The open concentric annulus
$\mathbb{A}(r, R) = \{z \in \mathbb{C} \mid r < \lVert z \rVert < R\}$. -/
def annulus (r R : ℝ) : Set ℂ :=
  {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}

/-- Definitional unfolding of `annulus`. -/
theorem annulus_def (r R : ℝ) : annulus r R = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by rfl

@[simp, grind =] theorem mem_annulus_iff {r R : ℝ} {z : ℂ} :
    z ∈ annulus r R ↔ r < ‖z‖ ∧ ‖z‖ < R := by rfl

/-- Every concentric annulus `annulus r R` is open in $\mathbb{C}$. -/
theorem isOpen_annulus (r R : ℝ) : IsOpen (annulus r R) :=
  (isOpen_Ioi.preimage continuous_norm).inter (isOpen_Iio.preimage continuous_norm)

/-- Every concentric annulus `annulus r R` is bounded in $\mathbb{C}$. -/
theorem isBounded_annulus (r R : ℝ) : Bornology.IsBounded (annulus r R) :=
  (isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun _ hz ↦
    mem_ball_zero_iff.mpr (mem_annulus_iff.mp hz).2

/-- The escaping set of `genMcMullen n a c` on the Riemann sphere, consisting of points whose
forward orbit either hits the pole $0$ in finitely many steps or diverges to $\infty$ in norm. -/
def escapingSet (n : ℕ) (a c : ℂ) : Set ℂ :=
  {z : ℂ | (∃ k : ℕ, (genMcMullen n a c)^[k] z = 0) ∨
    Tendsto (fun k ↦ ‖(genMcMullen n a c)^[k] z‖) atTop atTop}

/-- Definitional unfolding of `escapingSet`. -/
theorem escapingSet_def (n : ℕ) (a c : ℂ) :
    escapingSet n a c = {z : ℂ | (∃ k : ℕ, (genMcMullen n a c)^[k] z = 0) ∨
      Tendsto (fun k ↦ ‖(genMcMullen n a c)^[k] z‖) atTop atTop} := by rfl

@[simp, grind =] theorem mem_escapingSet_iff {n : ℕ} {a c z : ℂ} :
    z ∈ escapingSet n a c ↔ (∃ k : ℕ, (genMcMullen n a c)^[k] z = 0) ∨
      Tendsto (fun k ↦ ‖(genMcMullen n a c)^[k] z‖) atTop atTop := by rfl

/-- The filled Julia set of `genMcMullen n a c`, defined as the complement of
`escapingSet n a c`. -/
def filledJuliaSet (n : ℕ) (a c : ℂ) : Set ℂ :=
  (escapingSet n a c)ᶜ

/-- Definitional unfolding of `filledJuliaSet`. -/
theorem filledJuliaSet_def (n : ℕ) (a c : ℂ) :
    filledJuliaSet n a c = (escapingSet n a c)ᶜ := by rfl

@[simp, grind =] theorem mem_filledJuliaSet_iff {n : ℕ} {a c z : ℂ} :
    z ∈ filledJuliaSet n a c ↔ z ∉ escapingSet n a c := by rfl

/-- No forward iterate of a point in `filledJuliaSet n a c` equals the pole $0$. -/
theorem iterate_ne_zero_of_mem_filledJuliaSet {n : ℕ} {a c z : ℂ}
    (hz : z ∈ filledJuliaSet n a c) (k : ℕ) : (genMcMullen n a c)^[k] z ≠ 0 :=
  fun hk ↦ hz (Or.inl ⟨k, hk⟩)

/-- For $z \ne 0$, `genMcMullen n a c z` escapes if and only if $z$ escapes. -/
theorem genMcMullen_mem_escapingSet_iff {n : ℕ} {a c z : ℂ} (hz : z ≠ 0) :
    genMcMullen n a c z ∈ escapingSet n a c ↔ z ∈ escapingSet n a c := by
  simp only [mem_escapingSet_iff]
  constructor
  · rintro (⟨k, hk⟩ | ht)
    · exact Or.inl ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩
    · refine Or.inr ?_
      rw [← tendsto_add_atTop_iff_nat 1]
      simpa only [iterate_succ_apply] using ht
  · rintro (⟨k, hk⟩ | ht)
    · cases k with
      | zero => exact absurd hk hz
      | succ k => exact Or.inl ⟨k, by simpa only [iterate_succ_apply] using hk⟩
    · refine Or.inr ?_
      have ht' := (tendsto_add_atTop_iff_nat 1).mpr ht
      simpa only [iterate_succ_apply] using ht'

/-- For $z \ne 0$, `genMcMullen n a c z` lies in `filledJuliaSet n a c` if and only if $z$ does. -/
theorem genMcMullen_mem_filledJuliaSet_iff {n : ℕ} {a c z : ℂ} (hz : z ≠ 0) :
    genMcMullen n a c z ∈ filledJuliaSet n a c ↔ z ∈ filledJuliaSet n a c := by
  simp only [mem_filledJuliaSet_iff, genMcMullen_mem_escapingSet_iff hz]

/-- The filled Julia set of `genMcMullen n a c` is invariant under the involution $h_a$ on
$\mathbb{C} \setminus \{0\}$ whenever $n \ne 0$ and $a \ne 0$. -/
theorem involution_mem_filledJuliaSet_iff {n : ℕ} (hn : n ≠ 0) {a c z : ℂ} (ha : a ≠ 0)
    (hz : z ≠ 0) :
    involution n a z ∈ filledJuliaSet n a c ↔ z ∈ filledJuliaSet n a c := by
  rw [← genMcMullen_mem_filledJuliaSet_iff (involution_ne_zero n ha hz),
    genMcMullen_involution hn ha hz, genMcMullen_mem_filledJuliaSet_iff hz]

/-- If the forward orbit of $z$ under `genMcMullen n a c` remains inside a bounded set `U'` not
containing $0$, then $z \in \mathrm{filledJuliaSet}(n, a, c)$. -/
theorem mem_filledJuliaSet_of_forall_mem_bounded {n : ℕ} {a c z : ℂ} {U' : Set ℂ}
    (hbdd : Bornology.IsBounded U') (h0 : (0 : ℂ) ∉ U')
    (horbit : ∀ k : ℕ, (genMcMullen n a c)^[k] z ∈ U') :
    z ∈ filledJuliaSet n a c := by
  rw [mem_filledJuliaSet_iff, mem_escapingSet_iff]
  rintro (⟨k, hk⟩ | ht)
  · exact h0 (hk ▸ horbit k)
  · obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht (C + 1)).exists
    have hle : ‖(genMcMullen n a c)^[k] z‖ ≤ C := by
      simpa only [mem_closedBall, dist_zero_right] using hC (horbit k)
    linarith

/-- The $a$-plane boundedness locus of `genMcMullen n a c`, consisting of nonzero parameters
$a \in \mathbb{C} \setminus \{0\}$ for which at least one critical value $v_+$ or $v_-$ lies in the
filled Julia set. -/
def boundednessLocusA (n : ℕ) (c : ℂ) : Set ℂ :=
  {a : ℂ | a ≠ 0 ∧ (critValPlus a c ∈ filledJuliaSet n a c ∨
    critValMinus a c ∈ filledJuliaSet n a c)}

/-- Definitional unfolding of `boundednessLocusA`. -/
theorem boundednessLocusA_def (n : ℕ) (c : ℂ) :
    boundednessLocusA n c = {a : ℂ | a ≠ 0 ∧ (critValPlus a c ∈ filledJuliaSet n a c ∨
      critValMinus a c ∈ filledJuliaSet n a c)} := by rfl

@[simp, grind =] theorem mem_boundednessLocusA_iff {n : ℕ} {a c : ℂ} :
    a ∈ boundednessLocusA n c ↔ a ≠ 0 ∧ (critValPlus a c ∈ filledJuliaSet n a c ∨
      critValMinus a c ∈ filledJuliaSet n a c) := by rfl

/-- The $c$-plane boundedness locus of `genMcMullen n a c`, consisting of parameters
$c \in \mathbb{C}$ for which at least one critical value $v_+$ or $v_-$ lies in the filled Julia
set. -/
def boundednessLocusC (n : ℕ) (a : ℂ) : Set ℂ :=
  {c : ℂ | critValPlus a c ∈ filledJuliaSet n a c ∨ critValMinus a c ∈ filledJuliaSet n a c}

/-- Definitional unfolding of `boundednessLocusC`. -/
theorem boundednessLocusC_def (n : ℕ) (a : ℂ) :
    boundednessLocusC n a = {c : ℂ | critValPlus a c ∈ filledJuliaSet n a c ∨
      critValMinus a c ∈ filledJuliaSet n a c} := by rfl

@[simp, grind =] theorem mem_boundednessLocusC_iff {n : ℕ} {a c : ℂ} :
    c ∈ boundednessLocusC n a ↔
      critValPlus a c ∈ filledJuliaSet n a c ∨ critValMinus a c ∈ filledJuliaSet n a c := by rfl

end Papers.arxiv_2206_10102

end
