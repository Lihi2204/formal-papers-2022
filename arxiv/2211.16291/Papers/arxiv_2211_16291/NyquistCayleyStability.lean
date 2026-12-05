module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Papers.arxiv_2211_16291.ClosedLoopDetectability
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Right-Half-Plane Root Counting and Cayley–Nyquist Homotopy Winding Stability

This module develops the Cayley-transform argument principle and Nyquist homotopy machinery used
to prove `arxiv.tex` Section 3 Lemma 3 (`lemma:K_perturbed_still_stable_conditions_old`):

1. `rhpRootCount` counts the open right-half-plane roots (with multiplicity) of a real
   polynomial, characterizes Hurwitz stability when combined with imaginary-axis nonvanishing,
   and satisfies multiplicativity.
2. `cayleyPoly` maps `ℂ[X]` via the Cayley transform `s = (1 + w) / (1 - w)` from `{Re s > 0}`
   onto the open unit disk `{‖w‖ < 1}` and identifies `rhpRootCount` with the unit-circle winding
   number via `TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv`.
3. `cayleyEntry` / `cayleyMatrix` extend strictly proper imaginary-regular transfer matrices
   smoothly across `w = 1` (`s = ∞`), establishing `windingNumber = 0` for
   `w ↦ det (1 - cayleyMatrix F w)` whenever `lInfNorm F < 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Right-Half-Plane Root Count -/

section RHPRootCount

/-- Number of roots of `p : ℝ[X]` in the open right half-plane `{z : ℂ | 0 < z.re}`, counted
with algebraic multiplicity. -/
def rhpRootCount (p : ℝ[X]) : ℕ :=
  ((p.map Complex.ofRealHom).roots.filter (fun z : ℂ ↦ 0 < z.re)).card

theorem rhpRootCount_def (p : ℝ[X]) :
    rhpRootCount p = ((p.map Complex.ofRealHom).roots.filter (fun z : ℂ ↦ 0 < z.re)).card :=
  rfl

theorem rhpRootCount_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    rhpRootCount (p * q) = rhpRootCount p + rhpRootCount q := by
  classical
  have hp' : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp
  have hq' : q.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hq
  simp only [rhpRootCount_def, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hp' hq'),
    Multiset.filter_add, Multiset.card_add]

theorem rhpRootCount_eq_zero_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    rhpRootCount A.charpoly = 0 := by
  classical
  rw [rhpRootCount_def, Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  rw [Multiset.mem_filter] at hz
  have hev : (A.charpoly.map Complex.ofRealHom).eval z = 0 :=
    Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots hz.1)
  have hev' : Polynomial.aeval z A.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hev
  have hlt := Matrix.isHurwitzStable_iff.mp hA z hev'
  linarith [hz.2]

theorem isHurwitzStable_of_rhpRootCount_eq_zero_of_imag_ne_zero {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hrhp : rhpRootCount A.charpoly = 0)
    (him : ∀ ω : ℝ, (A.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0) :
    A.IsHurwitzStable := by
  classical
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hz_map : (A.charpoly.map Complex.ofRealHom).eval z = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz; exact hz
  have hne0 : A.charpoly.map Complex.ofRealHom ≠ 0 :=
    Polynomial.map_ne_zero A.charpoly_monic.ne_zero
  have hmem : z ∈ (A.charpoly.map Complex.ofRealHom).roots :=
    (Polynomial.mem_roots hne0).mpr (Polynomial.IsRoot.def.mpr hz_map)
  have hle : z.re ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hmem_filt : z ∈ (A.charpoly.map Complex.ofRealHom).roots.filter (fun w : ℂ ↦ 0 < w.re) :=
      Multiset.mem_filter.mpr ⟨hmem, hlt⟩
    have hcard_pos : 0 < rhpRootCount A.charpoly := by
      rw [rhpRootCount_def]
      exact Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hmem_filt
    omega
  refine lt_of_le_of_ne hle ?_
  intro hre0
  have hzim : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre0]
  have hev : (A.charpoly.map Complex.ofRealHom).eval (Complex.I * z.im) = 0 := by
    rw [← hzim]; exact hz_map
  exact him z.im hev

end RHPRootCount

/-! ### 2. Cayley Polynomial Transform and Argument Principle -/

section CayleyPolynomial

/-- Cayley-transformed polynomial `(1 - X)^deg(P) * P((1 + X) / (1 - X))` in `ℂ[X]`. -/
def cayleyPoly (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff k) * (1 + Polynomial.X) ^ k * (1 - Polynomial.X) ^ (P.natDegree - k)

theorem cayleyPoly_eval_ne_one (P : ℂ[X]) {w : ℂ} (hw : w ≠ 1) :
    (cayleyPoly P).eval w = (1 - w) ^ P.natDegree * P.eval ((1 + w) / (1 - w)) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  rw [cayleyPoly, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, div_pow]
  have hpow : (1 - w) ^ P.natDegree = (1 - w) ^ k * (1 - w) ^ (P.natDegree - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk_le]
  rw [hpow]
  field_simp [h1w]

theorem cayleyPoly_eval_one (P : ℂ[X]) :
    (cayleyPoly P).eval 1 = P.leadingCoeff * (2 : ℂ) ^ P.natDegree := by
  rw [cayleyPoly, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom,
    Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range P.natDegree,
      (Polynomial.C (P.coeff k) * (1 + Polynomial.X) ^ k *
        (1 - Polynomial.X) ^ (P.natDegree - k)).eval 1 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < P.natDegree := Finset.mem_range.mp hk
    have hpos : 0 < P.natDegree - k := Nat.sub_pos_of_lt hk_lt
    simp [zero_pow hpos.ne']
  rw [hzero, zero_add, Polynomial.leadingCoeff]
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, tsub_self, pow_zero, mul_one]
  ring_nf

theorem cayleyPoly_const (c : ℂ) : cayleyPoly (Polynomial.C c) = Polynomial.C c := by
  simp [cayleyPoly, Polynomial.natDegree_C]

theorem cayleyPoly_linear (a : ℂ) :
    cayleyPoly (Polynomial.X - Polynomial.C a) =
      Polynomial.C (1 + a) * Polynomial.X + Polynomial.C (1 - a) := by
  have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  rw [cayleyPoly, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, tsub_zero, pow_one, tsub_self]
  have hc0 : (Polynomial.X - Polynomial.C a).coeff 0 = -a := by simp
  have hc1 : (Polynomial.X - Polynomial.C a).coeff 1 = 1 := by simp
  rw [hc0, hc1]
  simp only [map_neg, map_add, map_sub, Polynomial.C_1]
  ring

theorem cayleyPoly_mul {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    cayleyPoly (P * Q) = cayleyPoly P * cayleyPoly Q := by
  refine Polynomial.funext fun w ↦ ?_
  by_cases hw : w = 1
  · subst hw
    simp only [Polynomial.eval_mul, cayleyPoly_eval_one, Polynomial.leadingCoeff_mul,
      Polynomial.natDegree_mul hP hQ, pow_add]
    ring
  · simp only [Polynomial.eval_mul, cayleyPoly_eval_ne_one _ hw, Polynomial.natDegree_mul hP hQ,
      pow_add]
    ring

theorem re_cayley_eq_zero_of_mem_sphere {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (hw1 : w ≠ 1) :
    ((1 + w) / (1 - w)).re = 0 := by
  have hnorm : Complex.normSq w = 1 := by
    have h1 : ‖w‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
    rw [Complex.normSq_eq_norm_sq, h1, one_pow]
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have _hden : Complex.normSq (1 - w) ≠ 0 := (Complex.normSq_pos.mpr h1w).ne'
  rw [Complex.div_re]
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 0 := by
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    have hns : w.re * w.re + w.im * w.im = 1 := by
      simpa [Complex.normSq_apply] using hnorm
    linarith
  rw [← add_div, hnum, zero_div]

theorem cayleyPoly_ne_zero_of_sphere {P : ℂ[X]} (hP : P ≠ 0)
    (him : ∀ ω : ℝ, P.eval (Complex.I * ω) ≠ 0) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (cayleyPoly P).eval w ≠ 0 := by
  by_cases hw1 : w = 1
  · subst hw1
    rw [cayleyPoly_eval_one]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ two_ne_zero)
  · rw [cayleyPoly_eval_ne_one P hw1]
    have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
    have hcm : (1 + w) / (1 - w) = Complex.I * (((1 + w) / (1 - w)).im : ℂ) := by
      apply Complex.ext <;> simp [hre0]
    rw [hcm]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hw1))) (him _)

theorem analyticAt_poly_eval (Q : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ Q.eval w) z := by
  classical
  have hfun : (fun w : ℂ ↦ Q.eval w) =
      fun w ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * w ^ i := by
    ext w; exact Polynomial.eval_eq_sum_range w
  rw [hfun]
  refine Finset.analyticAt_fun_sum (Finset.range (Q.natDegree + 1)) fun i _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_id.pow i)

theorem windingNumber_comp_circleMap_mul {f g : ℂ → ℂ}
    (hf_an : ∀ w ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ f w)
    (hg_an : ∀ w ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ g w)
    (hf_ne : ∀ w ∈ sphere (0 : ℂ) 1, f w ≠ 0)
    (hg_ne : ∀ w ∈ sphere (0 : ℂ) 1, g w ≠ 0) :
    TauCeti.Contour.windingNumber ((fun w ↦ f w * g w) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 =
      TauCeti.Contour.windingNumber (f ∘ circleMap 0 1) 0 (2 * Real.pi) 0 +
        TauCeti.Contour.windingNumber (g ∘ circleMap 0 1) 0 (2 * Real.pi) 0 := by
  let γ := circleMap (0 : ℂ) 1
  have hγ : TauCeti.IsPiecewiseC1On γ 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap 0 1).contDiffOn
  have hmem (t : ℝ) : γ t ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one t
  have hfg_an : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), AnalyticAt ℂ (fun w ↦ f w * g w) (γ t) :=
    fun t _ ↦ (hf_an (γ t) (hmem t)).mul (hg_an (γ t) (hmem t))
  have hfg_ne : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), f (γ t) * g (γ t) ≠ 0 :=
    fun t _ ↦ mul_ne_zero (hf_ne (γ t) (hmem t)) (hg_ne (γ t) (hmem t))
  rw [TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv hγ hfg_an hfg_ne,
    TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv hγ
      (fun t _ ↦ hf_an (γ t) (hmem t)) (fun t _ ↦ hf_ne (γ t) (hmem t)),
    TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv hγ
      (fun t _ ↦ hg_an (γ t) (hmem t)) (fun t _ ↦ hg_ne (γ t) (hmem t)),
    ← mul_add]
  have hint_f := TauCeti.Contour.intervalIntegrable_deriv_smul_logDeriv hγ
    (fun t _ ↦ hf_an (γ t) (hmem t)) (fun t _ ↦ hf_ne (γ t) (hmem t))
  have hint_g := TauCeti.Contour.intervalIntegrable_deriv_smul_logDeriv hγ
    (fun t _ ↦ hg_an (γ t) (hmem t)) (fun t _ ↦ hg_ne (γ t) (hmem t))
  have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi),
        deriv γ t • logDeriv (fun w ↦ f w * g w) (γ t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (deriv γ t • logDeriv f (γ t) + deriv γ t • logDeriv g (γ t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [logDeriv_fun_mul (γ t) (hf_ne (γ t) (hmem t)) (hg_ne (γ t) (hmem t))
      (hf_an (γ t) (hmem t)).differentiableAt (hg_an (γ t) (hmem t)).differentiableAt, smul_add]
  rw [hcongr, intervalIntegral.integral_add hint_f hint_g]

private lemma windingNumber_circleMap_sub_center (r : ℂ) (hr : ∀ w ∈ sphere (0 : ℂ) 1, w - r ≠ 0) :
    TauCeti.Contour.windingNumber ((fun w : ℂ ↦ w - r) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 =
      TauCeti.Contour.windingNumber (circleMap 0 1) 0 (2 * Real.pi) r := by
  let γ := circleMap (0 : ℂ) 1
  have hγ : TauCeti.IsPiecewiseC1On γ 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap 0 1).contDiffOn
  have hmem (t : ℝ) : γ t ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one t
  have hne : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), γ t - r ≠ 0 := fun t _ ↦ hr (γ t) (hmem t)
  have hlog : ∀ z : ℂ, logDeriv (fun w : ℂ ↦ w - r) z = (z - r)⁻¹ := fun z ↦ by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  have han : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), AnalyticAt ℂ (fun w : ℂ ↦ w - r) (γ t) :=
    fun _ _ ↦ analyticAt_id.sub analyticAt_const
  rw [TauCeti.Contour.windingNumber_comp_eq_integral_logDeriv hγ han hne,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance (continuous_circleMap 0 1).continuousOn
      (fun t ht ↦ sub_ne_zero.mp (hne t ht))
      ((TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
        (continuous_circleMap 0 1).continuousOn (fun t ht ↦ sub_ne_zero.mp (hne t ht))
        hγ.intervalIntegrable_deriv))]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hlog, smul_eq_mul, mul_comm]

private lemma cayleyPoly_linear_windingNumber {a : ℂ} (him : ∀ ω : ℝ, a ≠ Complex.I * ω) :
    TauCeti.Contour.windingNumber
        ((fun w ↦ (cayleyPoly (Polynomial.X - Polynomial.C a)).eval w) ∘ circleMap 0 1)
        0 (2 * Real.pi) 0 =
      if 0 < a.re then (1 : ℂ) else 0 := by
  have hare : a.re ≠ 0 := by
    intro h0
    apply him a.im
    apply Complex.ext <;> simp [h0]
  by_cases ha1 : a = -1
  · subst ha1
    have hconst : (fun w : ℂ ↦ (cayleyPoly (Polynomial.X - Polynomial.C (-1))).eval w) =
        fun _ ↦ 2 := by
      ext w
      rw [cayleyPoly_linear]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [hconst, Function.comp_def]
    simp [TauCeti.Contour.windingNumber_const]
  · have h1a : 1 + a ≠ 0 := fun h ↦ ha1 (by linear_combination h)
    let r : ℂ := (a - 1) / (a + 1)
    have hfac : (fun w ↦ (cayleyPoly (Polynomial.X - Polynomial.C a)).eval w) =
        fun w ↦ (1 + a) * (w - r) := by
      ext w
      rw [cayleyPoly_linear]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [r]
      calc (1 + a) * w + (1 - a)
          = (1 + a) * w - (a - 1) := by ring
        _ = (1 + a) * w - (1 + a) * ((a - 1) / (a + 1)) := by
            rw [add_comm 1 a, mul_div_cancel₀ _ (by simpa [add_comm] using h1a)]
        _ = (1 + a) * (w - (a - 1) / (a + 1)) := by ring
    have hr_sphere : ∀ w ∈ sphere (0 : ℂ) 1, w - r ≠ 0 := by
      intro w hw h0
      have hwr : w = r := sub_eq_zero.mp h0
      have hnr : ‖r‖ = 1 := by rw [← hwr]; simpa [mem_sphere_iff_norm] using hw
      have hsq : Complex.normSq (a - 1) = Complex.normSq (a + 1) := by
        have hnr_sq : Complex.normSq r = 1 := by rw [Complex.normSq_eq_norm_sq, hnr, one_pow]
        dsimp only [r] at hnr_sq
        rw [Complex.normSq_div,
          div_eq_one_iff_eq (Complex.normSq_pos.mpr (by simpa [add_comm] using h1a)).ne'] at hnr_sq
        exact hnr_sq
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im] at hsq
      exact hare (by linarith)
    rw [hfac, windingNumber_comp_circleMap_mul (f := fun _ ↦ 1 + a) (g := fun w ↦ w - r)
      (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ analyticAt_id.sub analyticAt_const)
      (fun _ _ ↦ h1a) hr_sphere]
    have hc : TauCeti.Contour.windingNumber
        ((fun _ ↦ 1 + a) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 0 := by
      rw [Function.comp_def]
      simp [TauCeti.Contour.windingNumber_const]
    rw [hc, zero_add, windingNumber_circleMap_sub_center r hr_sphere]
    have hns_diff : Complex.normSq (a - 1) < Complex.normSq (a + 1) ↔ 0 < a.re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im]
      constructor <;> intro h <;> linarith
    by_cases hpos : 0 < a.re
    · simp only [hpos, ↓reduceIte]
      have hlt : dist r 0 < 1 := by
        rw [dist_zero_right, ← sq_lt_one_iff₀ (norm_nonneg r), ← Complex.normSq_eq_norm_sq]
        dsimp only [r]
        rw [Complex.normSq_div, div_lt_one (Complex.normSq_pos.mpr (by simpa [add_comm] using h1a))]
        exact hns_diff.mpr hpos
      exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hlt
    · simp only [hpos, ↓reduceIte]
      have hneg : a.re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hare
      have hgt : 1 < dist r 0 := by
        rw [dist_zero_right, ← one_lt_sq_iff₀ (norm_nonneg r), ← Complex.normSq_eq_norm_sq]
        dsimp only [r]
        rw [Complex.normSq_div, one_lt_div (Complex.normSq_pos.mpr (by simpa [add_comm] using h1a))]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.one_re, Complex.one_im]
        linarith
      exact TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist zero_le_one hgt

theorem cayleyPoly_windingNumber_eq_rhpRootCount {p : ℝ[X]} (hp : p ≠ 0)
    (him : ∀ ω : ℝ, (p.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0) :
    TauCeti.Contour.windingNumber
        ((fun w ↦ (cayleyPoly (p.map Complex.ofRealHom)).eval w) ∘ circleMap 0 1)
        0 (2 * Real.pi) 0 =
      (rhpRootCount p : ℂ) := by
  classical
  set P : ℂ[X] := p.map Complex.ofRealHom
  have hP : P ≠ 0 := Polynomial.map_ne_zero hp
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hprod := hsplit.eq_prod_roots
  have hroots_im : ∀ a ∈ P.roots, ∀ ω : ℝ, a ≠ Complex.I * ω := by
    intro a ha ω hEq
    apply him ω
    rw [← hEq, ← Polynomial.IsRoot.def]
    exact Polynomial.isRoot_of_mem_roots ha
  have hcay_eq : ∀ s : Multiset ℂ, (∀ a ∈ s, ∀ ω : ℝ, a ≠ Complex.I * ω) →
      (∀ w ∈ sphere (0 : ℂ) 1,
        (cayleyPoly (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval w ≠ 0) ∧
      TauCeti.Contour.windingNumber
          ((fun w ↦ (cayleyPoly (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval w) ∘
            circleMap 0 1) 0 (2 * Real.pi) 0 =
        ((s.filter (fun z : ℂ ↦ 0 < z.re)).card : ℂ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.filter_zero,
        Multiset.card_zero, Nat.cast_zero]
      have h1 : cayleyPoly (1 : ℂ[X]) = 1 := by
        simpa using cayleyPoly_const 1
      rw [h1]
      refine ⟨fun w _ ↦ by simp, ?_⟩
      simp [Function.comp_def, TauCeti.Contour.windingNumber_const]
    | @cons a s ih =>
      intro hs
      have ha_im : ∀ ω : ℝ, a ≠ Complex.I * ω := hs a (Multiset.mem_cons_self a s)
      have hs_im : ∀ b ∈ s, ∀ ω : ℝ, b ≠ Complex.I * ω :=
        fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      obtain ⟨ih_ne, ih_wn⟩ := ih hs_im
      have hlin_ne0 : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
      have hprod_ne0 : (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 ↦ by
          rcases Multiset.mem_map.mp h0 with ⟨b, _, hb⟩
          exact Polynomial.X_sub_C_ne_zero b hb
      have hmul : cayleyPoly ((a ::ₘ s).map fun b ↦ Polynomial.X - Polynomial.C b).prod =
          cayleyPoly (Polynomial.X - Polynomial.C a) *
            cayleyPoly (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
        rw [Multiset.map_cons, Multiset.prod_cons, cayleyPoly_mul hlin_ne0 hprod_ne0]
      have hlin_sphere : ∀ w ∈ sphere (0 : ℂ) 1,
          (cayleyPoly (Polynomial.X - Polynomial.C a)).eval w ≠ 0 := fun w hw ↦
        cayleyPoly_ne_zero_of_sphere hlin_ne0 (fun ω h ↦
          ha_im ω (sub_eq_zero.mp (by simpa using h)).symm) hw
      refine ⟨fun w hw ↦ ?_, ?_⟩
      · rw [hmul, Polynomial.eval_mul]
        exact mul_ne_zero (hlin_sphere w hw) (ih_ne w hw)
      · have hfun_eq : (fun w ↦ (cayleyPoly ((a ::ₘ s).map
            fun b ↦ Polynomial.X - Polynomial.C b).prod).eval w) =
            fun w ↦ (cayleyPoly (Polynomial.X - Polynomial.C a)).eval w *
              (cayleyPoly (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod).eval w := by
          ext w; rw [hmul, Polynomial.eval_mul]
        rw [hfun_eq, windingNumber_comp_circleMap_mul (fun w _ ↦ analyticAt_poly_eval _ w)
          (fun w _ ↦ analyticAt_poly_eval _ w) hlin_sphere ih_ne,
          cayleyPoly_linear_windingNumber ha_im, ih_wn, Multiset.filter_cons]
        by_cases hre : 0 < a.re <;> simp [hre, add_comm]
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hprod_ne0 : (P.roots.map fun b ↦ Polynomial.X - Polynomial.C b).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 ↦ by
      rcases Multiset.mem_map.mp h0 with ⟨b, _, hb⟩
      exact Polynomial.X_sub_C_ne_zero b hb
  have hP_cay : cayleyPoly P =
      Polynomial.C P.leadingCoeff *
        cayleyPoly (P.roots.map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
    conv_lhs => rw [hprod]
    rw [cayleyPoly_mul (Polynomial.C_ne_zero.mpr hlc) hprod_ne0, cayleyPoly_const]
  have hfunP : (fun w ↦ (cayleyPoly P).eval w) =
      fun w ↦ P.leadingCoeff *
        (cayleyPoly (P.roots.map fun b ↦ Polynomial.X - Polynomial.C b).prod).eval w := by
    ext w; rw [hP_cay, Polynomial.eval_mul, Polynomial.eval_C]
  obtain ⟨hP_ne, hP_wn⟩ := hcay_eq P.roots hroots_im
  rw [hfunP, windingNumber_comp_circleMap_mul (f := fun _ ↦ P.leadingCoeff)
    (g := fun w ↦ (cayleyPoly (P.roots.map fun b ↦ Polynomial.X - Polynomial.C b).prod).eval w)
    (fun _ _ ↦ analyticAt_const) (fun w _ ↦ analyticAt_poly_eval _ w) (fun _ _ ↦ hlc) hP_ne]
  have hc : TauCeti.Contour.windingNumber
      ((fun _ ↦ P.leadingCoeff) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 0 := by
    rw [Function.comp_def]
    simp [TauCeti.Contour.windingNumber_const]
  rw [hc, zero_add, hP_wn, rhpRootCount_def]

end CayleyPolynomial

/-! ### 3. Cayley Extension for Transfer Matrices and Small-Gain Homotopy -/

section CayleyTransfer

/-- Cayley-transformed numerator polynomial `(1 - X)^(deg denom - deg num) * cayleyPoly num`. -/
def cayleyNum (f : RatFunc ℝ) : ℂ[X] :=
  (1 - Polynomial.X) ^ (f.denom.natDegree - f.num.natDegree) *
    cayleyPoly (f.num.map Complex.ofRealHom)

/-- Cayley-transformed denominator polynomial `cayleyPoly (denomPolyℂ f)`. -/
def cayleyDen (f : RatFunc ℝ) : ℂ[X] :=
  cayleyPoly (denomPolyℂ f)

/-- Smooth Cayley evaluation `cayleyNum f / cayleyDen f` extending `f((1 + w) / (1 - w))` across
`w = 1` (`s = ∞`). -/
def cayleyEntry (f : RatFunc ℝ) (w : ℂ) : ℂ :=
  (cayleyNum f).eval w / (cayleyDen f).eval w

theorem cayleyDen_eval_ne_zero_of_sphere {f : RatFunc ℝ}
    (hf_im : ∀ ω : ℝ, (denomPolyℂ f).eval (Complex.I * ω) ≠ 0)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (cayleyDen f).eval w ≠ 0 := by
  have hden0 : denomPolyℂ f ≠ 0 := Polynomial.map_ne_zero f.denom_ne_zero
  exact cayleyPoly_ne_zero_of_sphere hden0 hf_im hw

theorem cayleyEntry_one_of_isStrictlyProper {f : RatFunc ℝ} (hf : IsStrictlyProperEntry f) :
    cayleyEntry f 1 = 0 := by
  rw [cayleyEntry]
  by_cases hf0 : f = 0
  · simp [cayleyNum, cayleyPoly, hf0]
  · have hlt : f.num.natDegree < f.denom.natDegree := by
      rw [isStrictlyProperEntry_iff_degree_lt,
        Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hf0),
        Polynomial.degree_eq_natDegree f.denom_ne_zero, Nat.cast_lt] at hf
      exact hf
    have hpos : 0 < f.denom.natDegree - f.num.natDegree := Nat.sub_pos_of_lt hlt
    have hnum_one : (cayleyNum f).eval 1 = 0 := by
      simp [cayleyNum, zero_pow hpos.ne']
    rw [hnum_one, zero_div]

theorem cayleyEntry_eq_evalEntry_of_ne_one {f : RatFunc ℝ} (hf : IsStrictlyProperEntry f)
    {w : ℂ} (hw1 : w ≠ 1) (hden : (denomPolyℂ f).eval ((1 + w) / (1 - w)) ≠ 0) :
    cayleyEntry f w = evalEntry f ((1 + w) / (1 - w)) := by
  by_cases hf0 : f = 0
  · simp [cayleyEntry, cayleyNum, cayleyPoly, hf0]
  · have hlt : f.num.natDegree < f.denom.natDegree := by
      rw [isStrictlyProperEntry_iff_degree_lt,
        Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hf0),
        Polynomial.degree_eq_natDegree f.denom_ne_zero, Nat.cast_lt] at hf
      exact hf
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    have hnd : (f.num.map Complex.ofRealHom).natDegree = f.num.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective f.num
    have hdd : (denomPolyℂ f).natDegree = f.denom.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective f.denom
    have hnum_ev : (cayleyNum f).eval w =
        (1 - w) ^ f.denom.natDegree *
          (f.num.map Complex.ofRealHom).eval ((1 + w) / (1 - w)) := by
      have hif : cayleyNum f =
          (1 - Polynomial.X) ^ (f.denom.natDegree - f.num.natDegree) *
            cayleyPoly (f.num.map Complex.ofRealHom) := rfl
      rw [hif, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, cayleyPoly_eval_ne_one _ hw1, hnd]
      calc (1 - w) ^ (f.denom.natDegree - f.num.natDegree) *
            ((1 - w) ^ f.num.natDegree *
              (f.num.map Complex.ofRealHom).eval ((1 + w) / (1 - w)))
          = ((1 - w) ^ (f.denom.natDegree - f.num.natDegree) * (1 - w) ^ f.num.natDegree) *
              (f.num.map Complex.ofRealHom).eval ((1 + w) / (1 - w)) := by ring
        _ = (1 - w) ^ f.denom.natDegree *
              (f.num.map Complex.ofRealHom).eval ((1 + w) / (1 - w)) := by
            rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hden_ev : (cayleyDen f).eval w =
        (1 - w) ^ f.denom.natDegree * (denomPolyℂ f).eval ((1 + w) / (1 - w)) := by
      rw [cayleyDen, cayleyPoly_eval_ne_one _ hw1, hdd]
    rw [cayleyEntry, hnum_ev, hden_ev, evalEntry_def, RatFunc.eval,
      Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map]
    change _ / _ =
      (f.num.map Complex.ofRealHom).eval ((1 + w) / (1 - w)) /
        (denomPolyℂ f).eval ((1 + w) / (1 - w))
    field_simp [pow_ne_zero f.denom.natDegree h1w, hden]

/-- Entrywise Cayley extension of a rational transfer matrix `F`. -/
def cayleyMatrix {p m : Type*} (F : Matrix p m (RatFunc ℝ)) (w : ℂ) : Matrix p m ℂ :=
  Matrix.of fun i j ↦ cayleyEntry (F i j) w

theorem cayleyMatrix_apply {p m : Type*} (F : Matrix p m (RatFunc ℝ)) (w : ℂ) (i : p) (j : m) :
    cayleyMatrix F w i j = cayleyEntry (F i j) w :=
  rfl

theorem cayleyMatrix_one_of_isStrictlyProper {p m : Type*} {F : Matrix p m (RatFunc ℝ)}
    (hF : IsStrictlyProper F) : cayleyMatrix F 1 = 0 := by
  ext i j
  exact cayleyEntry_one_of_isStrictlyProper (hF i j)

theorem cayleyMatrix_eq_evalTransfer_of_sphere {p m : Type*} {F : Matrix p m (RatFunc ℝ)}
    (hF : IsStrictlyProper F) (hF_im : HasNoImagPole F)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) (hw1 : w ≠ 1) :
    cayleyMatrix F w = evalTransfer F ((1 + w) / (1 - w)) := by
  have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
  have hcm : (1 + w) / (1 - w) = Complex.I * (((1 + w) / (1 - w)).im : ℂ) := by
    apply Complex.ext <;> simp [hre0]
  ext i j
  refine cayleyEntry_eq_evalEntry_of_ne_one (hF i j) hw1 ?_
  rw [hcm]
  exact hF_im i j _

theorem analyticAt_cayleyEntry_of_sphere {f : RatFunc ℝ}
    (hf_im : ∀ ω : ℝ, (denomPolyℂ f).eval (Complex.I * ω) ≠ 0)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    AnalyticAt ℂ (cayleyEntry f) w :=
  (analyticAt_poly_eval _ w).div (analyticAt_poly_eval _ w)
    (cayleyDen_eval_ne_zero_of_sphere hf_im hw)

theorem analyticAt_det_one_sub_cayleyMatrix_of_sphere {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF_im : HasNoImagPole F)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    AnalyticAt ℂ (fun z ↦ (1 - cayleyMatrix F z).det) w := by
  classical
  have hdet : (fun z : ℂ ↦ (1 - cayleyMatrix F z).det) =
      fun z ↦ ∑ σ : Equiv.Perm p, Equiv.Perm.sign σ •
        ∏ k : p, ((1 : Matrix p p ℂ) (σ k) k - cayleyEntry (F (σ k) k) z) := by
    ext z; simp [Matrix.det_apply, cayleyMatrix_apply]
  rw [hdet]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  have hprod : AnalyticAt ℂ (fun z ↦ ∏ k : p,
      ((1 : Matrix p p ℂ) (σ k) k - cayleyEntry (F (σ k) k) z)) w := by
    induction (Finset.univ : Finset p) using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (analyticAt_const.sub (analyticAt_cayleyEntry_of_sphere (hF_im (σ a) a) hw)).mul ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · simpa [h1] using hprod
  · have hneg : (fun z ↦ Equiv.Perm.sign σ •
        ∏ k : p, ((1 : Matrix p p ℂ) (σ k) k - cayleyEntry (F (σ k) k) z)) =
        fun z ↦ -∏ k : p, ((1 : Matrix p p ℂ) (σ k) k - cayleyEntry (F (σ k) k) z) := by
      ext z; simp [h1, Units.smul_def]
    rw [hneg]
    exact hprod.neg

theorem cayleyEntry_contDiffAt_of_sphere {f : RatFunc ℝ}
    (hf_im : ∀ ω : ℝ, (denomPolyℂ f).eval (Complex.I * ω) ≠ 0)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    ContDiffAt ℝ 1 (cayleyEntry f) w :=
  ((analyticAt_cayleyEntry_of_sphere hf_im hw).contDiffAt.restrict_scalars ℝ).of_le le_top

theorem det_one_sub_cayleyMatrix_ne_zero_of_sphere {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF_sp : IsStrictlyProper F) (hF_im : HasNoImagPole F)
    (hlt : lInfNorm F < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (1 - (ε : ℂ) • cayleyMatrix F w).det ≠ 0 := by
  by_cases hw1 : w = 1
  · subst hw1
    rw [cayleyMatrix_one_of_isStrictlyProper hF_sp, smul_zero, sub_zero, Matrix.det_one]
    exact one_ne_zero
  · rw [cayleyMatrix_eq_evalTransfer_of_sphere hF_sp hF_im hw hw1]
    have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
    set ω : ℝ := ((1 + w) / (1 - w)).im
    have hcm : (1 + w) / (1 - w) = Complex.I * (ω : ℂ) := by
      apply Complex.ext <;> simp [hre0, ω]
    rw [hcm]
    have hsup : matrixOpNorm (evalTransfer F (Complex.I * ω)) ≤ lInfNorm F :=
      le_ciSup (bddAbove_lInfNorm_of_memRLInf ⟨hF_sp.isProper, hF_im⟩) ω
    have hnorm : matrixOpNorm ((ε : ℂ) • evalTransfer F (Complex.I * ω)) < 1 := by
      open scoped Matrix.Norms.L2Operator in
      calc matrixOpNorm ((ε : ℂ) • evalTransfer F (Complex.I * ω))
          = ‖(ε : ℂ)‖ * matrixOpNorm (evalTransfer F (Complex.I * ω)) := norm_smul _ _
        _ = ε * matrixOpNorm (evalTransfer F (Complex.I * ω)) := by
            rw [Complex.norm_real, Real.norm_of_nonneg hε0]
        _ ≤ 1 * lInfNorm F := mul_le_mul hε1 hsup (matrixOpNorm_nonneg _) zero_le_one
        _ = lInfNorm F := one_mul _
        _ < 1 := hlt
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_and_inv_opNorm_le_of_matrixOpNorm_lt_one hnorm).1)

theorem windingNumber_det_one_sub_cayleyMatrix_eq_zero {p : Type*} [Fintype p] [DecidableEq p]
    {F : Matrix p p (RatFunc ℝ)} (hF_sp : IsStrictlyProper F) (hF_im : HasNoImagPole F)
    (hlt : lInfNorm F < 1) :
    TauCeti.Contour.windingNumber
        (fun t ↦ (1 - cayleyMatrix F (circleMap 0 1 t)).det) 0 (2 * Real.pi) 0 = 0 := by
  classical
  let H : ℝ → ℝ → ℂ := fun ε t ↦ (1 - (ε : ℂ) • cayleyMatrix F (circleMap 0 1 t)).det
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Set.Icc 0 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
      (1 - (q.1.1 : ℂ) • cayleyMatrix F (circleMap 0 1 q.1.2)).det)
    have hcont_circ (i j : p) : Continuous (fun t : ℝ ↦ cayleyEntry (F i j) (circleMap 0 1 t)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (cayleyEntry_contDiffAt_of_sphere (hF_im i j)
          (circleMap_mem_sphere 0 zero_le_one t)).continuousAt.comp
          ((continuous_circleMap 0 1).continuousAt (x := t))
    have hentry_cont (i j : p) : Continuous
        (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
          (1 - (q.1.1 : ℂ) • cayleyMatrix F (circleMap 0 1 q.1.2)) i j) := by
      change Continuous (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
        (1 : Matrix p p ℂ) i j - (q.1.1 : ℂ) * cayleyEntry (F i j) (circleMap 0 1 q.1.2))
      exact continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((hcont_circ i j).comp (continuous_snd.comp continuous_subtype_val)))
    have hmat_cont : Continuous
        (fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
          (1 - (q.1.1 : ℂ) • cayleyMatrix F (circleMap 0 1 q.1.2) : Matrix p p ℂ)) :=
      continuous_matrix hentry_cont
    exact Continuous.matrix_det hmat_cont
  have hH_pw : ∀ ε ∈ Set.Icc (0 : ℝ) 1, TauCeti.IsPiecewiseC1On (H ε) 0 (2 * Real.pi) := by
    intro ε _
    refine TauCeti.IsPiecewiseC1On.of_contDiffOn fun t _ ↦ ?_
    have hdet_eq : H ε = fun u : ℝ ↦ ∑ σ : Equiv.Perm p, Equiv.Perm.sign σ •
        ∏ k : p, ((1 : Matrix p p ℂ) (σ k) k -
          (ε : ℂ) * cayleyEntry (F (σ k) k) (circleMap 0 1 u)) := by
      ext u; simp [H, Matrix.det_apply, cayleyMatrix_apply]
    rw [hdet_eq]
    have hdiff : ContDiffAt ℝ 1 (fun u : ℝ ↦ ∑ σ : Equiv.Perm p, Equiv.Perm.sign σ •
        ∏ k : p, ((1 : Matrix p p ℂ) (σ k) k -
          (ε : ℂ) * cayleyEntry (F (σ k) k) (circleMap 0 1 u))) t := by
      refine ContDiffAt.sum fun σ _ ↦ ?_
      have hprod : ContDiffAt ℝ 1 (fun u : ℝ ↦ ∏ k : p, ((1 : Matrix p p ℂ) (σ k) k -
          (ε : ℂ) * cayleyEntry (F (σ k) k) (circleMap 0 1 u))) t := by
        induction (Finset.univ : Finset p) using Finset.induction_on with
        | empty => simpa using contDiffAt_const
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          have hcirc : ContDiffAt ℝ 1 (circleMap (0 : ℂ) 1) t :=
            ((contDiff_circleMap 0 1).contDiffAt).of_le le_top
          have hce : ContDiffAt ℝ 1 (cayleyEntry (F (σ a) a)) (circleMap 0 1 t) :=
            cayleyEntry_contDiffAt_of_sphere (hF_im (σ a) a)
              (circleMap_mem_sphere 0 zero_le_one t)
          exact (contDiffAt_const.sub (contDiffAt_const.mul (hce.comp t hcirc))).mul ih
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1] using hprod
      · have hneg : (fun u : ℝ ↦ Equiv.Perm.sign σ •
            ∏ k : p, ((1 : Matrix p p ℂ) (σ k) k -
              (ε : ℂ) * cayleyEntry (F (σ k) k) (circleMap 0 1 u))) =
            fun u : ℝ ↦ -∏ k : p, ((1 : Matrix p p ℂ) (σ k) k -
              (ε : ℂ) * cayleyEntry (F (σ k) k) (circleMap 0 1 u)) := by
          ext u; simp [h1, Units.smul_def]
        rw [hneg]
        exact hprod.neg
    exact hdiff.contDiffWithinAt
  have hH_closed : ∀ ε ∈ Set.Icc (0 : ℝ) 1, H ε 0 = H ε (2 * Real.pi) := by
    intro ε _
    dsimp only [H]
    have hper : circleMap (0 : ℂ) 1 (2 * Real.pi) = circleMap (0 : ℂ) 1 0 := by
      simpa using periodic_circleMap (0 : ℂ) 1 0
    rw [hper]
  have hH_avoid : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.uIcc 0 (2 * Real.pi), H ε t ≠ 0 := by
    intro ε hε t _
    exact det_one_sub_cayleyMatrix_ne_zero_of_sphere hF_sp hF_im hlt hε.1 hε.2
      (circleMap_mem_sphere 0 zero_le_one t)
  have heq := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry
    isPreconnected_Icc hH_cont hH_pw hH_closed hH_avoid
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  have hH1 : H 1 = fun t ↦ (1 - cayleyMatrix F (circleMap 0 1 t)).det := by
    ext t; simp [H]
  have hH0 : H 0 = fun _ ↦ (1 : ℂ) := by
    ext t; simp [H]
  rw [hH1, hH0] at heq
  exact heq.trans (TauCeti.Contour.windingNumber_const 1 0 (2 * Real.pi) 0)

end CayleyTransfer

end Papers.arxiv_2211_16291
