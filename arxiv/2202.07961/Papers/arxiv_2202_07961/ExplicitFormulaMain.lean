module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.ExplicitFormulaContour
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard

/-!
# Riesz-Smoothed Explicit Formulas (Exact, Conditional on RH/GRH/ERH, and Unconditional)

This module completes the contour shift from `Re s = 2` to `Re s = -1/2` for any
`StandardLData` record `L`, proving:

1. `StandardLData.rieszPsi1C_exact_explicit_formula`: exact Riesz-smoothed explicit formula with
   an absolutely convergent infinite sum over nontrivial zeros `ρ` of `L.data.entireCompletion`,
   the pole at `s = 1`, the residue at `s = 0`, and the left vertical integral along `Re s = -1/2`.
2. `StandardLData.exists_rieszPsi1_diff_bound_of_re_eq_half`: under `∀ ρ, Λ₀ ρ = 0 → ρ.re = 1/2`,
   the backward and forward finite differences of `rieszPsi1C` with step `h = √x` equal
   `m₁ * x + O(√x * log x * (log N + deg * log x))` with one absolute constant.
3. `StandardLData.exists_rieszPsi1C_truncated_explicit_formula`: unconditional truncated explicit
   formula for `rieszPsi1C` with explicit finite zero sum over `|Im ρ| ≤ T`, `‖ρ‖ ≥ 1/2`,
   absorbing `s = 0` and `‖ρ‖ < 1/2` zeros into
   `O(x^(3/2) log x (log N + deg) + x^2 (log N + deg log T) / T)`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961

namespace StandardLData

/-! ### 1. Splitting `negLogDerivL` and analyticity / meromorphicity on the strip -/

/-- The non-zero-sum part of `negLogDerivL L.data`: polar polynomial, conductor log, and Gamma
factor logarithmic derivatives. -/
@[expose] noncomputable def gammaPolarPart (L : StandardLData) (s : ℂ) : ℂ :=
  logDeriv (fun z => L.data.polarPolynomial.eval z) s +
    (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor s

/-- Explicit decomposition of `gammaPolarPart L s`. -/
theorem gammaPolarPart_eq (L : StandardLData) (s : ℂ) :
    gammaPolarPart L s =
      logDeriv (fun z => L.data.polarPolynomial.eval z) s +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor s :=
  rfl

private lemma negLogDerivL_eq_neg_add_gammaPolarPart (L : StandardLData) (s : ℂ) :
    negLogDerivL L.data s = -logDeriv L.data.entireCompletion s + gammaPolarPart L s := by
  rw [negLogDerivL_eq, gammaPolarPart_eq]; ring

/-- Analyticity of the Riesz Mellin factor `x^(z+1) / (z * (z + 1))` away from `0` and `-1`. -/
lemma rieszFactor_analyticAt {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
  have hs1' : s + 1 ≠ 0 := by intro h; exact hs1 (eq_neg_of_add_eq_zero_left h)
  have hnum : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s :=
    (Differentiable.analyticAt (fun z => DifferentiableAt.const_cpow
      (differentiableAt_id.add (differentiableAt_const 1))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))) s)
  have hden : AnalyticAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    analyticAt_id.mul (analyticAt_id.add analyticAt_const)
  exact hnum.div hden (mul_ne_zero hs0 hs1')

/-- Meromorphicity of the Riesz Mellin factor `x^(z+1) / (z * (z + 1))` everywhere in `ℂ`. -/
lemma meromorphicAt_rieszFactor {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ => (x : ℂ) ^ (z + 1) / (z * (z + 1))) s := by
  have hnum : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s :=
    (Differentiable.analyticAt (fun z => DifferentiableAt.const_cpow
      (differentiableAt_id.add (differentiableAt_const 1))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))) s)
  have hden : AnalyticAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    analyticAt_id.mul (analyticAt_id.add analyticAt_const)
  exact hnum.meromorphicAt.div hden.meromorphicAt

/-- For `μ ∈ L.data.gammaR`, `z + μ` avoids all nonpositive even integers when `-3/4 < z.re` and
`z ≠ 0`. -/
private lemma gammaR_add_ne_neg_two_mul (L : StandardLData) {z μ : ℂ}
    (hμ : μ ∈ L.data.gammaR) (hzre : -(3 / 4 : ℝ) < z.re) (hz0 : z ≠ 0) :
    ∀ n : ℕ, z + μ ≠ -(2 * (n : ℂ)) := by
  intro n heq
  have hre_eq := congrArg Complex.re heq
  simp only [add_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
    mul_zero, sub_zero] at hre_eq
  rcases L.gammaR_mem μ hμ with rfl | rfl
  · simp only [zero_re, add_zero] at hre_eq
    rcases n with _ | n
    · simp only [Nat.cast_zero, mul_zero, neg_zero, add_zero] at heq; exact hz0 heq
    · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith
  · simp only [one_re] at hre_eq
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- Any `z` with `-3/4 < z.re` and `z ≠ 0` avoids all nonpositive integers. -/
private lemma complex_ne_neg_nat_of_re_gt {z : ℂ} (hzre : -(3 / 4 : ℝ) < z.re) (hz0 : z ≠ 0) :
    ∀ n : ℕ, z ≠ -(n : ℂ) := by
  intro n heq
  have hre_eq := congrArg Complex.re heq
  simp only [neg_re, natCast_re] at hre_eq
  rcases n with _ | n
  · simp only [Nat.cast_zero, neg_zero] at heq; exact hz0 heq
  · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith

/-- Formula for `logDeriv L.data.gammaFactor` on `{z | -3/4 < z.re} \ {0}`. -/
private lemma logDeriv_gammaFactor_eq_sum_of_re_gt (L : StandardLData) {z : ℂ}
    (hzre : -(3 / 4 : ℝ) < z.re) (hz0 : z ≠ 0) :
    logDeriv L.data.gammaFactor z =
      (L.data.gammaR.map fun μ => logDeriv Gammaℝ (z + μ)).sum +
      (L.data.gammaC.map fun _ => logDeriv Gammaℂ z).sum := by
  have hR_ok : ∀ μ ∈ L.data.gammaR,
      Gammaℝ (z + μ) ≠ 0 ∧ DifferentiableAt ℂ (fun w => Gammaℝ (w + μ)) z ∧
      logDeriv (fun w => Gammaℝ (w + μ)) z = logDeriv Gammaℝ (z + μ) := by
    intro μ hμ
    have hnot := L.gammaR_add_ne_neg_two_mul hμ hzre hz0
    have hne : Gammaℝ (z + μ) ≠ 0 := by
      rw [Gammaℝ_def]
      refine mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
        (Complex.Gamma_ne_zero fun m h => hnot m (by
          have h2 : z + μ = 2 * ((z + μ) / 2) := by ring
          rw [h2, h]; ring))
    have hG : DifferentiableAt ℂ Gammaℝ (z + μ) := by
      rw [show Gammaℝ = fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from
        funext Gammaℝ_def]
      refine (DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
        (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul ?_
      refine (Complex.differentiableAt_Gamma _ fun m h => hnot m (by
        have h2 : z + μ = 2 * ((z + μ) / 2) := by ring
        rw [h2, h]; ring)).comp (z + μ)
        (differentiableAt_id.div_const 2)
    refine ⟨hne, hG.comp z (differentiableAt_id.add (differentiableAt_const μ)), ?_⟩
    simpa using logDeriv_fun_comp (f := Gammaℝ) (g := fun w => w + μ) hG
      (differentiableAt_id.add (differentiableAt_const μ))
  have hC_ok : ∀ ν ∈ L.data.gammaC,
      Gammaℂ (z + ν) ≠ 0 ∧ DifferentiableAt ℂ (fun w => Gammaℂ (w + ν)) z ∧
      logDeriv (fun w => Gammaℂ (w + ν)) z = logDeriv Gammaℂ z := by
    intro ν hν
    have hν0 : ν = 0 := L.gammaC_mem ν hν
    subst hν0
    have hnot := complex_ne_neg_nat_of_re_gt hzre hz0
    have hne : Gammaℂ z ≠ 0 := by
      rw [Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (cpow_ne_zero_iff.mpr
          (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (Complex.Gamma_ne_zero hnot)
    have hG : DifferentiableAt ℂ (fun w => Gammaℂ (w + 0)) z := by
      simp only [add_zero]
      rw [show Gammaℂ = fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w from
        funext Gammaℂ_def]
      exact ((differentiableAt_const 2).mul (DifferentiableAt.const_cpow differentiableAt_id.neg
        (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))))).mul
        (Complex.differentiableAt_Gamma _ hnot)
    exact ⟨by simpa using hne, hG, by simp⟩
  have hgf : L.data.gammaFactor = fun w =>
      (L.data.gammaR.map fun μ => Gammaℝ (w + μ)).prod *
        (L.data.gammaC.map fun ν => Gammaℂ (w + ν)).prod := funext L.data.gammaFactor_def
  have hRne : (L.data.gammaR.map fun μ => Gammaℝ (z + μ)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => by
      rcases Multiset.mem_map.mp h0 with ⟨μ, hμ, heq⟩; exact (hR_ok μ hμ).1 heq
  have hCne : (L.data.gammaC.map fun ν => Gammaℂ (z + ν)).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => by
      rcases Multiset.mem_map.mp h0 with ⟨ν, hν, heq⟩; exact (hC_ok ν hν).1 heq
  have hpd : ∀ (M : Multiset ℂ) (f : ℂ → ℂ → ℂ),
      (∀ i ∈ M, DifferentiableAt ℂ (f i) z) →
      DifferentiableAt ℂ (fun w => (M.map fun i => f i w).prod) z := by
    intro M f hf
    induction M using Multiset.induction_on with
    | empty =>
        simp only [Multiset.map_zero, Multiset.prod_zero]
        exact differentiableAt_const (1 : ℂ)
    | cons a M ih =>
        have hfun : (fun w => ((a ::ₘ M).map fun i => f i w).prod) =
            fun w => f a w * (M.map fun i => f i w).prod := by funext w; simp
        rw [hfun]
        exact (hf a (Multiset.mem_cons_self a M)).mul
          (ih fun i hi => hf i (Multiset.mem_cons_of_mem hi))
  have hld_prod : ∀ (M : Multiset ℂ) (f : ℂ → ℂ → ℂ),
      (∀ i ∈ M, f i z ≠ 0) → (∀ i ∈ M, DifferentiableAt ℂ (f i) z) →
      logDeriv (fun w => (M.map fun i => f i w).prod) z =
        (M.map fun i => logDeriv (f i) z).sum := by
    intro M f hne hd
    induction M using Multiset.induction_on with
    | empty => simp [logDeriv]
    | cons a M ih =>
        have hMne : (M.map fun i => f i z).prod ≠ 0 :=
          Multiset.prod_ne_zero fun h0 => by
            rcases Multiset.mem_map.mp h0 with ⟨i, hi, heq⟩
            exact hne i (Multiset.mem_cons_of_mem hi) heq
        have hfun : (fun w => ((a ::ₘ M).map fun i => f i w).prod) =
            fun w => f a w * (M.map fun i => f i w).prod := by funext w; simp
        have hMd := hpd M f fun i hi => hd i (Multiset.mem_cons_of_mem hi)
        rw [hfun, logDeriv_fun_mul (f := f a) (g := fun w => (M.map fun i => f i w).prod) z
            (hne a (Multiset.mem_cons_self a M)) hMne
            (hd a (Multiset.mem_cons_self a M)) hMd,
          Multiset.map_cons, Multiset.sum_cons,
          ih (fun i hi => hne i (Multiset.mem_cons_of_mem hi))
            (fun i hi => hd i (Multiset.mem_cons_of_mem hi))]
  have hRd := hpd L.data.gammaR (fun μ w => Gammaℝ (w + μ)) fun μ hμ => (hR_ok μ hμ).2.1
  have hCd := hpd L.data.gammaC (fun ν w => Gammaℂ (w + ν)) fun ν hν => (hC_ok ν hν).2.1
  rw [hgf, logDeriv_fun_mul (f := fun w => (L.data.gammaR.map fun μ => Gammaℝ (w + μ)).prod)
      (g := fun w => (L.data.gammaC.map fun ν => Gammaℂ (w + ν)).prod) z hRne hCne hRd hCd,
    hld_prod _ _ (fun μ hμ => (hR_ok μ hμ).1) (fun μ hμ => (hR_ok μ hμ).2.1),
    hld_prod _ _ (fun ν hν => (hC_ok ν hν).1) (fun ν hν => (hC_ok ν hν).2.1)]
  congr 1
  · congr 1; exact Multiset.map_congr rfl fun μ hμ => (hR_ok μ hμ).2.2
  · congr 1; exact Multiset.map_congr rfl fun ν hν => (hC_ok ν hν).2.2

private lemma analyticAt_logDeriv_gammaFactor_of_re_gt (L : StandardLData) {s : ℂ}
    (hsre : -(3 / 4 : ℝ) < s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ (logDeriv L.data.gammaFactor) s := by
  have hopen : IsOpen ({z : ℂ | -(3 / 4 : ℝ) < z.re} \ {0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hs_mem : s ∈ ({z : ℂ | -(3 / 4 : ℝ) < z.re} \ {0}) :=
    ⟨hsre, Set.notMem_singleton_iff.mpr hs0⟩
  have hev : logDeriv L.data.gammaFactor =ᶠ[𝓝 s] fun z =>
      (L.data.gammaR.map fun μ => logDeriv Gammaℝ (z + μ)).sum +
      (L.data.gammaC.map fun _ => logDeriv Gammaℂ z).sum := by
    filter_upwards [hopen.mem_nhds hs_mem] with z hz
    exact L.logDeriv_gammaFactor_eq_sum_of_re_gt hz.1 (Set.notMem_singleton_iff.mp hz.2)
  refine AnalyticAt.congr ?_ hev.symm
  have hR_an : ∀ μ ∈ L.data.gammaR, AnalyticAt ℂ (fun z => logDeriv Gammaℝ (z + μ)) s := by
    intro μ hμ
    have hnot := L.gammaR_add_ne_neg_two_mul hμ hsre hs0
    have hne : Gammaℝ (s + μ) ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
        (Complex.Gamma_ne_zero fun m h => hnot m (by
          have h2 : s + μ = 2 * ((s + μ) / 2) := by ring
          rw [h2, h]; ring))
    have hshift : AnalyticAt ℂ (fun z : ℂ => z + μ) s := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := logDeriv Gammaℝ) (f := fun z : ℂ => z + μ)
      (Complex.analyticAt_logDeriv_Gammaℝ hne) hshift
  have hC_an : AnalyticAt ℂ (logDeriv Gammaℂ) s := by
    have hnot := complex_ne_neg_nat_of_re_gt hsre hs0
    have hne : Gammaℂ s ≠ 0 := by
      rw [Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero two_ne_zero
        (cpow_ne_zero_iff.mpr
          (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (Complex.Gamma_ne_zero hnot)
    exact Complex.analyticAt_logDeriv_Gammaℂ hne
  have hsum_an : ∀ (M : Multiset ℂ) (f : ℂ → ℂ → ℂ),
      (∀ a ∈ M, AnalyticAt ℂ (f a) s) → AnalyticAt ℂ (fun z => (M.map fun a => f a z).sum) s := by
    intro M f hf
    induction M using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; exact analyticAt_const
    | cons a M ih =>
        have hfun : (fun z => ((a ::ₘ M).map fun b => f b z).sum) =
            fun z => f a z + (M.map fun b => f b z).sum := by funext z; simp
        rw [hfun]
        exact (hf a (Multiset.mem_cons_self a M)).add
          (ih fun b hb => hf b (Multiset.mem_cons_of_mem hb))
  exact (hsum_an _ _ hR_an).add (hsum_an _ _ fun _ _ => hC_an)

private lemma meromorphicAt_logDeriv_gammaFactor_zero (L : StandardLData) :
    MeromorphicAt (logDeriv L.data.gammaFactor) 0 := by
  have hopen : IsOpen ({z : ℂ | -(3 / 4 : ℝ) < z.re}) :=
    isOpen_lt continuous_const Complex.continuous_re
  have hev : logDeriv L.data.gammaFactor =ᶠ[𝓝[≠] (0 : ℂ)] fun z =>
      (L.data.gammaR.map fun μ => Complex.digamma ((z +
        μ) / 2) / 2 - (Real.log Real.pi : ℂ) / 2).sum +
      (L.data.gammaC.map fun _ => Complex.digamma z - (Real.log (2 * Real.pi) : ℂ)).sum := by
    have hmem : {z : ℂ | -(3 / 4 : ℝ) < z.re} ∈ 𝓝 (0 : ℂ) := hopen.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hzre hz0
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz0
    rw [L.logDeriv_gammaFactor_eq_sum_of_re_gt hzre hz0]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun μ hμ =>
        Complex.logDeriv_Gammaℝ (L.gammaR_add_ne_neg_two_mul hμ hzre hz0)
    · congr 1
      refine Multiset.map_congr rfl fun _ _ =>
        Complex.logDeriv_Gammaℂ (complex_ne_neg_nat_of_re_gt hzre hz0)
  refine MeromorphicAt.congr ?_ hev.symm
  have hsum_m : ∀ (M : Multiset ℂ) (f : ℂ → ℂ → ℂ),
      (∀ a ∈ M, MeromorphicAt (f a) 0) → MeromorphicAt (fun z => (M.map fun a => f a z).sum) 0 := by
    intro M f hf
    induction M using Multiset.induction_on with
    | empty =>
        simp only [Multiset.map_zero, Multiset.sum_zero]
        exact analyticAt_const.meromorphicAt
    | cons a M ih =>
        have hfun : (fun z => ((a ::ₘ M).map fun b => f b z).sum) =
            fun z => f a z + (M.map fun b => f b z).sum := by funext z; simp
        rw [hfun]
        exact (hf a (Multiset.mem_cons_self a M)).add
          (ih fun b hb => hf b (Multiset.mem_cons_of_mem hb))
  refine (hsum_m _ _ fun μ _ => ?_).add (hsum_m _ _ fun _ _ => ?_)
  · have hcomp : MeromorphicAt (fun z : ℂ => Complex.digamma ((z + μ) / 2)) 0 := by
      have hlin : AnalyticAt ℂ (fun z : ℂ => (z + μ) / 2) 0 :=
        (analyticAt_id.add analyticAt_const).div analyticAt_const two_ne_zero
      exact MeromorphicAt.comp_analyticAt (f := Complex.digamma)
        (g := fun z : ℂ => (z + μ) / 2) (Complex.meromorphic_digamma ((0 + μ) / 2)) hlin
    exact (hcomp.div analyticAt_const.meromorphicAt).sub analyticAt_const.meromorphicAt
  · exact (Complex.meromorphic_digamma 0).sub analyticAt_const.meromorphicAt

/-- Analyticity of `gammaPolarPart L` on `{s | -3/4 < s.re} \ {0, 1}`. -/
lemma analyticAt_gammaPolarPart_of_re_gt (L : StandardLData) {s : ℂ}
    (hsre : -(3 / 4 : ℝ) < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (gammaPolarPart L) s := by
  unfold gammaPolarPart
  have hpol_ev : logDeriv (fun z => L.data.polarPolynomial.eval z) =ᶠ[𝓝 s]
      fun z => (L.poleOrderAtOne : ℂ) * (z⁻¹ + (z - 1)⁻¹) := by
    have hopen : IsOpen ({0, 1}ᶜ : Set ℂ) :=
      (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hs_mem : s ∈ ({0, 1}ᶜ : Set ℂ) := by simp [hs0, hs1]
    filter_upwards [hopen.mem_nhds hs_mem] with z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact L.logDeriv_polarPolynomial_eq hz.1 hz.2
  have hpol_an : AnalyticAt ℂ (logDeriv (fun z => L.data.polarPolynomial.eval z)) s := by
    refine AnalyticAt.congr ?_ hpol_ev.symm
    exact analyticAt_const.mul ((analyticAt_id.inv hs0).add
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs1)))
  exact (hpol_an.add analyticAt_const).add (L.analyticAt_logDeriv_gammaFactor_of_re_gt hsre hs0)

/-- Meromorphicity of `gammaPolarPart L` at `s = 0`. -/
lemma meromorphicAt_gammaPolarPart_zero (L : StandardLData) :
    MeromorphicAt (gammaPolarPart L) 0 := by
  unfold gammaPolarPart
  have hpol_ev : logDeriv (fun z => L.data.polarPolynomial.eval z) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z => (L.poleOrderAtOne : ℂ) * (z⁻¹ + (z - 1)⁻¹) := by
    have hmem : {z : ℂ | z ≠ 1} ∈ 𝓝 (0 : ℂ) :=
      isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz1 hz0
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz0
    exact L.logDeriv_polarPolynomial_eq hz0 hz1
  have hpol_m : MeromorphicAt (logDeriv (fun z => L.data.polarPolynomial.eval z)) 0 := by
    refine MeromorphicAt.congr ?_ hpol_ev.symm
    exact analyticAt_const.meromorphicAt.mul
      (analyticAt_id.meromorphicAt.inv.add
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv))
  exact (hpol_m.add analyticAt_const.meromorphicAt).add L.meromorphicAt_logDeriv_gammaFactor_zero

private lemma meromorphicAt_gammaPolarPart_one (L : StandardLData) :
    MeromorphicAt (gammaPolarPart L) 1 := by
  unfold gammaPolarPart
  have hpol_ev : logDeriv (fun z => L.data.polarPolynomial.eval z) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun z => (L.poleOrderAtOne : ℂ) * (z⁻¹ + (z - 1)⁻¹) := by
    have hmem : {z : ℂ | z ≠ 0} ∈ 𝓝 (1 : ℂ) :=
      isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z hz0 hz1
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz1
    exact L.logDeriv_polarPolynomial_eq hz0 hz1
  have hpol_m : MeromorphicAt (logDeriv (fun z => L.data.polarPolynomial.eval z)) 1 := by
    refine MeromorphicAt.congr ?_ hpol_ev.symm
    exact analyticAt_const.meromorphicAt.mul
      (analyticAt_id.meromorphicAt.inv.add
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv))
  exact (hpol_m.add analyticAt_const.meromorphicAt).add
    (L.analyticAt_logDeriv_gammaFactor_of_re_gt (by norm_num) one_ne_zero).meromorphicAt

private lemma analyticAt_logDeriv_entireCompletion_of_ne_zero (L : StandardLData) {s : ℂ}
    (hs : L.data.entireCompletion s ≠ 0) :
    AnalyticAt ℂ (logDeriv L.data.entireCompletion) s := by
  have han : AnalyticAt ℂ L.data.entireCompletion s :=
    L.hasMeromorphic.differentiable_entireCompletion.analyticAt s
  exact han.deriv.div han hs

private lemma meromorphicAt_logDeriv_entireCompletion (L : StandardLData) (s : ℂ) :
    MeromorphicAt (logDeriv L.data.entireCompletion) s := by
  have han : AnalyticAt ℂ L.data.entireCompletion s :=
    L.hasMeromorphic.differentiable_entireCompletion.analyticAt s
  exact han.deriv.meromorphicAt.div han.meromorphicAt

/-- Residue of `-logDeriv Λ₀(z) * g(z)` at a nontrivial zero `ρ` (with `g` analytic at `ρ`):
equals `-(L.zeroOrder ρ : ℂ) * g ρ`. -/
private lemma residue_neg_logDeriv_entireCompletion_mul (L : StandardLData) {ρ : ℂ}
    (hρ : L.data.entireCompletion ρ = 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g ρ) :
    TauCeti.Contour.residue (fun z => -logDeriv L.data.entireCompletion z * g z) ρ =
      -(L.zeroOrder ρ : ℂ) * g ρ := by
  have hdiff := L.hasMeromorphic.differentiable_entireCompletion
  have han : AnalyticAt ℂ L.data.entireCompletion ρ := hdiff.analyticAt ρ
  have hm_pos : 0 < L.zeroOrder ρ := Nat.pos_of_ne_zero ((L.zeroOrder_ne_zero_iff ρ).mpr hρ)
  have hord_eq : meromorphicOrderAt L.data.entireCompletion ρ =
    ((L.zeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hdiv := MeromorphicOn.divisor_apply L.hasMeromorphic.meromorphicOn_entireCompletion
      (Set.mem_univ ρ)
    cases hord : meromorphicOrderAt L.data.entireCompletion ρ with
    | top =>
        exfalso
        have hzero : L.data.entireCompletion = 0 := by
          have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
            (fun z _ => hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ ρ)
            (meromorphicOrderAt_eq_top_iff.mp hord).frequently
          funext z; exact h0 (Set.mem_univ z)
        exact L.entireCompletion_zero_ne_zero (by simp [hzero])
    | coe n =>
        have hdiv' : MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ = n := by
          simpa [hord] using hdiv
        have hn_nn : 0 ≤ n := WithTop.coe_le_coe.mp (hord ▸ han.meromorphicOrderAt_nonneg)
        have htoNat : (L.zeroOrder ρ : ℤ) = n := by
          rw [zeroOrder_eq_toNat, hdiv']; exact Int.toNat_of_nonneg hn_nn
        rw [htoNat]
  -- Write `Λ₀(z) = (z - ρ)^m * h(z)` near `ρ` with `h` analytic and `h ρ ≠ 0`.
  obtain ⟨h, hh_an, hh_ne, hfac⟩ := (meromorphicOrderAt_eq_int_iff han.meromorphicAt).mp hord_eq
  have hld_ev : logDeriv L.data.entireCompletion =ᶠ[𝓝[≠] ρ]
      fun z => (L.zeroOrder ρ : ℂ) / (z - ρ) + logDeriv h z := by
    have hfac' : L.data.entireCompletion =ᶠ[𝓝[≠] ρ] fun z => (z - ρ) ^ (L.zeroOrder ρ) * h z := by
      filter_upwards [hfac] with z hz
      simpa [zpow_natCast] using hz
    have hne_h : ∀ᶠ z in 𝓝[≠] ρ, h z ≠ 0 :=
      nhdsWithin_le_nhds (hh_an.continuousAt.eventually_ne hh_ne)
    have hdiff_h : ∀ᶠ z in 𝓝[≠] ρ, DifferentiableAt ℂ h z :=
      nhdsWithin_le_nhds (hh_an.eventually_analyticAt.mono fun _ ha => ha.differentiableAt)
    have hld_eq : ∀ᶠ z in 𝓝[≠] ρ, logDeriv L.data.entireCompletion z =
        logDeriv (fun w => (w - ρ) ^ (L.zeroOrder ρ) * h w) z := by
      have hopen_eq : ∀ᶠ z in 𝓝[≠] ρ, L.data.entireCompletion =ᶠ[𝓝 z]
          fun w => (w - ρ) ^ (L.zeroOrder ρ) * h w := by
        have hmem := eventually_nhdsWithin_iff.mp hfac'
        obtain ⟨U, hU_eq, hU_open, hρ_U⟩ := eventually_nhds_iff.mp hmem
        have hopenU : IsOpen (U \ {ρ}) := hU_open.sdiff isClosed_singleton
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hρ_U),
          self_mem_nhdsWithin] with z hzU hz_ne
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz_ne
        have hz_in : z ∈ U \ {ρ} := ⟨hzU, Set.notMem_singleton_iff.mpr hz_ne⟩
        filter_upwards [hopenU.mem_nhds hz_in] with w hw
        exact hU_eq w hw.1 (Set.notMem_singleton_iff.mp hw.2)
      filter_upwards [hopen_eq] with z hz
      rw [logDeriv_apply, logDeriv_apply, hz.deriv_eq, hz.eq_of_nhds]
    filter_upwards [hld_eq, hne_h, hdiff_h, self_mem_nhdsWithin] with z hzeq hzh hzd hz_ne
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz_ne
    have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hz_ne
    rw [hzeq, logDeriv_fun_mul (f := fun w => (w - ρ) ^ L.zeroOrder ρ) (g := h) z
      (pow_ne_zero _ hsub_ne) hzh ((differentiableAt_id.sub (differentiableAt_const ρ)).pow _) hzd]
    have hpow_ld : logDeriv (fun w => (w - ρ) ^ L.zeroOrder ρ) z =
      (L.zeroOrder ρ : ℂ) / (z - ρ) := by
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ L.zeroOrder ρ)
          ((L.zeroOrder ρ : ℂ) * (z - ρ) ^ (L.zeroOrder ρ - 1)) z := by
        have h0 : HasDerivAt (fun w : ℂ => w - ρ) 1 z := by
          simpa using (hasDerivAt_id z).sub_const ρ
        have h1 := h0.pow (L.zeroOrder ρ)
        change HasDerivAt (fun w : ℂ => (w - ρ) ^ L.zeroOrder ρ)
          ((L.zeroOrder ρ : ℂ) * (z - ρ) ^ (L.zeroOrder ρ - 1) * 1) z at h1
        simpa only [mul_one] using h1
      rw [logDeriv_apply, hd.deriv]
      have hpow_split : (z - ρ) ^ L.zeroOrder ρ = (z - ρ) ^ (L.zeroOrder ρ - 1) * (z - ρ) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      rw [hpow_split]
      field_simp [pow_ne_zero _ hsub_ne, hsub_ne]
    rw [hpow_ld]
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    ((L.meromorphicAt_logDeriv_entireCompletion ρ).neg.mul hg.meromorphicAt) ?_
  have hcont_h : ContinuousAt (fun z => -((L.zeroOrder ρ : ℂ) * g z) - (z -
    ρ) * logDeriv h z * g z) ρ := by
    have hldh_an : AnalyticAt ℂ (logDeriv h) ρ := hh_an.deriv.div hh_an hh_ne
    exact ((continuousAt_const.mul hg.continuousAt).neg).sub
      (((continuousAt_id.sub continuousAt_const).mul hldh_an.continuousAt).mul hg.continuousAt)
  have ht : Tendsto (fun z => -((L.zeroOrder ρ : ℂ) * g z) - (z - ρ) * logDeriv h z * g z)
      (𝓝[≠] ρ) (𝓝 (-(L.zeroOrder ρ : ℂ) * g ρ)) := by
    simpa [sub_self, zero_mul, sub_zero, neg_mul] using hcont_h.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [hld_ev, self_mem_nhdsWithin] with z hz hz_ne
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz_ne
  have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr hz_ne
  rw [hz]
  field_simp [hsub_ne]
  ring

/-- Residue of `negLogDerivL L.data z * g z` at `s = 1` (`g` analytic at `1`):
equals `(L.poleOrderAtOne : ℂ) * g 1`. -/
private lemma residue_negLogDerivL_mul_one (L : StandardLData) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) :
    TauCeti.Contour.residue (fun z => negLogDerivL L.data z * g z) 1 =
      (L.poleOrderAtOne : ℂ) * g 1 := by
  have hm_total : MeromorphicAt (fun z => negLogDerivL L.data z * g z) 1 := by
    have h1 : MeromorphicAt (negLogDerivL L.data) 1 := by
      have : negLogDerivL L.data =
        fun z => -logDeriv L.data.entireCompletion z + gammaPolarPart L z :=
        funext L.negLogDerivL_eq_neg_add_gammaPolarPart
      rw [this]
      exact (L.meromorphicAt_logDeriv_entireCompletion 1).neg.add L.meromorphicAt_gammaPolarPart_one
    exact h1.mul hg.meromorphicAt
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm_total ?_
  have hΛ_an : AnalyticAt ℂ (logDeriv L.data.entireCompletion) 1 :=
    L.analyticAt_logDeriv_entireCompletion_of_ne_zero (L.nonvanishing_re_ge_one 1 (by simp))
  have hgam_an : AnalyticAt ℂ (logDeriv L.data.gammaFactor) 1 :=
    L.analyticAt_logDeriv_gammaFactor_of_re_gt (by norm_num) one_ne_zero
  have hrem_an : AnalyticAt ℂ (fun z =>
      (-logDeriv L.data.entireCompletion z + (L.poleOrderAtOne : ℂ) * z⁻¹ +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor z) * g z) 1 :=
    (((hΛ_an.neg.add (analyticAt_const.mul (analyticAt_id.inv one_ne_zero))).add
      analyticAt_const).add hgam_an).mul hg
  have hcont : ContinuousAt (fun z => (L.poleOrderAtOne : ℂ) * g z +
      (z - 1) * ((-logDeriv L.data.entireCompletion z + (L.poleOrderAtOne : ℂ) * z⁻¹ +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor z) * g z)) 1 :=
    (continuousAt_const.mul hg.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hrem_an.continuousAt)
  have ht : Tendsto (fun z => (L.poleOrderAtOne : ℂ) * g z +
      (z - 1) * ((-logDeriv L.data.entireCompletion z + (L.poleOrderAtOne : ℂ) * z⁻¹ +
        (Real.log (L.data.conductor : ℕ) : ℂ) / 2 + logDeriv L.data.gammaFactor z) * g z))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((L.poleOrderAtOne : ℂ) * g 1)) := by
    simpa [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
  filter_upwards [hne0, self_mem_nhdsWithin] with z hz0 hz1
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz1
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [negLogDerivL_eq, L.logDeriv_polarPolynomial_eq hz0 hz1]
  field_simp [hsub_ne]
  ring

/-! ### 2. Exact Riesz-smoothed explicit formula via contour shift to `Re s = -1/2` -/

/-- Absolute summability of the zero sum `∑' ρ, m_ρ * x^(ρ+1) / (ρ * (ρ + 1))`. -/
theorem summable_zero_rieszTerm (L : StandardLData) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) := by
  obtain ⟨C_Z, _, hCZ⟩ := exists_tsum_zeroOrder_div_one_add_sq_le
  obtain ⟨hsum_Z, _⟩ := hCZ L 0
  -- Compare with `2 * x^2 * m_ρ / (1 + ρ.im^2)` outside the finite set `|ρ.im| ≤ 1`.
  have hfin_bad : ({ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support |
      |(ρ : ℂ).im| ≤ 1}).Finite :=
    (L.finite_zeros_im_le 1).preimage (Subtype.val_injective.injOn) |>.subset fun ρ hρ => by
      refine ⟨(L.zeroOrder_ne_zero_iff ρ).mp ?_, hρ⟩
      intro h0
      have hdiv_nn : 0 ≤ MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ :=
        L.divisor_nonneg ρ
      have hdiv0 : MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ = 0 := by
        rw [zeroOrder_eq_toNat] at h0; omega
      exact Function.mem_support.mp ρ.2 hdiv0
  have hdom : Summable (fun ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support =>
      if |(ρ : ℂ).im| ≤ 1 then
        ‖(L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))‖
      else 2 * x ^ 2 * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2))) := by
    let f_fin : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support → ℝ := fun ρ =>
      if |(ρ : ℂ).im| ≤ 1 then
        ‖(L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))‖
      else 0
    have hsum_fin : Summable f_fin :=
      summable_of_ne_finset_zero (s := hfin_bad.toFinset) fun ρ hρ => by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hρ
        simp [f_fin, hρ]
    refine (hsum_fin.add (hsum_Z.mul_left (2 * x ^ 2))).of_nonneg_of_le
      (fun ρ => by split_ifs <;> positivity) (fun ρ => ?_)
    dsimp only [f_fin]
    split_ifs with h
    · have : 0 ≤ 2 * x ^ 2 * ((L.zeroOrder ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by positivity
      linarith
    · linarith
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_) hdom)
  split_ifs with h
  · exact le_rfl
  · push Not at h
    by_cases hord : L.zeroOrder ρ = 0
    · simp [hord]
    · have hstrip := L.re_mem_Ioo_of_zero ((L.zeroOrder_ne_zero_iff ρ).mp hord)
      have hx0 : 0 < x := by linarith
      rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : ((ρ : ℂ) + 1).re ≤ 2 := by simp; linarith [hstrip.2]
      have hpow : x ^ ((ρ : ℂ) + 1).re ≤ x ^ 2 := by
        rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hx hre
      have hn1 : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ)‖ := Complex.abs_im_le_norm ρ
      have hn2 : |(ρ : ℂ).im| ≤ ‖(ρ : ℂ) + 1‖ := by
        simpa using Complex.abs_im_le_norm ((ρ : ℂ) + 1)
      have hden_sq : (ρ : ℂ).im ^ 2 ≤ ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ := by
        rw [← sq_abs, sq]; exact mul_le_mul hn1 hn2 (abs_nonneg _) (norm_nonneg _)
      have h1_le : 1 + (0 - (ρ : ℂ).im) ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by
        have : (1 : ℝ) ≤ (ρ : ℂ).im ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have hden_pos : 0 < ‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖ :=
        mul_pos (lt_of_lt_of_le (by linarith) hn1) (lt_of_lt_of_le (by linarith) hn2)
      have hdiv : x ^ ((ρ : ℂ) + 1).re / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) ≤
          2 * x ^ 2 / (1 + (0 - (ρ : ℂ).im) ^ 2) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith [Real.rpow_nonneg hx0.le ((ρ : ℂ) + 1).re]
      calc (L.zeroOrder ρ : ℝ) * (x ^ ((ρ : ℂ) + 1).re / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖))
          ≤ (L.zeroOrder ρ : ℝ) * (2 * x ^ 2 / (1 + (0 - (ρ : ℂ).im) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = _ := by ring

/-- Integrability and bound on the left vertical integral along `Re s = -1/2`. -/
theorem exists_left_vertical_integrable_and_bound :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ (L : StandardLData) {x : ℝ}, 1 ≤ x →
      Integrable (fun t : ℝ =>
        negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
          ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
            (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))) volume ∧
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
        negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
          ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
            (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))‖ ≤
        C_V * Real.sqrt x * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
  obtain ⟨C_L, hCL_pos, hCL⟩ := exists_norm_negLogDerivL_neg_half_le
  -- Bound `Real.log (|t| + 2) ≤ (|t| + 2)^(1/2)` and use `∫ (1/4 + t^2)⁻¹ * (|t| + 2)^(1/2) dt <
  -- ∞`.
  have hint_base : Integrable (fun t : ℝ => ((1 / 4 : ℝ) + t ^ 2)⁻¹) volume := by
    have h := integrable_inv_one_add_sq.comp_mul_right' (by norm_num : (2 : ℝ) ≠ 0)
    refine (h.const_mul 4).congr (Filter.Eventually.of_forall fun t => ?_)
    have hne : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hint_log : Integrable (fun t : ℝ => Real.log (|t| + 2) * ((1 / 4 : ℝ) +
    t ^ 2)⁻¹) volume := by
    -- Bound `log(|t| + 2) ≤ 2 * (1 + |t|)^(1/2) ≤ 2 * (1 + t^2)^(1/4)` — even simpler:
    -- `log(u) ≤ u^(1/2)` for `u ≥ 1`, and `(|t| + 2)^(1/2) / (1/4 + t^2) ≤ 4 * (1 + t^2)^(-3/4)`!
    -- Even simpler: `log(|t| + 2) ≤ 2 * √(|t| + 2)` and `√(|t| + 2) / (1/4 + t^2) ≤ 4 * (1 +
    -- |t|)^(-3/2)`!
    have hint_rpow : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume := by
      have h1 : Integrable (Set.indicator (Set.Ioi 1) fun t : ℝ => t ^ (-(3 / 2 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) (c := (1 : ℝ))
            (by norm_num))
      have hpos : Integrable
          (fun t : ℝ => Set.indicator (Set.Ioi 1) (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (t + 1))
          volume := h1.comp_add_right (1 : ℝ)
      have hneg : Integrable
          (fun t : ℝ => Set.indicator (Set.Ioi 1) (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (-t + 1))
          volume := hpos.comp_neg
      refine Integrable.mono' (hpos.add hneg)
        (Continuous.aestronglyMeasurable
          (Continuous.rpow (by fun_prop) continuous_const fun t => Or.inl (by positivity)))
        ?_
      have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae0] with t ht0
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases lt_or_gt_of_ne ht0 with hlt | hgt
      · have hpos_val : Set.indicator (Set.Ioi 1) (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (t + 1) = 0 :=
          Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith) _
        have hneg_val : Set.indicator (Set.Ioi 1) (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (-t + 1) =
            (-t + 1) ^ (-(3 / 2 : ℝ)) :=
          Set.indicator_of_mem (by simp [Set.mem_Ioi]; linarith) _
        rw [Pi.add_apply, hpos_val, hneg_val, zero_add, abs_of_neg hlt, add_comm]
      · have hpos_val : Set.indicator (Set.Ioi 1) (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (t + 1) =
            (t + 1) ^ (-(3 / 2 : ℝ)) :=
          Set.indicator_of_mem (by simp [Set.mem_Ioi]; linarith) _
        have hneg_val : Set.indicator (Set.Ioi 1) (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (-t + 1) = 0 :=
          Set.indicator_of_notMem (by simp [Set.mem_Ioi]; linarith) _
        rw [Pi.add_apply, hpos_val, hneg_val, add_zero, abs_of_pos hgt, add_comm]
    refine Integrable.mono' (hint_rpow.const_mul 32)
      (Continuous.aestronglyMeasurable (by
        refine Continuous.mul (Continuous.log (by fun_prop) fun t => by positivity)
          (Continuous.inv₀ (by fun_prop) fun t => by positivity)))
      (Filter.Eventually.of_forall fun t => ?_)
    have hlog_le : Real.log (|t| + 2) ≤ 2 * Real.sqrt (|t| + 2) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (|t| + 2))
      have h2 : Real.log (|t| + 2) = 2 * Real.log (Real.sqrt (|t| + 2)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      linarith
    have hsq_le : Real.sqrt (|t| + 2) ≤ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hle : |t| + 2 ≤ 4 * (1 + |t|) := by linarith [abs_nonneg t]
      calc (|t| + 2) ^ (1 / 2 : ℝ) ≤ (4 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 4 ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hden_ge : (1 / 8 : ℝ) * (1 + |t|) ^ 2 ≤ (1 / 4 : ℝ) + t ^ 2 := by
      have h1 : (1 + |t|) ^ 2 ≤ 2 + 2 * t ^ 2 := by
        have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [this]; nlinarith [sq_nonneg (1 - |t|)]
      nlinarith
    have hpos_t : 0 < 1 + |t| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg t]))
      (by positivity))]
    calc Real.log (|t| + 2) * ((1 / 4 : ℝ) + t ^ 2)⁻¹
        ≤ (4 * (1 + |t|) ^ (1 / 2 : ℝ)) * ((1 / 8 : ℝ) * (1 + |t|) ^ 2)⁻¹ :=
          mul_le_mul (by linarith) (inv_anti₀ (by positivity) hden_ge) (by positivity)
            (by positivity)
      _ = 32 * ((1 + |t|) ^ (1 / 2 : ℝ) * ((1 + |t|) ^ (2 : ℝ))⁻¹) := by
          rw [mul_inv, Real.rpow_two]; ring
      _ = 32 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg hpos_t.le, ← Real.rpow_add hpos_t]
          norm_num
  set I₁ : ℝ := ∫ t : ℝ, ((1 / 4 : ℝ) + t ^ 2)⁻¹
  set I₂ : ℝ := ∫ t : ℝ, Real.log (|t| + 2) * ((1 / 4 : ℝ) + t ^ 2)⁻¹
  have hI1_nn : 0 ≤ I₁ := integral_nonneg fun _ => by positivity
  have hI2_nn : 0 ≤ I₂ := integral_nonneg fun t =>
    mul_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  let C_V : ℝ := (2 * Real.pi)⁻¹ * C_L * (I₁ + I₂ + 1)
  refine ⟨C_V, by positivity, fun L x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hcont : Continuous (fun t : ℝ =>
      negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
        ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
          (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun t => ?_
      set s : ℂ := (-(1 / 2 : ℝ) : ℂ) + t * I
      have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
      have hΛ : AnalyticAt ℂ (logDeriv L.data.entireCompletion) s :=
        L.analyticAt_logDeriv_entireCompletion_of_ne_zero
          (L.entireCompletion_ne_zero_of_re_nonpos (by simp [s]))
      have hGP : AnalyticAt ℂ (gammaPolarPart L) s :=
        L.analyticAt_gammaPolarPart_of_re_gt (by simp [s]; norm_num) hs0 hs1
      have hneg : AnalyticAt ℂ (negLogDerivL L.data) s := by
        have : negLogDerivL L.data =
          fun w => -logDeriv L.data.entireCompletion w + gammaPolarPart L w :=
          funext L.negLogDerivL_eq_neg_add_gammaPolarPart
        rw [this]; exact hΛ.neg.add hGP
      have hline : ContinuousAt (fun u : ℝ => (-(1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) t :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact ContinuousAt.comp (f := fun u : ℝ => (-(1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)
        hneg.continuousAt hline
    · refine continuous_iff_continuousAt.mpr fun t => ?_
      set s : ℂ := (-(1 / 2 : ℝ) : ℂ) + t * I
      have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hs_m1 : s ≠ -1 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hline : ContinuousAt (fun u : ℝ => (-(1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) t :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact ContinuousAt.comp (f := fun u : ℝ => (-(1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)
        (rieszFactor_analyticAt hx0 hs0 hs_m1).continuousAt hline
  have hnorm_pt : ∀ t : ℝ,
      ‖negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
        ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
          (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))‖ ≤
      C_L * Real.sqrt x * (Real.log (L.data.conductor : ℕ) * ((1 / 4 : ℝ) + t ^ 2)⁻¹ +
        (L.data.degree : ℝ) * (Real.log (|t| + 2) * ((1 / 4 : ℝ) + t ^ 2)⁻¹)) := by
    intro t
    set s : ℂ := (-(1 / 2 : ℝ) : ℂ) + t * I
    rw [norm_mul, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre_s1 : (s + 1).re = 1 / 2 := by simp [s]; norm_num
    rw [hre_s1, ← Real.sqrt_eq_rpow]
    have hden : ‖s‖ * ‖s + 1‖ = (1 / 4 : ℝ) + t ^ 2 := by
      have h1 : ‖s‖ = Real.sqrt ((1 / 4 : ℝ) + t ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [s]; ring_nf
      have h2 : ‖s + 1‖ = Real.sqrt ((1 / 4 : ℝ) + t ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [s]; ring_nf
      rw [h1, h2, Real.mul_self_sqrt (by positivity)]
    rw [hden]
    have h1 := hCL L t
    calc ‖negLogDerivL L.data s‖ * (Real.sqrt x / ((1 / 4 : ℝ) + t ^ 2))
        ≤ (C_L * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|t| + 2))) *
            (Real.sqrt x / ((1 / 4 : ℝ) + t ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hdom_int : Integrable (fun t : ℝ =>
      C_L * Real.sqrt x * (Real.log (L.data.conductor : ℕ) * ((1 / 4 : ℝ) + t ^ 2)⁻¹ +
        (L.data.degree : ℝ) * (Real.log (|t| + 2) * ((1 / 4 : ℝ) + t ^ 2)⁻¹))) volume :=
    ((hint_base.const_mul _).add (hint_log.const_mul _)).const_mul _
  have hint_f : Integrable _ volume :=
    Integrable.mono' hdom_int hcont.aestronglyMeasurable (Filter.Eventually.of_forall hnorm_pt)
  refine ⟨hint_f, ?_⟩
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hle_int : ‖∫ t : ℝ, negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
        ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
          (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1)))‖ ≤
      C_L * Real.sqrt x * (Real.log (L.data.conductor : ℕ) * I₁ + (L.data.degree : ℝ) * I₂) := by
    calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, C_L * Real.sqrt x * (Real.log (L.data.conductor : ℕ) * ((1 / 4 : ℝ) + t ^ 2)⁻¹ +
            (L.data.degree : ℝ) * (Real.log (|t| + 2) * ((1 / 4 : ℝ) + t ^ 2)⁻¹)) :=
          integral_mono hint_f.norm hdom_int hnorm_pt
      _ = C_L * Real.sqrt x * (Real.log (L.data.conductor : ℕ) * I₁ +
        (L.data.degree : ℝ) * I₂) := by
          rw [integral_const_mul, integral_add (hint_base.const_mul _) (hint_log.const_mul _),
            integral_const_mul, integral_const_mul]
  have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hcomb : Real.log (L.data.conductor : ℕ) * I₁ + (L.data.degree : ℝ) * I₂ ≤
      (I₁ + I₂ + 1) * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) L.data.degree]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * (C_L * Real.sqrt x *
          (Real.log (L.data.conductor : ℕ) * I₁ + (L.data.degree : ℝ) * I₂)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (C_L * Real.sqrt x *
          ((I₁ + I₂ + 1) * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)))) := by
        gcongr
    _ = C_V * Real.sqrt x * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ)) := by
        dsimp only [C_V]; ring

/-- **Exact Riesz-smoothed explicit formula** for any `StandardLData` record `L` and `x ≥ 1`:
`rieszPsi1C L.vonMangoldtCoeff x =
  m₁ * x^2 / 2 - ∑' ρ, m_ρ * x^(ρ+1)/(ρ(ρ+1)) - Λ₀'/Λ₀(0) * x + Res₀(G_L * F_x) +
    LeftIntegral(x)`. -/
theorem rieszPsi1C_exact_explicit_formula (L : StandardLData) {x : ℝ} (hx : 1 ≤ x) :
    rieszPsi1C L.vonMangoldtCoeff x =
      (L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
      (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) -
      logDeriv L.data.entireCompletion 0 * (x : ℂ) +
      TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0 +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
        negLogDerivL L.data ((-(1 / 2 : ℝ) : ℂ) + t * I) *
          ((x : ℂ) ^ (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1) /
            (((-(1 / 2 : ℝ) : ℂ) + t * I) * (((-(1 / 2 : ℝ) : ℂ) + t * I) + 1))) := by
  have hx0 : 0 < x := by linarith
  set F : ℂ → ℂ := fun z => negLogDerivL L.data z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))
  -- Step 1: Identify `rieszPsi1C L.vonMangoldtCoeff x` with `(2π)⁻¹ ∫ F(2 + it) dt`.
  have hright_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F ((2 : ℂ) + t * I) =
      rieszPsi1C L.vonMangoldtCoeff x := by
    have hcongr : (fun t : ℝ => F ((2 : ℂ) + t * I)) = fun t : ℝ =>
        LSeries L.vonMangoldtCoeff ((2 : ℂ) + t * I) *
          ((x : ℂ) ^ (((2 : ℂ) + t * I) + 1) / (((2 : ℂ) + t * I) * (((2 : ℂ) + t * I) + 1))) := by
      funext t; dsimp only [F]
      rw [L.negLogDerivL_eq_LSeries _ (by norm_num)]
    rw [hcongr]
    exact rieszPsi1C_eq_vertical_integral L.LSeriesSummable_two hx
  -- Integrability on `Re s = 2` and `Re s = -1/2`.
  obtain ⟨C_V, _, hV⟩ := exists_left_vertical_integrable_and_bound
  have hint_left : Integrable (fun t : ℝ => F ((-(1 / 2 : ℝ) : ℂ) + t * I)) volume := (hV L hx).1
  have hint_right : Integrable (fun t : ℝ => F ((2 : ℂ) + t * I)) volume := by
    have hcont : Continuous (fun t : ℝ => F ((2 : ℂ) + t * I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      set s : ℂ := (2 : ℂ) + t * I
      have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have hs_m1 : s ≠ -1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
      have hΛ := L.analyticAt_logDeriv_entireCompletion_of_ne_zero
        (L.nonvanishing_re_ge_one s (by simp [s]))
      have hGP := L.analyticAt_gammaPolarPart_of_re_gt (by simp [s]; norm_num) hs0 hs1
      have hneg : AnalyticAt ℂ (negLogDerivL L.data) s := by
        have : negLogDerivL L.data =
          fun w => -logDeriv L.data.entireCompletion w + gammaPolarPart L w :=
          funext L.negLogDerivL_eq_neg_add_gammaPolarPart
        rw [this]; exact hΛ.neg.add hGP
      have hline : ContinuousAt (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) t :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact ContinuousAt.comp (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * I)
        (hneg.mul (rieszFactor_analyticAt hx0 hs0 hs_m1)).continuousAt hline
    obtain ⟨C_2, _, _⟩ := exists_norm_logDeriv_entireCompletion_two_le
    set C_Λ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖
    have hbase : Integrable (fun t : ℝ => (4 + t ^ 2)⁻¹) volume := by
      have h := integrable_inv_one_add_sq.comp_mul_right' (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
      refine (h.const_mul (4 : ℝ)⁻¹).congr (Filter.Eventually.of_forall fun t => ?_)
      have hne : (4 : ℝ) + t ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    refine Integrable.mono' (hbase.const_mul ((L.data.degree : ℝ) * C_Λ * x ^ 3))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [F]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre3 : (((2 : ℂ) + t * I) + 1).re = ((3 : ℕ) : ℝ) := by norm_num
    rw [hre3, Real.rpow_natCast]
    have hden : 4 + t ^ 2 ≤ ‖(2 : ℂ) + t * I‖ * ‖(2 : ℂ) + t * I + 1‖ := by
      have h1 : Real.sqrt (4 + t ^ 2) ≤ ‖(2 : ℂ) + t * I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; apply Real.sqrt_le_sqrt; simp; linarith
      have h2 : Real.sqrt (4 + t ^ 2) ≤ ‖(2 : ℂ) + t * I + 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]; apply Real.sqrt_le_sqrt; simp; linarith
      calc 4 + t ^ 2 = Real.sqrt (4 + t ^ 2) * Real.sqrt (4 + t ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ _ := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    have hbd_L : ‖negLogDerivL L.data ((2 : ℂ) + t * I)‖ ≤ (L.data.degree : ℝ) * C_Λ := by
      rw [L.negLogDerivL_eq_LSeries _ (by norm_num), LSeries]
      have hΛ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 := by
        simpa using ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
      have hsum : Summable fun n : ℕ => ‖LSeries.term L.vonMangoldtCoeff ((2 : ℂ) + t * I) n‖ :=
        (L.LSeriesSummable_two.of_re_le_re (by simp)).norm
      calc ‖∑' n, LSeries.term L.vonMangoldtCoeff ((2 : ℂ) + t * I) n‖
          ≤ ∑' n, ‖LSeries.term L.vonMangoldtCoeff ((2 : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm hsum
        _ ≤ ∑' n, (L.data.degree : ℝ) *
              ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖ := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsum (hΛ.norm.mul_left _)
            by_cases hn : n = 0
            · simp [hn, LSeries.term]
            · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
              simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
                Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
                show ((2 : ℂ) + t * I).re = (2 : ℂ).re by simp, ← mul_div_assoc]
              exact div_le_div_of_nonneg_right (L.norm_vonMangoldtCoeff_le n) (by positivity)
        _ = (L.data.degree : ℝ) * C_Λ := tsum_mul_left
    have hfrac : x ^ 3 / (‖(2 : ℂ) + t * I‖ * ‖(2 : ℂ) + t * I + 1‖) ≤ x ^ 3 * (4 + t ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
    calc ‖negLogDerivL L.data ((2 : ℂ) + t * I)‖ * (x ^ 3 / (‖(2 : ℂ) + t * I‖ * ‖(2 : ℂ) + t * I +
      1‖))
        ≤ ((L.data.degree : ℝ) * C_Λ) * (x ^ 3 * (4 + t ^ 2)⁻¹) :=
          mul_le_mul hbd_L hfrac (by positivity)
            (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => norm_nonneg _))
      _ = _ := by ring
  -- Step 2: Residue of `F` at `s = 0` splits cleanly into `-logDeriv Λ₀ 0 * x + Res₀(gammaPolarPart
  -- * rieszFactor)`.
  have hres0_F : TauCeti.Contour.residue F 0 =
      -logDeriv L.data.entireCompletion 0 * (x : ℂ) +
      TauCeti.Contour.residue
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) 0 := by
    have hsplit : F = (fun z => -logDeriv L.data.entireCompletion z *
          ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) +
        (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) := by
      funext z; dsimp only [F, Pi.add_apply]; rw [L.negLogDerivL_eq_neg_add_gammaPolarPart, add_mul]
    rw [hsplit]
    rw [TauCeti.Contour.residue_add
      (f := fun z => -logDeriv L.data.entireCompletion z * ((x : ℂ) ^ (z + 1) / (z * (z + 1))))
      (g := fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1))))
      ((L.meromorphicAt_logDeriv_entireCompletion 0).neg.mul (meromorphicAt_rieszFactor hx0 0))
      (L.meromorphicAt_gammaPolarPart_zero.mul (meromorphicAt_rieszFactor hx0 0))]
    congr 1
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      ((L.meromorphicAt_logDeriv_entireCompletion 0).neg.mul (meromorphicAt_rieszFactor hx0 0)) ?_
    have hΛ0 := L.analyticAt_logDeriv_entireCompletion_of_ne_zero L.entireCompletion_zero_ne_zero
    have hnum_an : AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1) / (z + 1)) 0 := by
      refine AnalyticAt.div ?_ (analyticAt_id.add analyticAt_const) (by norm_num)
      exact (Differentiable.analyticAt (fun z => DifferentiableAt.const_cpow
        (differentiableAt_id.add (differentiableAt_const 1))
        (Or.inl (ofReal_ne_zero.mpr hx0.ne'))) 0)
    have ht : Tendsto (fun z : ℂ => -logDeriv L.data.entireCompletion z * ((x : ℂ) ^ (z + 1) / (z +
      1)))
        (𝓝[≠] (0 : ℂ)) (𝓝 (-logDeriv L.data.entireCompletion 0 * (x : ℂ))) := by
      have hval : (x : ℂ) ^ ((0 : ℂ) + 1) / ((0 : ℂ) + 1) = (x : ℂ) := by simp
      have hprod : AnalyticAt ℂ
          (fun z : ℂ => -logDeriv L.data.entireCompletion z * ((x : ℂ) ^ (z + 1) / (z + 1))) 0 :=
        hΛ0.neg.mul hnum_an
      simpa [hval] using hprod.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    field_simp [hz]
    ring
  -- Step 3: For each `k ≥ 2`, choose good height `T_k ∈ [k, k + 1]` and apply the residue theorem.
  obtain ⟨C_H, hCH_pos, hgood⟩ := exists_good_height_and_bound
  choose T hTk_lo hTk_hi hTk_avoid hTk_bd using fun k : ℕ => hgood L (k + 2) (by omega)
  have hT_atTop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun k => hTk_lo k)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hrect : ∀ k : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-(T k))..(T k), F ((2 : ℂ) + t * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-(T k))..(T k), F ((-(1 / 2 : ℝ) : ℂ) + t * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ σ in (-(1 / 2 : ℝ))..(2 : ℝ), F ((σ : ℂ) + (-(T k) : ℝ) * I)) -
         (∫ σ in (-(1 / 2 : ℝ))..(2 : ℝ), F ((σ : ℂ) + (T k : ℝ) * I))) =
      (L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
      (∑ ρ ∈ L.zeroFinset (T k),
        (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) +
      TauCeti.Contour.residue F 0 := by
    intro k
    set Tk := T k
    have hTk_ge2 : (2 : ℝ) ≤ Tk := by
      have := hTk_lo k; push_cast at this; linarith
    set z₀ : ℂ := (-(1 / 2 : ℝ) : ℂ) + (-Tk : ℝ) * I
    set w₀ : ℂ := (2 : ℂ) + (Tk : ℝ) * I
    have hz₀_re : z₀.re = -(1 / 2 : ℝ) := by simp [z₀]
    have hz₀_im : z₀.im = -Tk := by simp [z₀]
    have hw₀_re : w₀.re = 2 := by simp [w₀]
    have hw₀_im : w₀.im = Tk := by simp [w₀]
    set U : Set ℂ := {z : ℂ | -(3 / 4 : ℝ) < z.re ∧ |z.im| < Tk + 1 / 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hU_sub : Rectangle z₀ w₀ ⊆ U := by
      intro s hs
      rw [Complex.mem_rectangle_iff (by rw [hz₀_re, hw₀_re]; norm_num)
        (by rw [hz₀_im, hw₀_im]; linarith)] at hs
      rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hs
      exact ⟨by linarith [hs.1.1], abs_lt.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    set S : Finset ℂ := insert 0 (insert 1 (L.zeroFinset (Tk + 1)))
    have hU_diff : DifferentiableOn ℂ F (U \ (↑S : Set ℂ)) := by
      intro s hs
      have hsU := hs.1
      have hsS := hs.2
      simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_zeroFinset_iff,
        not_or] at hsS
      have hs0 : s ≠ 0 := hsS.1
      have hs1 : s ≠ 1 := hsS.2.1
      have hs_m1 : s ≠ -1 := fun h => by
        subst h; have h1 := hsU.1; simp at h1; linarith
      have hs_nz : L.data.entireCompletion s ≠ 0 := by
        intro h0; exact hsS.2.2 ⟨h0, by linarith [hsU.2]⟩
      have hΛ := L.analyticAt_logDeriv_entireCompletion_of_ne_zero hs_nz
      have hGP := L.analyticAt_gammaPolarPart_of_re_gt hsU.1 hs0 hs1
      have hneg : AnalyticAt ℂ (negLogDerivL L.data) s := by
        have : negLogDerivL L.data =
          fun w => -logDeriv L.data.entireCompletion w + gammaPolarPart L w :=
          funext L.negLogDerivL_eq_neg_add_gammaPolarPart
        rw [this]; exact hΛ.neg.add hGP
      exact (hneg.mul
        (rieszFactor_analyticAt hx0 hs0 hs_m1)).differentiableAt.differentiableWithinAt
    have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt F s := by
      intro s _ hsU
      have hs_m : MeromorphicAt (negLogDerivL L.data) s := by
        have : negLogDerivL L.data =
          fun w => -logDeriv L.data.entireCompletion w + gammaPolarPart L w :=
          funext L.negLogDerivL_eq_neg_add_gammaPolarPart
        rw [this]
        refine (L.meromorphicAt_logDeriv_entireCompletion s).neg.add ?_
        by_cases h0 : s = 0
        · subst h0; exact L.meromorphicAt_gammaPolarPart_zero
        · by_cases h1 : s = 1
          · subst h1; exact L.meromorphicAt_gammaPolarPart_one
          · exact (L.analyticAt_gammaPolarPart_of_re_gt hsU.1 h0 h1).meromorphicAt
      exact hs_m.mul (meromorphicAt_rieszFactor hx0 s)
    have hfr_not_S : ∀ s ∈ frontier (Rectangle z₀ w₀), s ∉ (↑S : Set ℂ) := by
      intro s hs hmem
      simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
        mem_zeroFinset_iff] at hmem
      rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
        Complex.mem_reProdIm] at hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hs
      rcases hmem with rfl | rfl | ⟨hρ0, _⟩
      · rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
        · simp only [zero_im] at him
          rcases him with h | h <;> linarith
        · simp only [zero_re] at hre
          rcases hre with h | h <;> linarith
      · rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
        · simp only [one_im] at him
          rcases him with h | h <;> linarith
        · simp only [one_re] at hre
          rcases hre with h | h <;> linarith
      · have hstrip := L.re_mem_Ioo_of_zero hρ0
        have havoid := hTk_avoid k s hρ0
        rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
        · rcases him with h | h
          · exact havoid.2 h
          · exact havoid.1 h
        · rcases hre with h | h <;> linarith [hstrip.1, hstrip.2]
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous (U := U) (S := S)
      hU_open hU_diff hmero (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ => hU_sub (Complex.rectBoundary_mem_rectangle t))
      (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
      (fun t _ => hfr_not_S _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hU_sub)
    have hcont_fr : ContinuousOn F (frontier (Rectangle z₀ w₀)) := fun s hs =>
      (hU_diff.continuousOn s ⟨hU_sub ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs),
        hfr_not_S s hs⟩).mono fun w hw =>
        ⟨hU_sub ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hw), hfr_not_S w hw⟩
    rw [Complex.integral_rectBoundary hcont_fr] at hres
    simp only [hz₀_re, hz₀_im, hw₀_re, hw₀_im, smul_eq_mul] at hres
    -- Evaluate the sum `∑ s ∈ S, windingNumber * residue F s`.
    have h0_not_Z : (0 : ℂ) ∉ L.zeroFinset (Tk + 1) := fun h =>
      L.entireCompletion_zero_ne_zero ((L.mem_zeroFinset_iff _ _).mp h).1
    have h1_not_Z : (1 : ℂ) ∉ L.zeroFinset (Tk + 1) := fun h =>
      L.nonvanishing_re_ge_one 1 (by simp) ((L.mem_zeroFinset_iff _ _).mp h).1
    have hsum_S : ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
          TauCeti.Contour.residue F s =
        (L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
        (∑ ρ ∈ L.zeroFinset Tk, (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) +
        TauCeti.Contour.residue F 0 := by
      rw [show S = insert 0 (insert 1 (L.zeroFinset (Tk + 1))) from rfl,
        Finset.sum_insert (by simp [h0_not_Z]),
        Finset.sum_insert h1_not_Z]
      have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 0 = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨by rw [hz₀_re, hw₀_re]; constructor <;> norm_num,
           by
            have h0im : (0 : ℂ).im = 0 := rfl
            rw [hz₀_im, hw₀_im]; constructor <;> linarith⟩
      have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 1 = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          ⟨by rw [hz₀_re, hw₀_re]; constructor <;> norm_num,
           by
            have h1im : (1 : ℂ).im = 0 := rfl
            rw [hz₀_im, hw₀_im]; constructor <;> linarith⟩
      have hres1 : TauCeti.Contour.residue F 1 = (L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) := by
        have h := L.residue_negLogDerivL_mul_one
          (rieszFactor_analyticAt hx0 one_ne_zero (by norm_num))
        have hval : (x : ℂ) ^ ((1 : ℂ) + 1) / (1 * (1 + 1)) = (x : ℂ) ^ 2 / 2 := by
          rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
          norm_num
        dsimp only [F]; rw [h, hval]
      have hsum_Z : ∑ ρ ∈ L.zeroFinset (Tk + 1),
            TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ρ *
              TauCeti.Contour.residue F ρ =
          -(∑ ρ ∈ L.zeroFinset Tk,
            (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) := by
        rw [← Finset.sum_neg_distrib]
        have hsub_Z : L.zeroFinset Tk ⊆ L.zeroFinset (Tk + 1) := by
          intro ρ hρ; rw [mem_zeroFinset_iff] at hρ ⊢; exact ⟨hρ.1, by linarith [hρ.2]⟩
        rw [← Finset.sum_subset hsub_Z]
        · refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [mem_zeroFinset_iff] at hρ
          have hstrip := L.re_mem_Ioo_of_zero hρ.1
          have havoid := hTk_avoid k ρ hρ.1
          have him_lt : |ρ.im| < Tk := lt_of_le_of_ne hρ.2 fun heq => by
            rcases abs_eq (by linarith : 0 ≤ Tk) |>.mp heq with h | h
            · exact havoid.1 h
            · exact havoid.2 h
          have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ρ = 1 :=
            TauCeti.Contour.windingNumber_rectBoundary_eq_one
              ⟨by rw [hz₀_re, hw₀_re]; constructor <;> linarith [hstrip.1, hstrip.2],
               by rw [hz₀_im, hw₀_im]; exact abs_lt.mp him_lt⟩
          rw [hwρ, one_mul]
          have hρ0 : ρ ≠ 0 := fun h => by subst h; simp at hstrip
          have hρ1 : ρ ≠ 1 := fun h => by subst h; simp at hstrip
          have hρm1 : ρ ≠ -1 := fun h => by subst h; simp at hstrip; linarith
          have hg_an := rieszFactor_analyticAt hx0 hρ0 hρm1
          have hsplit : F = (fun z => -logDeriv L.data.entireCompletion z *
                ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) +
              (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) := by
            funext z; dsimp only [F, Pi.add_apply]
            rw [L.negLogDerivL_eq_neg_add_gammaPolarPart, add_mul]
          have hgam_an : AnalyticAt ℂ
              (fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1)))) ρ :=
            (L.analyticAt_gammaPolarPart_of_re_gt (by linarith [hstrip.1]) hρ0 hρ1).mul hg_an
          rw [hsplit]
          rw [TauCeti.Contour.residue_add
              (f := fun z => -logDeriv L.data.entireCompletion z *
                ((x : ℂ) ^ (z + 1) / (z * (z + 1))))
              (g := fun z => gammaPolarPart L z * ((x : ℂ) ^ (z + 1) / (z * (z + 1))))
              ((L.meromorphicAt_logDeriv_entireCompletion ρ).neg.mul hg_an.meromorphicAt)
              hgam_an.meromorphicAt,
            TauCeti.Contour.residue_eq_zero_of_analyticAt hgam_an,
            add_zero, L.residue_neg_logDeriv_entireCompletion_mul hρ.1 hg_an, neg_mul]
        · intro ρ hρ hnot
          rw [mem_zeroFinset_iff] at hρ hnot
          have him_gt : Tk < |ρ.im| := lt_of_not_ge fun hle => hnot ⟨hρ.1, hle⟩
          have hout : ρ ∉ Rectangle z₀ w₀ := by
            rw [Complex.mem_rectangle_iff (by rw [hz₀_re, hw₀_re]; norm_num)
              (by rw [hz₀_im, hw₀_im]; linarith), hz₀_im, hw₀_im]
            intro h; exact not_le_of_gt him_gt (abs_le.mpr h.2)
          rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hout, zero_mul]
      rw [hw0, hw1, one_mul, one_mul, hres1, hsum_Z]
      ring
    rw [hsum_S] at hres
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at hres
    have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [hcast]
    apply mul_left_cancel₀ h2piI_ne
    simp only [Complex.ofReal_neg]
    rw [← hres]
    field_simp [h2piI_ne, Real.pi_ne_zero, I_ne_zero]
    ring
  -- Step 4: Take `k → ∞` on both sides of `hrect k`!
  have hlim_right : Tendsto (fun k : ℕ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-(T k))..(T k), F ((2 : ℂ) + t * I))
      atTop (𝓝 (rieszPsi1C L.vonMangoldtCoeff x)) := by
    rw [← hright_eq]
    exact (intervalIntegral_tendsto_integral hint_right
      (tendsto_neg_atTop_atBot.comp hT_atTop) hT_atTop).const_mul _
  have hlim_left : Tendsto (fun k : ℕ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-(T k))..(T k), F ((-(1 / 2 : ℝ) : ℂ) + t * I))
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F ((-(1 / 2 : ℝ) : ℂ) + t * I))) :=
    (intervalIntegral_tendsto_integral hint_left
      (tendsto_neg_atTop_atBot.comp hT_atTop) hT_atTop).const_mul _
  have hlim_horiz : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      Tendsto (fun k : ℕ => ∫ σ in (-(1 / 2 : ℝ))..(2 : ℝ), F ((σ : ℂ) + (sgn * T k : ℝ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    -- `‖F(σ ± i T_k)‖ ≤ C_H * (log N + deg * log(T_k + 2))^2 * x^3 / T_k^2 → 0`.
    have hdom_zero : Tendsto (fun k : ℕ =>
        (5 / 2 : ℝ) * (C_H * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (T k + 2)) ^ 2 * x ^ 3 / (T k) ^ 2)) atTop (𝓝 0) := by
      -- Since `log(T + 2) ≤ 4 * (T + 2)^(1/4) ≤ 8 * T^(1/4)` for `T ≥ 2`, the numerator is
      -- `O(T^(1/2))`,
      -- divided by `T^2` gives `O(T^(-3/2)) ≤ O(T^(-1)) → 0`!
      set A : ℝ := Real.log (L.data.conductor : ℕ)
      set D : ℝ := (L.data.degree : ℝ)
      have hA_nn : 0 ≤ A := Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
      have hD_nn : 0 ≤ D := Nat.cast_nonneg _
      have hbound : ∀ k : ℕ,
          ‖(5 / 2 : ℝ) * (C_H * (A + D * Real.log (T k + 2)) ^ 2 * x ^ 3 / (T k) ^ 2)‖ ≤
            ((5 / 2 : ℝ) * C_H * x ^ 3 * (A + 8 * D) ^ 2) * (T k)⁻¹ := by
        intro k
        have hTk2 : (2 : ℝ) ≤ T k := by have := hTk_lo k; push_cast at this; linarith
        have hlog_le : Real.log (T k + 2) ≤ 8 * Real.sqrt (T k) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (T k + 2))
          have h2 : Real.log (T k + 2) = 2 * Real.log (Real.sqrt (T k + 2)) := by
            rw [Real.log_sqrt (by positivity)]; ring
          have h3 : Real.sqrt (T k + 2) ≤ 2 * Real.sqrt (T k) := by
            calc Real.sqrt (T k + 2) ≤ Real.sqrt (4 * T k) := Real.sqrt_le_sqrt (by linarith)
              _ = Real.sqrt 4 * Real.sqrt (T k) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (T k) := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith [Real.sqrt_nonneg (T k)]
        have hAD : A + D * Real.log (T k + 2) ≤ (A + 8 * D) * Real.sqrt (T k) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (T k) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
          have h2 : D * Real.log (T k + 2) ≤ 8 * D * Real.sqrt (T k) := by
            calc D * Real.log (T k + 2) ≤ D * (8 * Real.sqrt (T k)) :=
                  mul_le_mul_of_nonneg_left hlog_le hD_nn
              _ = 8 * D * Real.sqrt (T k) := by ring
          nlinarith
        have hsq : (A + D * Real.log (T k + 2)) ^ 2 ≤ (A + 8 * D) ^ 2 * T k := by
          calc (A + D * Real.log (T k + 2)) ^ 2
              ≤ ((A + 8 * D) * Real.sqrt (T k)) ^ 2 := by
                have hnn : 0 ≤ A + D * Real.log (T k + 2) :=
                  add_nonneg hA_nn (mul_nonneg hD_nn (Real.log_nonneg (by linarith)))
                exact sq_le_sq' (by linarith) hAD
            _ = (A + 8 * D) ^ 2 * Real.sqrt (T k) ^ 2 := by ring
            _ = (A + 8 * D) ^ 2 * T k := by rw [Real.sq_sqrt (by linarith)]
        have hpos : 0 < (T k) ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (5 / 2 : ℝ) * (C_H * (A + D * Real.log (T k + 2)) ^ 2 * x ^ 3 / (T k) ^ 2)
            ≤ (5 / 2 : ℝ) * (C_H * ((A + 8 * D) ^ 2 * T k) * x ^ 3 / (T k) ^ 2) := by gcongr
          _ = ((5 / 2 : ℝ) * C_H * x ^ 3 * (A + 8 * D) ^ 2) * (T k)⁻¹ := by
              field_simp [show T k ≠ 0 by linarith]
      refine squeeze_zero_norm hbound ?_
      simpa using (tendsto_inv_atTop_zero.comp hT_atTop).const_mul
        ((5 / 2 : ℝ) * C_H * x ^ 3 * (A + 8 * D) ^ 2)
    refine squeeze_zero_norm (fun k => ?_) hdom_zero
    have hTk2 : (2 : ℝ) ≤ T k := by have := hTk_lo k; push_cast at this; linarith
    have hbd_pt : ∀ σ ∈ Set.uIoc (-(1 / 2 : ℝ)) (2 : ℝ),
        ‖F ((σ : ℂ) + (sgn * T k : ℝ) * I)‖ ≤
          C_H * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T k + 2)) ^ 2 *
            x ^ 3 / (T k) ^ 2 := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hσ
      have h1 := hTk_bd k σ ⟨hσ.1.le, hσ.2⟩ sgn hsgn
      dsimp only [F]
      rw [norm_mul, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (((σ : ℂ) + (sgn * T k : ℝ) * I) + 1).re ≤ 3 := by simp; linarith [hσ.2]
      have hpow : x ^ (((σ : ℂ) + (sgn * T k : ℝ) * I) + 1).re ≤ x ^ 3 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx hre
      have habs : |sgn * T k| = T k := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < T k)]; rcases hsgn with rfl | rfl <;> simp
      have hn1 : T k ≤ ‖(σ : ℂ) + (sgn * T k : ℝ) * I‖ := by
        simpa [habs] using Complex.abs_im_le_norm ((σ : ℂ) + (sgn * T k : ℝ) * I)
      have hn2 : T k ≤ ‖(σ : ℂ) + (sgn * T k : ℝ) * I + 1‖ := by
        simpa [habs] using Complex.abs_im_le_norm ((σ : ℂ) + (sgn * T k : ℝ) * I + 1)
      have hden : (T k) ^ 2 ≤
        ‖(σ : ℂ) + (sgn * T k : ℝ) * I‖ * ‖(σ : ℂ) + (sgn * T k : ℝ) * I + 1‖ := by
        rw [sq]; exact mul_le_mul hn1 hn2 (by linarith) (norm_nonneg _)
      have hfrac : x ^ (((σ : ℂ) + (sgn * T k : ℝ) * I) + 1).re /
          (‖(σ : ℂ) + (sgn * T k : ℝ) * I‖ * ‖(σ : ℂ) + (sgn * T k : ℝ) * I + 1‖) ≤
          x ^ 3 / (T k) ^ 2 :=
        div_le_div₀ (by positivity) hpow (by positivity) hden
      calc ‖negLogDerivL L.data ((σ : ℂ) + (sgn * T k : ℝ) * I)‖ *
            (x ^ (((σ : ℂ) + (sgn * T k : ℝ) * I) + 1).re /
              (‖(σ : ℂ) + (sgn * T k : ℝ) * I‖ * ‖(σ : ℂ) + (sgn * T k : ℝ) * I + 1‖))
          ≤ (C_H * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T k +
            2)) ^ 2) *
              (x ^ 3 / (T k) ^ 2) :=
            mul_le_mul h1 hfrac (by positivity) (by positivity)
        _ = _ := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
    have habs : |(2 : ℝ) - -(1 / 2 : ℝ)| = 5 / 2 := by norm_num
    rw [habs] at hle; linarith
  have hlim_zeros : Tendsto (fun k : ℕ =>
      ∑ ρ ∈ L.zeroFinset (T k),
        (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))
      atTop (𝓝 (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
        (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))))) := by
    have hhs := (L.summable_zero_rieszTerm hx).hasSum
    rw [HasSum] at hhs
    -- Each `L.zeroFinset (T k)` embeds into a finset `F k` of the support, and every finset `A`
    -- is eventually contained in `F k`.
    let F : ℕ → Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support := fun k =>
      (L.zeroFinset (T k)).attach.image fun ⟨ρ, hρ⟩ =>
        ⟨ρ, by
          have hord := (L.zeroOrder_ne_zero_iff ρ).mpr ((L.mem_zeroFinset_iff _ _).mp hρ).1
          rw [Function.mem_support]; intro hd; simp [zeroOrder_eq_toNat, hd] at hord⟩
    have hsum_eq : ∀ k : ℕ,
        ∑ ρ ∈ L.zeroFinset (T k), (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
        ∑ ρ ∈ F k, (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := by
      intro k
      dsimp only [F]
      rw [Finset.sum_image (by intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h))]
      exact (Finset.sum_attach (L.zeroFinset (T k))
        (fun ρ => (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))))).symm
    simp_rw [hsum_eq]
    refine hhs.comp ?_
    rw [SummationFilter.unconditional_filter, tendsto_atTop]
    intro A
    rw [Filter.eventually_atTop]
    by_cases hA : A.Nonempty
    · set M_A : ℝ := A.sup' hA fun ρ => |(ρ : ℂ).im|
      have hev := hT_atTop.eventually (eventually_ge_atTop M_A)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun k hk ρ hρA => ?_⟩
      have hρ_zero : L.data.entireCompletion ρ = 0 := by
        refine (L.zeroOrder_ne_zero_iff ρ).mp ?_
        have hdiv_nn : 0 ≤ MeromorphicOn.divisor L.data.entireCompletion Set.univ ρ :=
          L.divisor_nonneg ρ
        have hne0 := Function.mem_support.mp ρ.2
        rw [zeroOrder_eq_toNat]; omega
      have him : |(ρ : ℂ).im| ≤ T k :=
        (Finset.le_sup' (s := A) (f := fun u => |(u : ℂ).im|) hρA).trans (hN k hk)
      exact Finset.mem_image.mpr ⟨⟨ρ.1, (L.mem_zeroFinset_iff _ _).mpr ⟨hρ_zero, him⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      subst hA
      exact ⟨0, fun _ _ => Finset.empty_subset _⟩
  have hlim_lhs : Tendsto (fun k : ℕ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-(T k))..(T k), F ((2 : ℂ) + t * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-(T k))..(T k), F ((-(1 / 2 : ℝ) : ℂ) + t * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        ((∫ σ in (-(1 / 2 : ℝ))..(2 : ℝ), F ((σ : ℂ) + (-(T k) : ℝ) * I)) -
         (∫ σ in (-(1 / 2 : ℝ))..(2 : ℝ), F ((σ : ℂ) + (T k : ℝ) * I))))
      atTop (𝓝 (rieszPsi1C L.vonMangoldtCoeff x -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F ((-(1 / 2 : ℝ) : ℂ) + t * I))) := by
    have hbot := hlim_horiz (-1) (Or.inr rfl)
    have htop := hlim_horiz 1 (Or.inl rfl)
    simp only [neg_one_mul, one_mul] at hbot htop
    simpa using (hlim_right.sub hlim_left).add ((hbot.sub htop).const_mul (2 * (Real.pi : ℂ) * I)⁻¹)
  have hlim_rhs : Tendsto (fun k : ℕ =>
      (L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
      (∑ ρ ∈ L.zeroFinset (T k),
        (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) +
      TauCeti.Contour.residue F 0)
      atTop (𝓝 ((L.poleOrderAtOne : ℂ) * ((x : ℂ) ^ 2 / 2) -
        (∑' ρ : (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support,
          (L.zeroOrder ρ : ℂ) * ((x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))) +
        TauCeti.Contour.residue F 0)) :=
    (tendsto_const_nhds.sub hlim_zeros).add tendsto_const_nhds
  have heq := tendsto_nhds_unique (hlim_lhs.congr hrect) hlim_rhs
  rw [hres0_F] at heq
  linear_combination heq

end StandardLData

end Papers.arxiv_2202_07961

end
