module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Washington, "Sums of Powers of
   Primes II", arXiv:2209.12845, https://arxiv.org/abs/2209.12845, DOI:
   https://doi.org/10.1007/s11139-024-00917-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_12845.Defs
public import Papers.arxiv_2209_12845.ExplicitFormula

import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Conditional RH Asymptotic for $\int_2^x \psi_k(t)\,dt$ (`arXiv:2209.12845`)

This module formalizes the second equality of Lemma 4 in Lawrence C. Washington,
*"Sums of Powers of Primes II"* (`arXiv:2209.12845`), bounding the residue and zero-sum
remainder terms in Lemma 3 under the Riemann Hypothesis to obtain
$\int_2^x \psi_k(t)\,dt = \frac{x^{k+2}}{(k+1)(k+2)} + O(x^{k + 3/2}) + O(x)$ for $k > -1$.

## Main declarations

- `Papers.arxiv_2209_12845.lemma4_asymptotic`: RH asymptotic
  $\int_2^x \psi_k(t)\,dt = \frac{x^{k + 2}}{(k + 1)(k + 2)} + O(x^{k + 3/2}) + O(x)$
  (`Lemma \ref{Lemma4}`).

## Source correspondence

- `main.tex` (lines 200–213, `Lemma \ref{Lemma4}`):
  `lemma4_asymptotic`.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2209_12845

@[expose] public section

private noncomputable def psiPowIntegrand (k x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta (s - (k : ℂ)) * (x : ℂ) ^ (s + 1) / (s * (s + 1))

private lemma meromorphicAt_riemannZeta_any (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs; filter_upwards [self_mem_nhdsWithin] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
    (RiemannZeta.analyticAt_riemannZeta₁ s).meromorphicAt).congr hgerm.symm

private lemma riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul {w : ℂ}
    (hre : w.re ≤ 0) (hne : ∀ n : ℕ, w ≠ -2 * (n + 1)) : riemannZeta w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [riemannZeta_zero]; norm_num
  have hfe := riemannZeta_one_sub (s := 1 - w)
    (fun n h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun h ↦ hw0 (sub_eq_self.mp h))
  rw [sub_sub_cancel] at hfe; rw [hfe]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_)
    (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  · rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
    exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  · rw [show (Real.pi : ℂ) * (1 - w) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
      Complex.cos_pi_div_two_sub, ne_eq, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hpiw : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ)) := by linear_combination 2 * hk
    have hwk : w = 2 * (k : ℂ) := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hpiw
    have hk_le : k ≤ 0 := by
      have := congrArg Complex.re hwk; simp at this
      exact Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    rcases eq_or_lt_of_le hk_le with rfl | hk_neg
    · exact hw0 (by simpa using hwk)
    · refine hne ((-k - 1).toNat) ?_
      have hcast : (((-k - 1).toNat : ℕ) : ℂ) = -(k : ℂ) - 1 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hwk, hcast]; ring

private lemma meromorphicOrderAt_riemannZeta_neg_two_mul_succ (m : ℕ) :
    meromorphicOrderAt riemannZeta (-((2 * (m + 1) : ℕ) : ℂ)) = 1 := by
  let w₀ : ℂ := -((2 * (m + 1) : ℕ) : ℂ)
  have hw₀1 : w₀ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [w₀] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζ_an : AnalyticAt ℂ riemannZeta w₀ := analyticOn_riemannZeta w₀ hw₀1
  rw [hζ_an.meromorphicOrderAt_eq]
  have hfe_eq : riemannZeta =ᶠ[𝓝 w₀] fun w : ℂ ↦
      2 * (2 * (Real.pi : ℂ)) ^ (w - 1) * Complex.sin ((Real.pi : ℂ) * w / 2) *
        Complex.Gamma (1 - w) * riemannZeta (1 - w) := by
    filter_upwards [((isOpen_lt Complex.continuous_re
      (continuous_const (y := (0 : ℝ)))).inter isOpen_ne).mem_nhds
      ⟨by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m], hw₀1⟩] with w hw
    have hwre : w.re < 0 := hw.1
    have h1 := riemannZeta_one_sub (s := 1 - w)
      (fun n h ↦ by
        have := congrArg Complex.re h; simp at this
        linarith [hwre, Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by have : w = 0 := sub_eq_self.mp h; rw [this, zero_re] at hwre; linarith)
    rw [sub_sub_cancel, show -(1 - w) = w - 1 by ring,
      show (Real.pi : ℂ) * (1 - w) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * w / 2 by ring,
      Complex.cos_pi_div_two_sub] at h1; rw [h1]; ring
  have hsin0 : Complex.sin ((Real.pi : ℂ) * w₀ / 2) = 0 := by
    rw [show (Real.pi : ℂ) * w₀ / 2 = -(((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
      dsimp [w₀]; push_cast; ring, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  have hζ_w₀ : riemannZeta w₀ = 0 := by rw [hfe_eq.eq_of_nhds, hsin0]; ring
  have hderiv_ne : deriv riemannZeta w₀ ≠ 0 := by
    rw [Filter.EventuallyEq.deriv_eq hfe_eq]
    let p : ℂ → ℂ := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (w - 1) *
      Complex.Gamma (1 - w) * riemannZeta (1 - w)
    have hp_diff : DifferentiableAt ℂ p w₀ :=
      ((((((hasDerivAt_id' w₀).sub_const 1).const_cpow
        (Or.inl (mul_ne_zero two_ne_zero
          (ofReal_ne_zero.mpr Real.pi_ne_zero)))).differentiableAt.const_mul _).mul
        ((Complex.differentiableAt_Gamma _ fun r hr ↦ by
          have := congrArg Complex.re hr; simp [w₀] at this
          linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) r]).comp
          w₀ ((hasDerivAt_id' w₀).const_sub 1).differentiableAt)).mul
        ((differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [w₀] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]).comp
          w₀ ((hasDerivAt_id' w₀).const_sub 1).differentiableAt))
    rw [show (fun w : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (w - 1) *
        Complex.sin ((Real.pi : ℂ) * w / 2) * Complex.Gamma (1 - w) * riemannZeta (1 - w)) =
        fun w ↦ p w * Complex.sin ((Real.pi : ℂ) * w / 2) by ext w; dsimp [p]; ring,
      deriv_fun_mul hp_diff (by fun_prop), hsin0, mul_zero, zero_add]
    have hp_ne : p w₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by
      rw [Complex.cpow_def_of_ne_zero
        (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos (by
        dsimp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m])))
      (riemannZeta_ne_zero_of_one_le_re (by simp [w₀]; linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hdsin : deriv (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / 2)) w₀ ≠ 0 := by
      have hd := (Complex.hasDerivAt_sin _).comp w₀
        (by simpa using ((hasDerivAt_id' w₀).const_mul (Real.pi : ℂ)).div_const 2 :
          HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) w₀)
      change deriv (Complex.sin ∘ fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) w₀ ≠ 0
      rw [hd.deriv, show (Real.pi : ℂ) * w₀ / 2 = -(((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ)) by
        dsimp [w₀]; push_cast; ring, Complex.cos_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      exact mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
        (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
    exact mul_ne_zero hp_ne hdsin
  rw [hζ_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ_w₀ hderiv_ne]; rfl

private lemma abs_residueTerm_le_bound {k : ℝ} (hk : -1 < k) (B : ℝ → ℝ)
    (hB_x : ∀ x : ℝ, 2 ≤ x → x ≤ B x)
    (hB_xlogx : 2 ≤ k → ∀ x : ℝ, 2 ≤ x → x * Real.log x ≤ B x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |residueTerm k x| ≤ C * B x := by
  have hsingle : ∀ s₀ : ℂ, s₀ = 0 ∨ s₀ = -1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
        |(TauCeti.Contour.residue (psiPowIntegrand k x) s₀).re| ≤ C * B x := by
    intro s₀ hs₀
    have hsk1 : s₀ - (k : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; rcases hs₀ with rfl | rfl <;> simp at this <;> linarith
    have hoth0 : (if s₀ = 0 then s₀ + 1 else s₀) ≠ 0 := by rcases hs₀ with rfl | rfl <;> norm_num
    have hden_split : ∀ s : ℂ, s * (s + 1) = (s - s₀) * (if s₀ = 0 then s + 1 else s) := by
      intro s; rcases hs₀ with rfl | rfl <;> simp; ring
    have hoth_an : AnalyticAt ℂ (fun s : ℂ ↦ (if s₀ = 0 then s + 1 else s)⁻¹) s₀ := by
      split_ifs with h0
      · exact (analyticAt_id.add analyticAt_const).inv (by rw [h0]; norm_num)
      · exact analyticAt_id.inv h0
    by_cases hζ0 : riemannZeta (s₀ - (k : ℂ)) = 0
    · have htriv : ∃ n : ℕ, s₀ - (k : ℂ) = -2 * (n + 1) := by
        by_contra hnot; push Not at hnot
        rcases hs₀ with rfl | rfl
        · by_cases hk0 : 0 ≤ k
          · exact riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul
              (by simp; linarith) hnot hζ0
          · push Not at hk0
            have hne0 : riemannZeta ((0 : ℂ) - (k : ℂ)) ≠ 0 := by
              rw [zero_sub, ← Complex.ofReal_neg]
              exact riemannZeta_ne_zero_of_real_mem_Ioo (by linarith) (by linarith)
            exact hne0 hζ0
        · exact riemannZeta_ne_zero_of_re_le_zero_of_ne_neg_two_mul
            (by simp; linarith) hnot hζ0
      obtain ⟨n, hn⟩ := htriv
      obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
        (n := 1) (meromorphicAt_riemannZeta_any (s₀ - (k : ℂ)))
        (by rw [show s₀ - (k : ℂ) = -((2 * (n + 1) : ℕ) : ℂ) by rw [hn]; push_cast; ring]
            exact_mod_cast meromorphicOrderAt_riemannZeta_neg_two_mul_succ n)
      have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
      let c₀ : ℂ := if s₀ = 0 then 1 else -1
      let H : ℝ → ℂ → ℂ := fun x s ↦
        (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) *
          ((x : ℂ) ^ (s + 1) * (if s₀ = 0 then s + 1 else s)⁻¹)
      have hH_an : ∀ x : ℝ, 0 < x → AnalyticAt ℂ (H x) s₀ := fun x hx ↦
        (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul
          (hlogg_an.comp_of_eq ((differentiable_id.sub_const (k : ℂ)).analyticAt s₀) rfl))).mul
          ((((differentiable_id.add_const (1 : ℂ)).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s₀).mul hoth_an)
      have hres_eq : ∀ x : ℝ, 0 < x →
          TauCeti.Contour.residue (psiPowIntegrand k x) s₀ =
            -c₀⁻¹ * ((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ)) +
              (c₀⁻¹ ^ 2 - logDeriv g (s₀ - (k : ℂ)) * c₀⁻¹) * (x : ℂ) ^ (s₀ + 1) := by
        intro x hx
        have hcongr : psiPowIntegrand k x =ᶠ[𝓝[≠] s₀] fun s ↦ H x s / (s - s₀) ^ 2 := by
          have ht0 : Tendsto (fun s : ℂ ↦ s - (k : ℂ)) (𝓝[≠] s₀) (𝓝 (s₀ - (k : ℂ))) := by
            have h1 : Continuous (fun s : ℂ ↦ s - (k : ℂ)) := continuous_id.sub continuous_const
            exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hmap : Tendsto (fun s : ℂ ↦ s - (k : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (s₀ - (k : ℂ))) :=
            tendsto_nhdsWithin_iff.mpr ⟨ht0, by
              filter_upwards [self_mem_nhdsWithin] with
                s (hs : s ≠ s₀) (h : s - (k : ℂ) = s₀ - (k : ℂ))
              exact hs (by linear_combination h)⟩
          have hne_other : ∀ᶠ s in 𝓝[≠] s₀, (if s₀ = 0 then s + 1 else s) ≠ 0 :=
            nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by split_ifs <;> fun_prop) hoth0)
          filter_upwards [self_mem_nhdsWithin, hmap.eventually hgerm, hne_other] with
            s (hs : s ≠ s₀) hgz hoth
          have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
          simp only [psiPowIntegrand, H]
          let oth : ℂ := if s₀ = 0 then s + 1 else s
          have hoth' : oth ≠ 0 := hoth
          rw [show logDeriv riemannZeta (s - (k : ℂ)) =
              (s - (k : ℂ) - (s₀ - (k : ℂ)))⁻¹ + logDeriv g (s - (k : ℂ)) by
                simpa using hgz,
            hden_split s, show s - (k : ℂ) - (s₀ - (k : ℂ)) = s - s₀ by ring,
            div_eq_div_iff (mul_ne_zero hsub hoth') (pow_ne_zero 2 hsub)]
          have hnum_eq : -((s - s₀)⁻¹ + logDeriv g (s - (k : ℂ))) * (x : ℂ) ^ (s + 1) *
              (s - s₀) ^ 2 =
              (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) * (x : ℂ) ^ (s + 1) * (s - s₀) := by
            calc -((s - s₀)⁻¹ + logDeriv g (s - (k : ℂ))) * (x : ℂ) ^ (s + 1) * (s - s₀) ^ 2
                = (-((s - s₀)⁻¹ * (s - s₀)) - (s - s₀) * logDeriv g (s - (k : ℂ))) *
                    (x : ℂ) ^ (s + 1) * (s - s₀) := by ring
              _ = (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) * (x : ℂ) ^ (s + 1) * (s - s₀) := by
                    rw [inv_mul_cancel₀ hsub]
          rw [hnum_eq]
          calc (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) * (x : ℂ) ^ (s + 1) * (s - s₀)
              = (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) *
                  ((x : ℂ) ^ (s + 1) * (oth⁻¹ * oth)) * (s - s₀) := by
                rw [inv_mul_cancel₀ hoth', mul_one]
            _ = (-1 - (s - s₀) * logDeriv g (s - (k : ℂ))) *
                  ((x : ℂ) ^ (s + 1) * oth⁻¹) * ((s - s₀) * oth) := by ring
        rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
          TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hH_an x hx) 1, iteratedDeriv_one]
        simp only [Nat.factorial_one, Nat.cast_one, div_one]
        let f₁ : ℂ → ℂ := fun s ↦ -1 - (s - s₀) * logDeriv g (s - (k : ℂ))
        let f₂ : ℂ → ℂ := fun s ↦ (x : ℂ) ^ (s + 1)
        let f₃ : ℂ → ℂ := fun s ↦ (if s₀ = 0 then s + 1 else s)⁻¹
        have hdf₁ : HasDerivAt f₁ (-logDeriv g (s₀ - (k : ℂ))) s₀ := by
          have hd1 : HasDerivAt (fun _ : ℂ ↦ (-1 : ℂ)) 0 s₀ := hasDerivAt_const s₀ (-1)
          have hd2 : HasDerivAt (fun s : ℂ ↦ (s - s₀) * logDeriv g (s - (k : ℂ)))
              (logDeriv g (s₀ - (k : ℂ))) s₀ := by
            have h0 := ((hasDerivAt_id' s₀).sub_const s₀).mul (hlogg_an.comp_of_eq
              ((differentiable_id.sub_const (k : ℂ)).analyticAt s₀) rfl).differentiableAt.hasDerivAt
            rw [one_mul, sub_self, zero_mul, add_zero] at h0; exact h0
          have hsub12 := hd1.sub hd2; rw [zero_sub] at hsub12; exact hsub12
        have hdf₂ : HasDerivAt f₂ ((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ)) s₀ := by
          simpa [f₂] using ((hasDerivAt_id' s₀).add_const (1 : ℂ)).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx.ne'))
        have hf₃0 : f₃ s₀ = c₀⁻¹ := by rcases hs₀ with rfl | rfl <;> simp [f₃, c₀]
        have hdf₃ : HasDerivAt f₃ (-(c₀⁻¹ ^ 2)) s₀ := by
          rcases hs₀ with rfl | rfl
          · have hf₃_eq : f₃ = (fun x : ℂ ↦ x + 1)⁻¹ := by ext s; simp [f₃]
            have h1 := ((hasDerivAt_id' (0 : ℂ)).add_const (1 : ℂ)).inv (by norm_num)
            rw [hf₃_eq]; convert h1 using 1; simp [c₀]
          · have hf₃_eq : f₃ = (fun x : ℂ ↦ x)⁻¹ := by ext s; simp [f₃]
            have h1 := (hasDerivAt_id' (-1 : ℂ)).inv (by norm_num)
            rw [hf₃_eq]; convert h1 using 1; simp [c₀]
        have hd_prod : HasDerivAt (H x)
            (-logDeriv g (s₀ - (k : ℂ)) * (f₂ * f₃) s₀ +
              f₁ s₀ * (((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ)) * f₃ s₀ +
                f₂ s₀ * -(c₀⁻¹ ^ 2))) s₀ :=
          hdf₁.mul (hdf₂.mul hdf₃)
        rw [hd_prod.deriv, Pi.mul_apply, show f₁ s₀ = -1 by simp [f₁], hf₃0]
        dsimp [f₂]; ring
      let A₀ : ℂ := -c₀⁻¹
      let B₀ : ℂ := c₀⁻¹ ^ 2 - logDeriv g (s₀ - (k : ℂ)) * c₀⁻¹
      refine ⟨‖A₀‖ + ‖B₀‖, by positivity, fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := by linarith
      rw [hres_eq x hx_pos]
      have hpow_le : ‖(x : ℂ) ^ (s₀ + 1)‖ ≤ x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by rcases hs₀ with rfl | rfl <;> simp)).trans_eq (Real.rpow_one x)
      have hfirst : ‖A₀ * ((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ))‖ ≤ ‖A₀‖ * B x := by
        rw [norm_mul, norm_mul, ← Complex.ofReal_log hx_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
        have hlogx_le : Real.log x ≤ x := Real.log_le_self hx_pos.le
        rcases hs₀ with rfl | rfl
        · have hk2 : 2 ≤ k := by
            have hre := congrArg Complex.re hn
            simp only [zero_sub, neg_re, Complex.ofReal_re, mul_re, re_ofNat, add_re, natCast_re,
              one_re, add_im, natCast_im, one_im] at hre
            linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [show ‖(x : ℂ) ^ ((0 : ℂ) + 1)‖ = x by simp [abs_of_pos hx_pos]]
          exact mul_le_mul_of_nonneg_left (hB_xlogx hk2 x hx) (norm_nonneg _)
        · rw [show ‖(x : ℂ) ^ ((-1 : ℂ) + 1)‖ = 1 by simp]
          exact mul_le_mul_of_nonneg_left
            ((one_mul _).le.trans (hlogx_le.trans (hB_x x hx))) (norm_nonneg _)
      have hsecond : ‖B₀ * (x : ℂ) ^ (s₀ + 1)‖ ≤ ‖B₀‖ * B x := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpow_le.trans (hB_x x hx)) (norm_nonneg _)
      calc |(-c₀⁻¹ * ((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ)) +
            (c₀⁻¹ ^ 2 - logDeriv g (s₀ - (k : ℂ)) * c₀⁻¹) * (x : ℂ) ^ (s₀ + 1)).re|
          ≤ ‖-c₀⁻¹ * ((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ)) +
              (c₀⁻¹ ^ 2 - logDeriv g (s₀ - (k : ℂ)) * c₀⁻¹) * (x : ℂ) ^ (s₀ + 1)‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖A₀ * ((x : ℂ) ^ (s₀ + 1) * Complex.log (x : ℂ))‖ + ‖B₀ * (x : ℂ) ^ (s₀ + 1)‖ :=
            norm_add_le _ _
        _ ≤ (‖A₀‖ + ‖B₀‖) * B x := by linarith [hfirst, hsecond]
    · have hlogd_an : AnalyticAt ℂ (fun s : ℂ ↦ -logDeriv riemannZeta (s - (k : ℂ))) s₀ := by
        have h1 := (AnalyticAt.logDeriv
          (analyticOn_riemannZeta _ hsk1) hζ0).neg
        exact h1.comp_of_eq ((differentiable_id.sub_const (k : ℂ)).analyticAt s₀) rfl
      let H : ℝ → ℂ → ℂ := fun x s ↦
        (-logDeriv riemannZeta (s - (k : ℂ)) * (if s₀ = 0 then s + 1 else s)⁻¹) *
          (x : ℂ) ^ (s + 1)
      have hH_an : ∀ x : ℝ, 0 < x → AnalyticAt ℂ (H x) s₀ := fun x hx ↦
        (hlogd_an.mul hoth_an).mul
          (((differentiable_id.add_const (1 : ℂ)).const_cpow
            (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s₀)
      have hres_eq : ∀ x : ℝ, 0 < x →
          TauCeti.Contour.residue (psiPowIntegrand k x) s₀ = H x s₀ := by
        intro x hx
        have hcongr : psiPowIntegrand k x =ᶠ[𝓝[≠] s₀] fun s ↦ H x s / (s - s₀) ^ (0 + 1) := by
          filter_upwards [self_mem_nhdsWithin] with s _
          simp only [psiPowIntegrand, H]
          rw [hden_split s, div_eq_mul_inv, mul_inv]; ring
        rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
        simpa using TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hH_an x hx) 0
      let C₀ : ℝ := ‖-logDeriv riemannZeta (s₀ - (k : ℂ)) * (if s₀ = 0 then s₀ + 1 else s₀)⁻¹‖
      refine ⟨C₀, norm_nonneg _, fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := by linarith
      rw [hres_eq x hx_pos]
      have hpow_le : ‖(x : ℂ) ^ (s₀ + 1)‖ ≤ x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by rcases hs₀ with rfl | rfl <;> simp)).trans_eq (Real.rpow_one x)
      calc |(H x s₀).re| ≤ ‖H x s₀‖ := Complex.abs_re_le_norm _
        _ = C₀ * ‖(x : ℂ) ^ (s₀ + 1)‖ := by dsimp [H, C₀]; rw [norm_mul, norm_mul]
        _ ≤ C₀ * B x := mul_le_mul_of_nonneg_left (hpow_le.trans (hB_x x hx)) (norm_nonneg _)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hsingle 0 (Or.inl rfl)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := hsingle (-1) (Or.inr rfl)
  refine ⟨C₀ + C₁, by positivity, fun x hx ↦ ?_⟩
  change |(TauCeti.Contour.residue (psiPowIntegrand k x) 0 +
    TauCeti.Contour.residue (psiPowIntegrand k x) (-1)).re| ≤ _
  calc |(TauCeti.Contour.residue (psiPowIntegrand k x) 0 +
        TauCeti.Contour.residue (psiPowIntegrand k x) (-1)).re|
      ≤ |(TauCeti.Contour.residue (psiPowIntegrand k x) 0).re| +
          |(TauCeti.Contour.residue (psiPowIntegrand k x) (-1)).re| := by
        rw [Complex.add_re]; exact abs_add_le _ _
    _ ≤ C₀ * B x + C₁ * B x := add_le_add (hC₀ x hx) (hC₁ x hx)
    _ = (C₀ + C₁) * B x := by ring

private lemma residueTerm_isBigO {k : ℝ} (hk : -1 < k) :
    residueTerm k =O[atTop] fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x := by
  obtain ⟨C, _, hC⟩ := abs_residueTerm_le_bound hk (fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x)
    (fun x hx ↦ le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _))
    (fun hk2 x hx ↦ by
      have hx_pos : 0 < x := by linarith
      have hlogx_le : Real.log x ≤ x := Real.log_le_self hx_pos.le
      have hx2_le : x * Real.log x ≤ x ^ (k + 3 / 2 : ℝ) := by
        calc x * Real.log x ≤ x * x := by gcongr
          _ = x ^ (2 : ℝ) := by rw [← Real.rpow_one x, ← Real.rpow_add hx_pos]; norm_num
          _ ≤ x ^ (k + 3 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact hx2_le.trans (le_add_of_nonneg_right (by linarith)))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hC x hx

/-- For $k > 0$, the explicit-formula residue term satisfies
$|\mathrm{residueTerm}(k, x)| \le C x^{k+1}$ for all $x \ge 2$. -/
lemma abs_residueTerm_le_of_pos {k : ℝ} (hk : 0 < k) :
    ∃ C_res : ℝ, 0 ≤ C_res ∧ ∀ x : ℝ, 2 ≤ x → |residueTerm k x| ≤ C_res * x ^ (k + 1) :=
  abs_residueTerm_le_bound (by linarith) (fun x : ℝ ↦ x ^ (k + 1))
    (fun x hx ↦ by
      simpa using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by linarith : (1 : ℝ) ≤ k + 1))
    (fun hk2 x hx ↦ by
      have hx_pos : 0 < x := by linarith
      have hlogx_le : Real.log x ≤ x := Real.log_le_self hx_pos.le
      calc x * Real.log x ≤ x * x := by gcongr
        _ = x ^ (2 : ℝ) := by rw [← Real.rpow_one x, ← Real.rpow_add hx_pos]; norm_num
        _ ≤ x ^ (k + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

private lemma exists_upperHalfZetaZero_im_lower_bound' :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ i : Complex.UpperHalfZetaZeroIdx,
      c₀ ≤ (Complex.zetaZeroVal i.1).im := by
  refine ⟨min (Complex.zetaZeroPosOrd 0) 1,
    lt_min (Complex.zetaZeroPosOrd_pos 0) zero_lt_one, min_le_right _ _, fun i ↦ ?_⟩
  have hle : Complex.zetaZeroPosOrd 0 ≤ (Complex.zetaZeroVal i.1).im := by
    have h1 := Complex.zetaZeroPosOrd_mono (Nat.zero_le (Complex.upperHalfZetaZeroEquivNat.symm i))
    rw [Complex.zetaZeroPosOrd_def, Complex.zetaZeroPosOrd_def] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  exact (min_le_left _ _).trans hle

private lemma norm_zetaZero_term_le' (hRH : RiemannHypothesis) (k c₀ : ℝ)
    (hc₀_pos : 0 < c₀) (hc₀_im : ∀ i : Complex.UpperHalfZetaZeroIdx,
      c₀ ≤ (Complex.zetaZeroVal i.1).im) {x : ℝ} (hx : 2 ≤ x) (i : Complex.UpperHalfZetaZeroIdx) :
    ‖2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
      ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
        (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖ ≤
      (2 * ((1 + |k| / c₀) * (1 + |k + 1| / c₀)) * x ^ (k + 3 / 2 : ℝ)) *
        ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2 := by
  set ρ : ℂ := Complex.zetaZeroVal i.1
  have hx_pos : 0 < x := by linarith
  have hρ_re : ρ.re = 1 / 2 := Complex.zetaZeroVal_re_eq_half_of_rh hRH i.1
  have hρ_im : c₀ ≤ ρ.im := hc₀_im i
  have hρ_norm : c₀ ≤ ‖ρ‖ := hρ_im.trans ((le_abs_self ρ.im).trans (Complex.abs_im_le_norm ρ))
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le hc₀_pos hρ_norm
  have hnum : ‖(x : ℂ) ^ (ρ + (k : ℂ) + 1)‖ = x ^ (k + 3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    congr 1; simp [hρ_re]; ring
  have hden1 : ‖ρ‖ ≤ (1 + |k| / c₀) * ‖ρ + (k : ℂ)‖ := by
    have htri : ‖ρ‖ ≤ ‖ρ + (k : ℂ)‖ + |k| := by
      simpa [sub_add_cancel, Complex.norm_real] using norm_sub_le (ρ + (k : ℂ)) (k : ℂ)
    have hρk_norm : c₀ ≤ ‖ρ + (k : ℂ)‖ :=
      hρ_im.trans ((le_abs_self ρ.im).trans (by simpa using Complex.abs_im_le_norm (ρ + (k : ℂ))))
    have hk_le : |k| ≤ (|k| / c₀) * ‖ρ + (k : ℂ)‖ := by
      calc |k| = (|k| / c₀) * c₀ := (div_mul_cancel₀ _ hc₀_pos.ne').symm
        _ ≤ (|k| / c₀) * ‖ρ + (k : ℂ)‖ := by gcongr
    calc ‖ρ‖ ≤ ‖ρ + (k : ℂ)‖ + |k| := htri
      _ ≤ ‖ρ + (k : ℂ)‖ + (|k| / c₀) * ‖ρ + (k : ℂ)‖ := add_le_add_right hk_le _
      _ = (1 + |k| / c₀) * ‖ρ + (k : ℂ)‖ := by ring
  have hden2 : ‖ρ‖ ≤ (1 + |k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := by
    have htri : ‖ρ‖ ≤ ‖ρ + (k : ℂ) + 1‖ + |k + 1| := by
      have heq : ρ = (ρ + (k : ℂ) + 1) - ((k + 1 : ℝ) : ℂ) := by push_cast; ring
      have hsub := norm_sub_le (ρ + (k : ℂ) + 1) ((k + 1 : ℝ) : ℂ)
      rw [← heq, Complex.norm_real] at hsub; exact hsub
    have hρk1_norm : c₀ ≤ ‖ρ + (k : ℂ) + 1‖ :=
      hρ_im.trans ((le_abs_self ρ.im).trans
        (by simpa using Complex.abs_im_le_norm (ρ + (k : ℂ) + 1)))
    have hk1_le : |k + 1| ≤ (|k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := by
      calc |k + 1| = (|k + 1| / c₀) * c₀ := (div_mul_cancel₀ _ hc₀_pos.ne').symm
        _ ≤ (|k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := by gcongr
    calc ‖ρ‖ ≤ ‖ρ + (k : ℂ) + 1‖ + |k + 1| := htri
      _ ≤ ‖ρ + (k : ℂ) + 1‖ + (|k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := add_le_add_right hk1_le _
      _ = (1 + |k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := by ring
  have hden1_pos : 0 < ‖ρ + (k : ℂ)‖ := by
    have : 0 < (1 + |k| / c₀) * ‖ρ + (k : ℂ)‖ := lt_of_lt_of_le hρ_pos hden1
    exact pos_of_mul_pos_right this (by positivity)
  have hden2_pos : 0 < ‖ρ + (k : ℂ) + 1‖ := by
    have : 0 < (1 + |k + 1| / c₀) * ‖ρ + (k : ℂ) + 1‖ := lt_of_lt_of_le hρ_pos hden2
    exact pos_of_mul_pos_right this (by positivity)
  have hden_prod : ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹ ≤
      ((1 + |k| / c₀) * (1 + |k + 1| / c₀)) * ‖ρ‖⁻¹ ^ 2 := by
    rw [norm_mul, mul_inv]
    have hi1 : ‖ρ + (k : ℂ)‖⁻¹ ≤ (1 + |k| / c₀) * ‖ρ‖⁻¹ := by
      rw [inv_le_comm₀ hden1_pos (by positivity)]
      calc ((1 + |k| / c₀) * ‖ρ‖⁻¹)⁻¹ = ‖ρ‖ / (1 + |k| / c₀) := by
            rw [mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
        _ ≤ ‖ρ + (k : ℂ)‖ := (div_le_iff₀' (by positivity)).mpr hden1
    have hi2 : ‖ρ + (k : ℂ) + 1‖⁻¹ ≤ (1 + |k + 1| / c₀) * ‖ρ‖⁻¹ := by
      rw [inv_le_comm₀ hden2_pos (by positivity)]
      calc ((1 + |k + 1| / c₀) * ‖ρ‖⁻¹)⁻¹ = ‖ρ‖ / (1 + |k + 1| / c₀) := by
            rw [mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
        _ ≤ ‖ρ + (k : ℂ) + 1‖ := (div_le_iff₀' (by positivity)).mpr hden2
    calc ‖ρ + (k : ℂ)‖⁻¹ * ‖ρ + (k : ℂ) + 1‖⁻¹
        ≤ ((1 + |k| / c₀) * ‖ρ‖⁻¹) * ((1 + |k + 1| / c₀) * ‖ρ‖⁻¹) := by gcongr
      _ = ((1 + |k| / c₀) * (1 + |k + 1| / c₀)) * ‖ρ‖⁻¹ ^ 2 := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hre_le : |((x : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re| ≤
      x ^ (k + 3 / 2 : ℝ) * ‖(ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1)‖⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_div, hnum, div_eq_mul_inv]
  calc 2 * |((x : ℂ) ^ (ρ + (k : ℂ) + 1) / ((ρ + (k : ℂ)) * (ρ + (k : ℂ) + 1))).re|
      ≤ 2 * (x ^ (k + 3 / 2 : ℝ) * (((1 + |k| / c₀) * (1 + |k + 1| / c₀)) * ‖ρ‖⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (hre_le.trans (mul_le_mul_of_nonneg_left hden_prod (Real.rpow_nonneg hx_pos.le _)))
          (by norm_num)
    _ = 2 * ((1 + |k| / c₀) * (1 + |k + 1| / c₀)) * x ^ (k + 3 / 2 : ℝ) * ‖ρ‖⁻¹ ^ 2 := by ring

/-- **RH asymptotic for $\int_2^x \psi_k(t)\,dt$ (`Lemma \ref{Lemma4}` second equality,
`main.tex:200–213`)**: assuming the Riemann Hypothesis and $k > -1$,
$$\int_2^x \psi_k(t)\,dt = \frac{x^{k+2}}{(k+1)(k+2)} + O(x^{k + 3/2}) + O(x)$$
as $x \to \infty$. -/
theorem lemma4_asymptotic (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) - x ^ (k + 2) / ((k + 1) * (k + 2))) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x := by
  obtain ⟨c₀, hc₀_pos, _, hc₀_im⟩ := exists_upperHalfZetaZero_im_lower_bound'
  have hsum_sq : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
      ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2) :=
    (Complex.summable_zetaZeroVal_inv_norm_sq.comp_injective
      (fun _ _ h ↦ Subtype.ext h : Function.Injective
        (fun i : Complex.UpperHalfZetaZeroIdx ↦ i.1))).congr fun _ ↦ (inv_pow _ 2).symm
  let K_den : ℝ := (1 + |k| / c₀) * (1 + |k + 1| / c₀)
  let S_inv2 : ℝ := ∑' i : Complex.UpperHalfZetaZeroIdx, ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2
  have hS_inv2_nn : 0 ≤ S_inv2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hzeros_bigO : (fun x : ℝ ↦ ∑' i : Complex.UpperHalfZetaZeroIdx,
      2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
        ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
          (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x := by
    refine IsBigO.of_bound (2 * K_den * S_inv2) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hpt := norm_zetaZero_term_le' hRH k c₀ hc₀_pos hc₀_im hx
    have hsum_term : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
          ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
            (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) :=
      (hsum_sq.mul_left (2 * K_den * x ^ (k + 3 / 2 : ℝ))).of_norm_bounded hpt
    rw [Real.norm_of_nonneg (show 0 ≤ x ^ (k + 3 / 2 : ℝ) + x by positivity)]
    calc ‖∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re‖
        ≤ ∑' i : Complex.UpperHalfZetaZeroIdx,
            (2 * K_den * x ^ (k + 3 / 2 : ℝ)) * ‖Complex.zetaZeroVal i.1‖⁻¹ ^ 2 :=
          (norm_tsum_le_tsum_norm hsum_term.norm).trans
            (hsum_term.norm.tsum_le_tsum hpt
              (hsum_sq.mul_left (2 * K_den * x ^ (k + 3 / 2 : ℝ))))
      _ = (2 * K_den * x ^ (k + 3 / 2 : ℝ)) * S_inv2 := tsum_mul_left
      _ ≤ 2 * K_den * S_inv2 * (x ^ (k + 3 / 2 : ℝ) + x) := by
          rw [show (2 * K_den * x ^ (k + 3 / 2 : ℝ)) * S_inv2 =
            2 * K_den * S_inv2 * x ^ (k + 3 / 2 : ℝ) by ring]; gcongr; linarith
  have hrem_bigO : (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) -
      (x ^ (k + 2) / ((k + 1) * (k + 2)) -
        (∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
        residueTerm k x)) =O[atTop] fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x := by
    refine (lemma3_explicit_formula_integral_psiPow hRH hk).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (le_add_of_nonneg_right (by linarith))
  exact ((hrem_bigO.sub hzeros_bigO).add (residueTerm_isBigO hk)).congr'
    (.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- Conditional Riemann Hypothesis explicit formula for $\int_2^x \psi_k(t)\,dt$ ($k > -1$),
aliasing `lemma3_explicit_formula_integral_psiPow`. -/
theorem lemma3_explicit_formula_integral_psiPow_of_rh (hRH : RiemannHypothesis) {k : ℝ}
    (hk : -1 < k) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) -
      (x ^ (k + 2) / ((k + 1) * (k + 2)) -
        (∑' i : Complex.UpperHalfZetaZeroIdx,
          2 * ((x : ℂ) ^ (Complex.zetaZeroVal i.1 + (k : ℂ) + 1) /
            ((Complex.zetaZeroVal i.1 + (k : ℂ)) *
              (Complex.zetaZeroVal i.1 + (k : ℂ) + 1))).re) +
        residueTerm k x)) =O[atTop] fun x : ℝ ↦ x ^ (k - 1) :=
  lemma3_explicit_formula_integral_psiPow hRH hk

/-- Conditional Riemann Hypothesis asymptotic for $\int_2^x \psi_k(t)\,dt$ ($k > -1$),
aliasing `lemma4_asymptotic`. -/
theorem lemma4_asymptotic_of_rh (hRH : RiemannHypothesis) {k : ℝ} (hk : -1 < k) :
    (fun x : ℝ ↦ (∫ t in (2 : ℝ)..x, psiPow k t) - x ^ (k + 2) / ((k + 1) * (k + 2))) =O[atTop]
      fun x : ℝ ↦ x ^ (k + 3 / 2 : ℝ) + x :=
  lemma4_asymptotic hRH hk

end

end Papers.arxiv_2209_12845
