module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05710.ClassPM

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Extremal Mapping, Sharpness, and Small-$N$ Corollaries for $\mathcal{P}^0_{\mathcal{H}}(M)$

This module formalizes the sharpness of Theorem 2.2 via the extremal mapping
$$f_M(z) = z + \sum_{n=2}^\infty \frac{2M z^n}{n(n-1)} = z + 2M(z + (1 - z)\log(1 - z))$$
and Corollary 2.2(i)–(iv) ($N = 1, 2, 3, 4$) of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`).
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology
open scoped BigOperators Nat

/-! ### Extremal Mapping $f_M$ and Sharpness of Theorem 2.2 -/

section ExtremalPM

/-- Analytic part of the extremal mapping
$f_M(z) = z + \sum_{n=2}^\infty \frac{2M z^n}{n(n-1)} = z + 2M(z + (1 - z)\log(1 - z))$. -/
@[expose] noncomputable def extremalPMFst (M : ℝ) (z : ℂ) : ℂ :=
  z + 2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z))

/-- Co-analytic part $g_M(z) = 0$ of the extremal mapping $f_M$. -/
@[expose] def extremalPMSnd (_ : ℂ) : ℂ := 0

/-- Definitional expansion of `extremalPMFst`. -/
theorem extremalPMFst_def (M : ℝ) (z : ℂ) :
    extremalPMFst M z = z + 2 * (M : ℂ) * (z + (1 - z) * Complex.log (1 - z)) := rfl

/-- Definitional expansion of `extremalPMSnd`. -/
theorem extremalPMSnd_def (z : ℂ) : extremalPMSnd z = 0 := rfl

/-- Evaluation of `harmonicMap (extremalPMFst M) extremalPMSnd`. -/
theorem harmonicMap_extremalPM (M : ℝ) (z : ℂ) :
    harmonicMap (extremalPMFst M) extremalPMSnd z = extremalPMFst M z := by
  simp [harmonicMap_apply, extremalPMSnd]

/-- First derivative $f_M'(z) = 1 - 2M \log(1 - z)$ on $\mathbb{D}$. -/
lemma deriv_extremalPMFst (M : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalPMFst M) z = 1 - 2 * (M : ℂ) * Complex.log (1 - z) := by
  have hslit : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (by simpa using hz)
    simp [hre]
  have h1z : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((-1) / (1 - z)) z :=
    ((Complex.hasDerivAt_log hslit).comp z h1z).congr_deriv (by ring)
  have hprod : HasDerivAt (fun w : ℂ ↦ (1 - w) * Complex.log (1 - w))
      ((-1) * Complex.log (1 - z) + (1 - z) * ((-1) / (1 - z))) z :=
    h1z.mul hlog
  have hne : (1 - z : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have htot : HasDerivAt (extremalPMFst M) (1 - 2 * (M : ℂ) * Complex.log (1 - z)) z := by
    unfold extremalPMFst
    refine ((hasDerivAt_id z).add
      (((hasDerivAt_id z).add hprod).const_mul (2 * (M : ℂ)))).congr_deriv ?_
    field_simp [hne]
    ring
  exact htot.deriv

/-- Second derivative $f_M''(z) = \frac{2M}{1 - z}$ on $\mathbb{D}$. -/
lemma deriv_deriv_extremalPMFst (M : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv (extremalPMFst M)) z = 2 * (M : ℂ) / (1 - z) := by
  have heq : EqOn (deriv (extremalPMFst M))
      (fun w : ℂ ↦ 1 - 2 * (M : ℂ) * Complex.log (1 - w)) (ball (0 : ℂ) 1) :=
    fun w hw ↦ deriv_extremalPMFst M hw
  rw [Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)]
  have hslit : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (by simpa using hz)
    simp [hre]
  have h1z : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((-1) / (1 - z)) z :=
    ((Complex.hasDerivAt_log hslit).comp z h1z).congr_deriv (by ring)
  have htot : HasDerivAt (fun w : ℂ ↦ 1 - 2 * (M : ℂ) * Complex.log (1 - w))
      (2 * (M : ℂ) / (1 - z)) z := by
    refine ((hasDerivAt_const z (1 : ℂ)).sub (hlog.const_mul (2 * (M : ℂ)))).congr_deriv ?_
    ring
  exact htot.deriv

/-- The extremal pair `(extremalPMFst M, extremalPMSnd)` belongs to $\mathcal{P}^0_{\mathcal{H}}(M)$
for every `0 < M`. -/
theorem isClassPM_extremalPM {M : ℝ} (hM : 0 < M) :
    IsClassPM M (extremalPMFst M) extremalPMSnd := by
  have hdiff : DifferentiableOn ℂ (extremalPMFst M) (ball (0 : ℂ) 1) := by
    intro z hz
    have hslit : 1 - z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : z.re < 1 := (Complex.re_le_norm z).trans_lt (by simpa using hz)
      simp [hre]
    unfold extremalPMFst
    exact (differentiableAt_id.add (differentiableAt_const _ |>.mul
      (differentiableAt_id.add ((differentiableAt_id.const_sub 1).mul
        ((Complex.differentiableAt_log hslit).comp z
          (differentiableAt_id.const_sub 1)))))).differentiableWithinAt
  have h0 : extremalPMFst M 0 = 0 := by simp [extremalPMFst]
  have hd0 : deriv (extremalPMFst M) 0 = 1 := by
    rw [deriv_extremalPMFst M (mem_ball_self zero_lt_one)]
    simp
  have hg0 : ∀ z : ℂ, deriv extremalPMSnd z = 0 := fun z ↦ by
    change deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0
    simp
  have hgg0 : deriv (deriv extremalPMSnd) 0 = 0 := by
    have heq : EqOn (deriv extremalPMSnd) (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) :=
      fun z _ ↦ hg0 z
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq)]
    simp
  refine ⟨⟨⟨hdiff, differentiableOn_const 0, h0, hd0, rfl⟩, hg0 0⟩, ?_⟩
  intro z hz
  have hggz : deriv (deriv extremalPMSnd) z = 0 := by
    have heq : EqOn (deriv extremalPMSnd) (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) :=
      fun w _ ↦ hg0 w
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)]
    simp
  rw [deriv_deriv_extremalPMFst M hz, hggz, mul_zero, norm_zero, add_zero]
  have h1z : (1 - z : ℂ) ≠ 0 := by
    intro h
    have hz1 : z = 1 := sub_eq_zero.mp (by linear_combination -h)
    rw [hz1, mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl 1 hz
  have halg : z * (2 * (M : ℂ) / (1 - z)) =
      (M : ℂ) * Complex.cayleyCaratheodoryKernel z - (M : ℂ) := by
    rw [Complex.cayleyCaratheodoryKernel_apply]
    field_simp [h1z]
    ring
  rw [halg]
  have hcar_pos := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- Maclaurin coefficients of `extremalPMFst M` for `n ≥ 2`:
`taylorCoeffZero (extremalPMFst M) n = 2M / (n(n - 1))`. -/
theorem taylorCoeffZero_extremalPMFst_of_two_le (M : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (extremalPMFst M) n =
      ((2 * M / ((n : ℝ) * ((n : ℝ) - 1)) : ℝ) : ℂ) := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hprod_eq : EqOn (fun z : ℂ ↦ z * deriv (deriv (extremalPMFst M)) z)
      (fun z : ℂ ↦ (M : ℂ) * Complex.cayleyCaratheodoryKernel z - (M : ℂ)) (ball (0 : ℂ) 1) := by
    intro z hz
    dsimp only
    rw [deriv_deriv_extremalPMFst M hz]
    have h1z : (1 - z : ℂ) ≠ 0 := by
      intro h
      have hz1 : z = 1 := sub_eq_zero.mp (by linear_combination -h)
      rw [hz1, mem_ball_zero_iff, norm_one] at hz
      exact lt_irrefl 1 hz
    rw [Complex.cayleyCaratheodoryKernel_apply]
    field_simp [h1z]
    ring
  have hit_eq : iteratedDeriv (n - 1) (fun z : ℂ ↦ z * deriv (deriv (extremalPMFst M)) z) 0 =
      iteratedDeriv (n - 1)
        (fun z : ℂ ↦ (M : ℂ) * cayleyCaratheodoryKernel z - (M : ℂ)) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq (n - 1)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hprod_eq)
  have hcay_an : AnalyticAt ℂ cayleyCaratheodoryKernel 0 :=
    (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hfact : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hit_cay : iteratedDeriv (n - 1)
      (fun z : ℂ ↦ (M : ℂ) * cayleyCaratheodoryKernel z - (M : ℂ)) 0 /
      ((n - 1).factorial : ℂ) = (M : ℂ) * 2 := by
    have hsub_it := iteratedDeriv_sub (n := n - 1) (x := (0 : ℂ))
      ((analyticAt_const (v := (M : ℂ))).mul hcay_an).contDiffAt
      (analyticAt_const (v := (M : ℂ))).contDiffAt
    change iteratedDeriv (n - 1)
      ((fun _ : ℂ ↦ (M : ℂ)) * cayleyCaratheodoryKernel - (fun _ : ℂ ↦ (M : ℂ))) 0 /
      ((n - 1).factorial : ℂ) = _
    rw [hsub_it]
    change (iteratedDeriv (n - 1) (fun x : ℂ ↦ (M : ℂ) * cayleyCaratheodoryKernel x) 0 -
      iteratedDeriv (n - 1) (fun _ : ℂ ↦ (M : ℂ)) 0) / ((n - 1).factorial : ℂ) = _
    rw [iteratedDeriv_const_mul_field (M : ℂ) cayleyCaratheodoryKernel,
      sub_div, mul_div_assoc, iteratedDeriv_cayleyCaratheodoryKernel_zero hm1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
    rw [show n - 1 = k + 1 by omega, iteratedDeriv_succ']
    simp
  have htc_prod : taylorCoeffZero (fun z : ℂ ↦ z * deriv (deriv (extremalPMFst M)) z) (n - 1) =
      (M : ℂ) * 2 := by
    rw [taylorCoeffZero_def, hit_eq, hit_cay]
  have hd2_diff : DifferentiableOn ℂ (deriv (deriv (extremalPMFst M))) (ball (0 : ℂ) 1) := by
    have heqM : extremalPMFst M = fun z : ℂ ↦ z + (M : ℂ) * (extremalPMFst 1 z - z) := by
      ext z; unfold extremalPMFst; push_cast; ring
    have hdiffM : DifferentiableOn ℂ (extremalPMFst M) (ball (0 : ℂ) 1) := by
      rw [heqM]
      exact differentiableOn_id.add
        ((differentiableOn_const _).mul
          ((isClassPM_extremalPM zero_lt_one).1.1.1.sub differentiableOn_id))
    have hf_an : AnalyticOnNhd ℂ (extremalPMFst M) (ball (0 : ℂ) 1) :=
      fun w hw ↦ hdiffM.analyticAt (isOpen_ball.mem_nhds hw)
    exact hf_an.deriv.deriv.differentiableOn
  have hidx1 : (n - 2) + 1 = n - 1 := by omega
  have hidx2 : (n - 1) + 1 = n := by omega
  rw [← hidx1, taylorCoeffZero_id_mul_succ hd2_diff, taylorCoeffZero_deriv, hidx1,
    taylorCoeffZero_deriv, hidx2] at htc_prod
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast_c : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hnm1_c : ((n : ℂ) - 1) ≠ 0 := by rw [← hcast_c]; exact hnm1_ne
  rw [hcast_c] at htc_prod
  calc taylorCoeffZero (extremalPMFst M) n
      = (((n : ℂ) - 1) * ((n : ℂ) * taylorCoeffZero (extremalPMFst M) n)) /
          ((n : ℂ) * ((n : ℂ) - 1)) := by
        field_simp [hn_ne, hnm1_c]
    _ = ((M : ℂ) * 2) / ((n : ℂ) * ((n : ℂ) - 1)) := by rw [htc_prod]
    _ = 2 * (M : ℂ) / ((n : ℂ) * ((n : ℂ) - 1)) := by ring
    _ = ((2 * M / ((n : ℝ) * ((n : ℝ) - 1)) : ℝ) : ℂ) := by
        simp [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub]

/-- Nonnegativity of `r + 2M(r - (1 + r) log(1 + r))` for `0 < M < 1 / (2(log 4 - 1))`
and `r ∈ [0, 1]`. -/
lemma radial_lower_PM_nonneg {M r : ℝ} (hM : 0 < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ r + 2 * M * (r - (1 + r) * Real.log (1 + r)) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlog4_gt : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hden_pos : 0 < 2 * Real.log 2 - 1 := by linarith
  set c : ℝ := 1 / (2 * Real.log 2 - 1)
  have hc_pos : 0 < c := one_div_pos.mpr hden_pos
  have h2M_le_c : 2 * M ≤ c := by
    have hden2 : 0 < 2 * (Real.log 4 - 1) := by linarith
    rw [lt_div_iff₀ hden2] at hM_upper
    dsimp only [c]
    rw [le_div_iff₀ hden_pos]
    have hlin : M * (2 * (Real.log 4 - 1)) = 2 * M * (2 * Real.log 2 - 1) := by
      rw [hlog4]; ring
    linarith
  have hpsi_nonpos : r - (1 + r) * Real.log (1 + r) ≤ 0 := by
    let psi : ℝ → ℝ := fun x ↦ x - (1 + x) * Real.log (1 + x)
    have hcont : ContinuousOn psi (Icc 0 1) :=
      continuousOn_id.sub ((continuous_const.add continuous_id).continuousOn.mul
        (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ ne_of_gt (by linarith [hx.1])))
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt psi (-Real.log (1 + x)) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      refine ((hasDerivAt_id x).sub
        (hlin.mul ((Real.hasDerivAt_log h1x.ne').comp x hlin))).congr_deriv ?_
      simp only [Function.comp_apply]
      field_simp [h1x.ne']
      ring
    have hanti : AntitoneOn psi (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
        (fun x hx ↦
          (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      have : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
      linarith
    have h0 : psi 0 = 0 := by simp [psi]
    have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0
    dsimp only [psi] at hle
    linarith
  have hphi_nonneg : 0 ≤ r + c * (r - (1 + r) * Real.log (1 + r)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr0'
    · simp
    rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · dsimp only [c]
      have hne : 2 * Real.log 2 - 1 ≠ 0 := hden_pos.ne'
      field_simp [hne]
      rw [show (1 + 1 : ℝ) = 2 by norm_num]
      linarith
    let phi : ℝ → ℝ := fun x ↦ x + c * (x - (1 + x) * Real.log (1 + x))
    have hcont : ContinuousOn phi (Icc 0 1) :=
      continuousOn_id.add (continuousOn_const.mul (continuousOn_id.sub
        ((continuous_const.add continuous_id).continuousOn.mul
          (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ ne_of_gt (by linarith [hx.1])))))
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (1 - c * Real.log (1 + x)) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      refine ((hasDerivAt_id x).add
        (((hasDerivAt_id x).sub
          (hlin.mul ((Real.hasDerivAt_log h1x.ne').comp x hlin))).const_mul c)).congr_deriv
        ?_
      simp only [Function.comp_apply]
      field_simp [h1x.ne']
      ring
    obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope phi (fun x ↦ 1 - c * Real.log (1 + x))
      hr0' (hcont.mono (Icc_subset_Icc_right hr1))
      (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans hr1'⟩)
    obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope phi (fun x ↦ 1 - c * Real.log (1 + x))
      hr1' (hcont.mono (Icc_subset_Icc_left hr0))
      (fun x hx ↦ hderiv x ⟨hr0'.trans hx.1, hx.2⟩)
    have hphi0 : phi 0 = 0 := by simp [phi]
    have hphi1 : phi 1 = 0 := by
      dsimp only [phi, c]
      have hne : 2 * Real.log 2 - 1 ≠ 0 := hden_pos.ne'
      field_simp [hne]
      rw [show (1 + 1 : ℝ) = 2 by norm_num]
      linarith
    rw [hphi0, sub_zero, sub_zero] at hslope1
    rw [hphi1, zero_sub] at hslope2
    have hlog_le : Real.log (1 + ξ₁) ≤ Real.log (1 + ξ₂) :=
      Real.log_le_log (by linarith [hξ₁.1]) (by linarith [hξ₁.2, hξ₂.1])
    have hd_le : 1 - c * Real.log (1 + ξ₂) ≤ 1 - c * Real.log (1 + ξ₁) := by nlinarith
    have h1 : phi r = (1 - c * Real.log (1 + ξ₁)) * r := by
      field_simp [hr0'.ne'] at hslope1
      exact hslope1.symm
    have h2 : -phi r = (1 - c * Real.log (1 + ξ₂)) * (1 - r) := by
      field_simp [show 1 - r ≠ 0 by linarith] at hslope2
      exact hslope2.symm
    have h1r_pos : 0 < 1 - r := by linarith
    have hcross : (1 - c * Real.log (1 + ξ₂)) * (1 - r) * r ≤
        (1 - c * Real.log (1 + ξ₁)) * r * (1 - r) := by
      have : (1 - c * Real.log (1 + ξ₂)) * (r * (1 - r)) ≤
          (1 - c * Real.log (1 + ξ₁)) * (r * (1 - r)) :=
        mul_le_mul_of_nonneg_right hd_le (mul_nonneg hr0 h1r_pos.le)
      linarith
    dsimp only [phi] at h1 h2
    nlinarith
  nlinarith

/-- Exact eq. (2.1) radial liminf `boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd)
= 1 + 2M(1 - 2 log 2)` for `0 < M < 1 / (2(log 4 - 1))`. On `0 < M ≤ 1 / (2 log 2)`, this also
equals `topologicalBoundaryDistAtZero`; on `1 / (2 log 2) < M < 1 / (2(log 4 - 1))`, `f_M` folds
back so the radial liminf is strictly smaller than `topologicalBoundaryDistAtZero`. -/
theorem boundaryDistAtZero_extremalPM {M : ℝ} (hM : 0 < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) :
    boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) =
      1 + 2 * M * (1 - 2 * Real.log 2) := by
  have hf := isClassPM_extremalPM hM
  refine boundaryDistAtZero_eq_of_sphere_inf_eq
    (L_fn := fun r ↦ r + 2 * M * (r - (1 + r) * Real.log (1 + r)))
    (fun r hr ↦ ?_) (tendsto_radial_lower_PM M)
  refine le_antisymm ?_ ?_
  · have hneg_mem : (-(r : ℂ)) ∈ sphere (0 : ℂ) r := by
      simp [Real.norm_of_nonneg hr.1.le]
    have hbdd : BddBelow
        ((fun z : ℂ ↦ ‖harmonicMap (extremalPMFst M) extremalPMSnd z -
          harmonicMap (extremalPMFst M) extremalPMSnd 0‖) '' sphere (0 : ℂ) r) := by
      refine ⟨0, fun _ hmem ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := hmem
      exact norm_nonneg _
    have hle := csInf_le hbdd ⟨-(r : ℂ), hneg_mem, rfl⟩
    dsimp only at hle
    have hval : harmonicMap (extremalPMFst M) extremalPMSnd (-(r : ℂ)) -
        harmonicMap (extremalPMFst M) extremalPMSnd 0 =
        -(((r + 2 * M * (r - (1 + r) * Real.log (1 + r)) : ℝ) : ℂ)) := by
      simp only [harmonicMap_apply, extremalPMFst, extremalPMSnd, map_zero, add_zero, sub_zero,
        Complex.log_one]
      have hlog : Complex.log (1 - -(r : ℂ)) = (Real.log (1 + r) : ℂ) := by
        rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_log (by linarith [hr.1])]
      rw [hlog]
      push_cast
      ring
    have hnonneg : 0 ≤ r + 2 * M * (r - (1 + r) * Real.log (1 + r)) :=
      radial_lower_PM_nonneg hM hM_upper hr.1.le hr.2.le
    rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hle
    exact hle
  · have hne : ((fun z : ℂ ↦ ‖harmonicMap (extremalPMFst M) extremalPMSnd z -
        harmonicMap (extremalPMFst M) extremalPMSnd 0‖) '' sphere (0 : ℂ) r).Nonempty := by
      refine ⟨_, (r : ℂ), ?_, rfl⟩
      simp [Real.norm_of_nonneg hr.1.le]
    refine le_csInf hne fun _ hmem ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hmem
    dsimp only
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr.2
    have hlow := hf.radial_lower_le_norm_harmonicMap hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at hlow
    rwa [hf.1.harmonicMap_zero, sub_zero]

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f_M` at `z = (r : ℂ)` for `3 ≤ N`
and `r ∈ [0, 1)`. -/
theorem refinedBohrRogosinskiSum_extremalPM_of_three_le
    {M : ℝ} (hM : 0 < M) {m N : ℕ} (hN : 3 ≤ N) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m N (r : ℂ) r =
      phiPM N m M μ lam ((N - 1) / 2) r + (1 + 2 * M * (1 - 2 * Real.log 2)) := by
  set t : ℕ := (N - 1) / 2
  have ht1 : 1 ≤ t := by omega
  have ht_ne : t ≠ 0 := by omega
  have hf := isClassPM_extremalPM hM
  have hfz : ‖harmonicMap (extremalPMFst M) extremalPMSnd (r : ℂ)‖ =
      upperBoundPM M r := by
    have hnonneg : 0 ≤ upperBoundPM M r := by
      rw [upperBoundPM_eq_tsum hr0 hr1]
      exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
    have hval : harmonicMap (extremalPMFst M) extremalPMSnd (r : ℂ) =
        ((upperBoundPM M r : ℝ) : ℂ) := by
      simp only [harmonicMap_apply, extremalPMFst, extremalPMSnd, upperBoundPM_def,
        map_zero, add_zero]
      have hlog : Complex.log (1 - (r : ℂ)) = (Real.log (1 - r) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
      rw [hlog]
      push_cast
      ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcoeff_norm : ∀ n : ℕ, 2 ≤ n →
      ‖taylorCoeffZero (extremalPMFst M) n‖ + ‖taylorCoeffZero extremalPMSnd n‖ =
        2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
    intro n hn
    have hg0 : taylorCoeffZero extremalPMSnd n = 0 := by
      unfold extremalPMSnd
      simp [taylorCoeffZero_def]
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    rw [taylorCoeffZero_extremalPMFst_of_two_le M hn, hg0, norm_zero, add_zero,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htail1 :
      (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + N)‖ +
        ‖taylorCoeffZero extremalPMSnd (k + N)‖) * r ^ (k + N)) =
      2 * M * (r + (1 - r) * Real.log (1 - r) -
        ∑ n ∈ Finset.Icc 2 (N - 1), r ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [tailPM_eq_tsum (by omega : 2 ≤ N) hr0 hr1]
    congr 1; ext k
    rw [hcoeff_norm (k + N) (by omega)]
    push_cast
    ring
  have hfin_sq :
      (∑ n ∈ Finset.Icc 1 t,
        (‖taylorCoeffZero (extremalPMFst M) n‖ + ‖taylorCoeffZero extremalPMSnd n‖) ^ 2) =
      1 + 4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
      (fun n ↦ (‖taylorCoeffZero (extremalPMFst M) n‖ +
        ‖taylorCoeffZero extremalPMSnd n‖) ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩)
    have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase] at hsplit
    have hn1 : (‖taylorCoeffZero (extremalPMFst M) 1‖ +
        ‖taylorCoeffZero extremalPMSnd 1‖) ^ 2 = 1 := by
      simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
    have hrest : ∑ n ∈ Finset.Icc 2 t,
        (‖taylorCoeffZero (extremalPMFst M) n‖ +
          ‖taylorCoeffZero extremalPMSnd n‖) ^ 2 =
        4 * M ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hcoeff_norm n (Finset.mem_Icc.mp hn).1]
      field_simp; ring
    linarith
  have hlam_sum :
      (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + t + 1)‖ +
        ‖taylorCoeffZero extremalPMSnd (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) =
      4 * M ^ 2 * G2PM t r := by
    rw [G2PM_eq_tsum hr0 hr1 t, ← tsum_mul_left]
    have hmax : max 2 (t + 1) = t + 1 := by omega
    rw [hmax]
    congr 1; ext k
    rw [hcoeff_norm (k + t + 1) (by omega)]
    push_cast
    rw [div_pow]
    ring
  rw [refinedBohrRogosinskiSum_def, phiPM_def, correctedPhiPM_def]
  dsimp only
  rw [show (N - 1) / 2 = t from rfl, hfz, htail1, hfin_sq, hlam_sum]
  simp only [ht_ne, ↓reduceIte]
  ring

/-- **Sharpness of Theorem 2.2** (eq. (2.1) radial liminf convention): For
$0 < M < \frac{1}{2(\log 4 - 1)}$, $\mu, \lambda \ge 0$, $1 \le m$, and $5 \le N$, the extremal
mapping $f_M \in \mathcal{P}^0_{\mathcal{H}}(M)$ attains equality against
`boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd)` at
$r = R^{m, N, t}_{2, \mu, \lambda}(M)$ and strictly exceeds it for every
$r \in (R^{m, N, t}_{2, \mu, \lambda}(M), 1)$. See
`sharpness_refinedBohrRogosinskiSum_PM_topological_of_le` for `topologicalBoundaryDistAtZero` on
the univalent subrange $0 < M \le \frac{1}{2\log 2}$. -/
theorem sharpness_refinedBohrRogosinskiSum_PM
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) :
    let R := bohrRadiusPM N m M μ lam ((N - 1) / 2)
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m N (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m N (r : ℂ) r := by
  intro R
  set t : ℕ := (N - 1) / 2
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusPM_spec (by omega : 2 ≤ N) hm hM hM_upper hμ hlam t
  have hdist := boundaryDistAtZero_extremalPM hM hM_upper
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPM_of_three_le hM (by omega : 3 ≤ N) μ lam
      hR_Ioo.1.le hR_Ioo.2, hR_eq, zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPM (by omega : 2 ≤ N) hm hM hμ hlam t) hR_Ioo hR_eq).2 r hr
    rw [refinedBohrRogosinskiSum_extremalPM_of_three_le hM (by omega : 3 ≤ N) μ lam
      (hR_Ioo.1.trans hr.1).le hr.2, hdist]
    linarith

/-- On the univalent subrange `0 < M ≤ 1 / (2 log 2)`, `f_M` is injective on `ball 0 1`
(since `Re f_M'(z) > 0` on convex `ball 0 1`). -/
theorem injOn_extremalPMFst_of_le {M : ℝ} (hM : 0 < M)
    (hM_le : M ≤ 1 / (2 * Real.log 2)) :
    Set.InjOn (harmonicMap (extremalPMFst M) extremalPMSnd) (ball (0 : ℂ) 1) := by
  rw [show harmonicMap (extremalPMFst M) extremalPMSnd = extremalPMFst M from
    funext fun z ↦ by simp [harmonicMap_apply, extremalPMSnd]]
  have hf_cc := (isClassPM_extremalPM hM).isCloseToConvexPAlpha_zero hM_le
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hz_ne
  let γ : ℝ → ℂ := fun t ↦ z₁ + (t : ℂ) * (z₂ - z₁)
  let ψ : ℝ → ℝ := fun t ↦ ((extremalPMFst M (γ t) - extremalPMFst M z₁) / (z₂ - z₁)).re
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    simpa [γ, Complex.real_smul, add_comm] using
      (convex_ball (0 : ℂ) 1).add_smul_sub_mem hz₁ hz₂ ht
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (deriv (extremalPMFst M) (γ t)).re t := by
    intro t ht
    have hline : HasDerivAt γ (z₂ - z₁) t := by
      simpa [γ] using (Complex.ofRealCLM.hasDerivAt.mul_const (z₂ - z₁)).const_add z₁
    have hdiff :=
      (hf_cc.1.1.1.analyticAt (isOpen_ball.mem_nhds (hγ_mem t ht))).differentiableAt.hasDerivAt
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (((hdiff.scomp t hline).sub_const (extremalPMFst M z₁)).div_const (z₂ - z₁))
    refine hre.congr_deriv ?_
    simp only [Complex.reCLM_apply, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hz_ne))]
  have hψ_mono : StrictMonoOn ψ (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hψ_deriv t ht_cc).deriv]
    have hpos := hf_cc.2 (γ t) (hγ_mem t ht_cc)
    have hg0 : deriv extremalPMSnd (γ t) = 0 := by
      change deriv (fun _ : ℂ ↦ (0 : ℂ)) (γ t) = 0; simp
    simpa [hg0] using hpos
  have h01 := hψ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  simp only [ψ, γ, Complex.ofReal_zero, zero_mul, add_zero, sub_self, zero_div, Complex.zero_re,
    Complex.ofReal_one, one_mul, add_sub_cancel, heq] at h01
  exact lt_irrefl 0 h01

/-- The univalence cutoff `1 / (2 log 2)` lies strictly below the class cutoff
`1 / (2 (log 4 - 1))`. -/
theorem one_div_two_mul_log_two_lt :
    1 / (2 * Real.log 2) < 1 / (2 * (Real.log 4 - 1)) := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlog4_gt : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by positivity) (by linarith [Real.exp_one_gt_d9])
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- On `0 < M ≤ 1 / (2 log 2)`, `topologicalBoundaryDistAtZero` of `f_M` equals
`1 + 2M(1 - 2 log 2)` (matching `boundaryDistAtZero`). -/
theorem topologicalBoundaryDistAtZero_extremalPM_of_le {M : ℝ} (hM : 0 < M)
    (hM_le : M ≤ 1 / (2 * Real.log 2)) :
    topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) =
      1 + 2 * M * (1 - 2 * Real.log 2) := by
  have hf := isClassPM_extremalPM hM
  refine le_antisymm ?_ hf.topologicalBoundaryDistAtZero_ge
  let f := harmonicMap (extremalPMFst M) extremalPMSnd
  let L : ℝ := 1 + 2 * M * (1 - 2 * Real.log 2)
  let w : ℂ := -((L : ℝ) : ℂ)
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  let z : ℕ → ℂ := fun k ↦ -(r k : ℂ)
  have hr_Ico : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1 := fun k ↦
    ⟨by have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith); dsimp [r]; linarith,
      sub_lt_self 1 (by positivity)⟩
  have hz_ball : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    simpa [mem_ball_zero_iff, z, Real.norm_of_nonneg (hr_Ico k).1] using (hr_Ico k).2
  have hf_val : ∀ k : ℕ,
      f (z k) = -(((r k + 2 * M * (r k - (1 + r k) * Real.log (1 + r k)) : ℝ) : ℂ)) := fun k ↦ by
    simp only [f, z, harmonicMap_apply, extremalPMFst, extremalPMSnd, map_zero, add_zero]
    rw [show Complex.log (1 - -(r k : ℂ)) = (Real.log (1 + r k) : ℂ) by
      rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_log (by linarith [(hr_Ico k).1])]]
    push_cast; ring
  have hr_tend : Tendsto r atTop (nhdsWithin 1 (Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ (hr_Ico k).2)
    have h0 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [r] using h0
  have hf_tend : Tendsto (fun k ↦ f (z k)) atTop (𝓝 w) := by
    convert ((Complex.continuous_ofReal.tendsto L).comp
      ((tendsto_radial_lower_PM M).comp hr_tend)).neg using 1
    ext k; exact hf_val k
  have hw_cl : w ∈ closure (f '' ball (0 : ℂ) 1) :=
    mem_closure_of_tendsto hf_tend (Eventually.of_forall fun k ↦ ⟨z k, hz_ball k, rfl⟩)
  have hw_not_int : w ∉ interior (f '' ball (0 : ℂ) 1) := by
    intro hw_int
    obtain ⟨z₀, hz₀_ball, hfz₀⟩ := interior_subset hw_int
    let δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hz₀_ball]
    have hU_sub : ball z₀ δ ⊆ ball (0 : ℂ) 1 := fun y hy ↦ by
      rw [mem_ball_zero_iff]
      have h1 := mem_ball_iff_norm.mp hy; have h2 := mem_ball_zero_iff.mp hz₀_ball
      calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ < δ + ‖z₀‖ := by linarith
        _ < 1 := by dsimp [δ]; linarith
    have hjac : ‖deriv extremalPMSnd z₀‖ < ‖deriv (extremalPMFst M) z₀‖ :=
      lt_of_lt_of_le (by linarith [(hf.isCloseToConvexPAlpha_zero hM_le).2 z₀ hz₀_ball])
        (Complex.re_le_norm _)
    have hnhds := harmonicMap_image_mem_nhds_of_norm_deriv_lt hf.1.1.1 hf.1.1.2.1 hz₀_ball hjac
      (isOpen_ball.mem_nhds (mem_ball_self hδ))
    change f '' ball z₀ δ ∈ 𝓝 (f z₀) at hnhds
    rw [hfz₀] at hnhds
    have hev_gt : ∀ᶠ k in atTop, (1 + ‖z₀‖) / 2 < r k :=
      (tendsto_order.mp (tendsto_nhdsWithin_iff.mp hr_tend).1).1 _
        (by linarith [mem_ball_zero_iff.mp hz₀_ball])
    obtain ⟨k, ⟨y, hy_ball, hy_eq⟩, hk_gt⟩ := ((hf_tend.eventually hnhds).and hev_gt).exists
    have hzy : z k = y := injOn_extremalPMFst_of_le hM hM_le (hz_ball k) (hU_sub hy_ball) hy_eq.symm
    have hnorm_y : ‖y‖ < (1 + ‖z₀‖) / 2 := by
      have h1 := mem_ball_iff_norm.mp hy_ball
      calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ < δ + ‖z₀‖ := by linarith
        _ = (1 + ‖z₀‖) / 2 := by dsimp [δ]; ring
    have hnorm_zk : ‖z k‖ = r k := by simp [z, Real.norm_of_nonneg (hr_Ico k).1]
    linarith [hzy ▸ hnorm_zk]
  have hL_pos : 0 < L := one_add_two_mul_M_pos (hM_le.trans_lt one_div_two_mul_log_two_lt)
  calc topologicalBoundaryDistAtZero f
      ≤ dist (f 0) w := Metric.infDist_le_dist_of_mem ⟨hw_cl, hw_not_int⟩
    _ = ‖w‖ := by
        rw [dist_comm, Complex.dist_eq]
        change ‖w - harmonicMap (extremalPMFst M) extremalPMSnd 0‖ = ‖w‖
        rw [hf.1.harmonicMap_zero, sub_zero]
    _ = L := by simp [w, Real.norm_of_nonneg hL_pos.le]

/-- **Sharpness of Theorem 2.2** for `topologicalBoundaryDistAtZero` on
$0 < M \le \frac{1}{2\log 2}$. -/
theorem sharpness_refinedBohrRogosinskiSum_PM_topological_of_le
    {M μ lam : ℝ} (hM : 0 < M) (hM_le : M ≤ 1 / (2 * Real.log 2))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) :
    let R := bohrRadiusPM N m M μ lam ((N - 1) / 2)
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m N (R : ℂ) R =
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      topologicalBoundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m N (r : ℂ) r := by
  have hM_upper := hM_le.trans_lt one_div_two_mul_log_two_lt
  have hsh := sharpness_refinedBohrRogosinskiSum_PM hM hM_upper hμ hlam hm hN
  rwa [boundaryDistAtZero_extremalPM hM hM_upper,
    ← topologicalBoundaryDistAtZero_extremalPM_of_le hM hM_le] at hsh

end ExtremalPM

/-! ### Small-$N$ Refined Bohr–Rogosinski Inequalities for $\mathcal{P}^0_{\mathcal{H}}(M)$
(Corollary 2.2) -/

section CorollaryPM

/-- Auxiliary functional $\mathcal{L}^M_1(r) =
r^2 + 4M^2[(r^2 + 1)\mathrm{Li}_2(r^2) + 2(r^2 - 1)\log(1 - r^2) - 3r^2]$ in Corollary 2.2. -/
noncomputable def L1M (M r : ℝ) : ℝ :=
  r ^ 2 + 4 * M ^ 2 *
    ((r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2)

/-- Auxiliary functional $\mathcal{L}^M_2(m, r) = (G_M(r))^m - 1 - 2M(1 - 2\log 2)$
in Corollary 2.2. -/
noncomputable def L2M (M : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  (upperBoundPM M r) ^ m - 1 - 2 * M * (1 - 2 * Real.log 2)

/-- Auxiliary functional $\mathcal{L}_3(r) = r + (1 - r)\log(1 - r)$ in Corollary 2.2. -/
noncomputable def L3M (r : ℝ) : ℝ :=
  r + (1 - r) * Real.log (1 - r)

/-- Determining function for Corollary 2.2(i) ($N = 1, t = 0$). -/
noncomputable def phiPMN1 (m : ℕ) (M lam r : ℝ) : ℝ :=
  r + 2 * M * L3M r + L2M M m r + lam * (1 + r / (1 - r)) * L1M M r

/-- Determining function for Corollary 2.2(ii) ($N = 2, t = 0$). -/
noncomputable def phiPMN2 (m : ℕ) (M lam r : ℝ) : ℝ :=
  2 * M * L3M r + L2M M m r + lam * (1 + r / (1 - r)) * L1M M r

/-- Determining function for Corollary 2.2(iii) ($N = 3, t = 1$). -/
noncomputable def phiPMN3 (m : ℕ) (M μ lam r : ℝ) : ℝ :=
  2 * M * (L3M r - r ^ 2 / 2) + L2M M m r +
    μ * (r ^ 3 / (1 - r)) + lam * (1 + r / (1 - r)) * (L1M M r - r ^ 2)

/-- Determining function for Corollary 2.2(iv) ($N = 4, t = 1$). -/
noncomputable def phiPMN4 (m : ℕ) (M μ lam r : ℝ) : ℝ :=
  2 * M * (L3M r - r ^ 2 / 2 - r ^ 3 / 6) + L2M M m r +
    μ * (r ^ 4 / (1 - r)) + lam * (1 + r / (1 - r)) * (L1M M r - r ^ 2)

/-- The unique root $R^{m, 1, 0}_{2, \mu, \lambda}(M) \in (0, 1)$ in Corollary 2.2(i). -/
noncomputable def bohrRadiusPMN1 (m : ℕ) (M lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPMN1 m M lam r = 0

/-- The unique root $R^{m, 2, 0}_{2, \mu, \lambda}(M) \in (0, 1)$ in Corollary 2.2(ii). -/
noncomputable def bohrRadiusPMN2 (m : ℕ) (M lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPMN2 m M lam r = 0

/-- The unique root $R^{m, 3, 1}_{2, \mu, \lambda}(M) \in (0, 1)$ in Corollary 2.2(iii). -/
noncomputable def bohrRadiusPMN3 (m : ℕ) (M μ lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPMN3 m M μ lam r = 0

/-- The unique root $R^{m, 4, 1}_{2, \mu, \lambda}(M) \in (0, 1)$ in Corollary 2.2(iv). -/
noncomputable def bohrRadiusPMN4 (m : ℕ) (M μ lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiPMN4 m M μ lam r = 0

/-- Tail bound for $N = 2$: $\sum_{k=0}^\infty (|a_{k+2}| + |b_{k+2}|) r^{k+2} \le
2M \mathcal{L}_3(r)$. -/
lemma IsClassPM.tail2_le_L3M {M : ℝ} {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2)) ≤
      2 * M * L3M r := by
  have hM := hf.pos
  have hsub_eq : 2 * M * L3M r =
      ∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2) := by
    unfold L3M
    have ht := tsum_pow_div_mul_pred_ge_two hr0 hr1
    have heq : (∑' k : ℕ, 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2)) =
        (2 * M) * ∑' k : ℕ, r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) := by
      rw [← tsum_mul_left]; congr 1; ext k; ring
    rw [heq, ht]
  rw [hsub_eq]
  have hmaj : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2)) :=
    (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr0 hr1).congr
      fun k ↦ by push_cast; ring_nf
  have hterm : ∀ k : ℕ,
      (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2) ≤
        2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 2)
    push_cast at hc
    have hden : ((k : ℝ) + 2) * ((k : ℝ) + 2 - 1) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by ring
    rw [hden] at hc
    gcongr
  have hs_lhs : Summable (fun k : ℕ ↦
      (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hmaj
  exact Summable.tsum_le_tsum hterm hs_lhs hmaj

/-- Series representation of `L1M M r` on `[0, 1)`. -/
lemma L1M_eq_tsum (M : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    L1M M r =
      r ^ 2 + 4 * M ^ 2 *
        ∑' k : ℕ, r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  unfold L1M
  rw [tsum_pow_sq_div_mul_pred_sq_ge_two hr0 hr1]

/-- Quadratic tail bound for $t = 0$:
$\sum_{k=0}^\infty (|a_{k+1}| + |b_{k+1}|)^2 r^{2(k+1)} \le \mathcal{L}^M_1(r)$. -/
lemma IsClassPM.quad_tail_zero_le_L1M {M : ℝ} {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero h (k + 0 + 1)‖ +
      ‖taylorCoeffZero g (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) ≤ L1M M r := by
  have hM := hf.pos
  have hmaj_tail : Summable (fun k : ℕ ↦
      4 * M ^ 2 * (r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2))) :=
    (summable_pow_sq_div_mul_pred_sq_ge_two hr0 hr1).mul_left (4 * M ^ 2)
  have hterm_tail : ∀ k : ℕ,
      (‖taylorCoeffZero h (k + 1 + 0 + 1)‖ +
        ‖taylorCoeffZero g (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 1 + 0 + 1)) ≤
      4 * M ^ 2 * (r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 1 + 0 + 1)
    push_cast at hc
    have hden : ((k : ℝ) + 1 + 0 + 1) * ((k : ℝ) + 1 + 0 + 1 - 1) =
        ((k : ℝ) + 2) * ((k : ℝ) + 1) := by ring
    rw [hden] at hc
    have hpow : r ^ (2 * (k + 1 + 0 + 1)) = r ^ (2 * (k + 2)) := by ring
    rw [hpow]
    calc (‖taylorCoeffZero h (k + 1 + 0 + 1)‖ +
            ‖taylorCoeffZero g (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 2))
        ≤ (2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1))) ^ 2 * r ^ (2 * (k + 2)) := by gcongr
      _ = 4 * M ^ 2 * (r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
          rw [div_pow]; ring
  have hs_all : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + 0 + 1)‖ +
      ‖taylorCoeffZero g (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_tail hmaj_tail
  rw [← hs_all.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, one_pow, mul_one, one_mul]
  rw [L1M_eq_tsum M hr0 hr1, ← tsum_mul_left]
  have htail_le := Summable.tsum_le_tsum hterm_tail ((summable_nat_add_iff 1).mpr hs_all) hmaj_tail
  linarith

/-- Algebraic relation between `phiPMN2` and `phiPM 2 m M 0 lam 0`. -/
lemma phiPMN2_eq_phiPM (m : ℕ) (M lam x : ℝ) :
    phiPMN2 m M lam x = phiPM 2 m M 0 lam 0 x + lam * (1 + x / (1 - x)) * x ^ 2 := by
  rw [phiPM_def, correctedPhiPM_def, G2PM_def]
  unfold phiPMN2 L3M L2M L1M
  have hemp1 : Finset.Icc 2 (2 - 1) = ∅ := by decide
  have hemp2 : Finset.Icc 2 0 = ∅ := by decide
  rw [hemp1, hemp2]
  simp only [↓reduceIte, Finset.sum_empty, sub_zero, zero_mul, add_zero]
  ring

/-- Identity equating `phiPMN3` with `phiPM 3 m M μ lam 1`. -/
lemma phiPMN3_eq_phiPM (m : ℕ) (M μ lam x : ℝ) :
    phiPMN3 m M μ lam x = phiPM 3 m M μ lam 1 x := by
  rw [phiPM_def, correctedPhiPM_def, G2PM_def]
  unfold phiPMN3 L3M L2M L1M
  have hicc2 : Finset.Icc 2 (3 - 1) = {2} := by decide
  have hicc_empty : Finset.Icc 2 1 = ∅ := by decide
  rw [hicc2, hicc_empty]
  simp only [Nat.one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
    Finset.sum_singleton, Nat.cast_ofNat, sub_zero]
  ring

/-- Identity equating `phiPMN4` with `phiPM 4 m M μ lam 1`. -/
lemma phiPMN4_eq_phiPM (m : ℕ) (M μ lam x : ℝ) :
    phiPMN4 m M μ lam x = phiPM 4 m M μ lam 1 x := by
  rw [phiPM_def, correctedPhiPM_def, G2PM_def]
  unfold phiPMN4 L3M L2M L1M
  have hicc3 : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have hicc_empty : Finset.Icc 2 1 = ∅ := by decide
  have hsub4 : 4 - 1 = 3 := by decide
  rw [hsub4, hicc3, hicc_empty,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  simp only [Nat.one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero, Nat.cast_ofNat,
    sub_zero]
  ring

/-- Continuity of `phiPMN2 m M lam` on `[0, 1)`. -/
lemma continuousOn_phiPMN2 (m : ℕ) (M lam : ℝ) :
    ContinuousOn (phiPMN2 m M lam) (Ico 0 1) := by
  have heq : phiPMN2 m M lam =
      fun x ↦ phiPM 2 m M 0 lam 0 x + lam * (1 + x / (1 - x)) * x ^ 2 := by
    ext x; exact phiPMN2_eq_phiPM m M lam x
  rw [heq]
  have h1r : ∀ x ∈ Ico (0 : ℝ) 1, 1 - x ≠ 0 := fun x hx ↦ by linarith [hx.2]
  exact (continuousOn_phiPM 2 m M 0 lam 0).add
    ((continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.div (continuous_const.sub continuous_id).continuousOn h1r))).mul
      (continuous_pow 2).continuousOn)

/-- Continuity of `phiPMN1 m M lam` on `[0, 1)`. -/
lemma continuousOn_phiPMN1 (m : ℕ) (M lam : ℝ) :
    ContinuousOn (phiPMN1 m M lam) (Ico 0 1) := by
  have heq : phiPMN1 m M lam = fun x ↦ x + phiPMN2 m M lam x := by
    ext x; unfold phiPMN1 phiPMN2; ring
  rw [heq]
  exact continuousOn_id.add (continuousOn_phiPMN2 m M lam)

/-- Monotonicity of `phiPMN2 m M lam` on `[0, 1)` for `0 < M` and `0 ≤ lam`. -/
lemma monotoneOn_phiPMN2 (m : ℕ) {M lam : ℝ} (hM : 0 < M) (hlam : 0 ≤ lam) :
    MonotoneOn (phiPMN2 m M lam) (Ico 0 1) := by
  intro r hr R hR hrR
  have hr0 : 0 ≤ r := hr.1
  have hR0 : 0 ≤ R := hR.1
  unfold phiPMN2 L2M L3M L1M
  have hG_le : upperBoundPM M r ≤ upperBoundPM M R := by
    rw [upperBoundPM_eq_tsum hr.1 hr.2, upperBoundPM_eq_tsum hR.1 hR.2]
    have hs1 : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2)) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr.1 hr.2).congr
        fun k ↦ by push_cast; ring_nf
    have hs2 : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * R ^ (k + 2)) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hR.1 hR.2).congr
        fun k ↦ by push_cast; ring_nf
    have hts := Summable.tsum_le_tsum (fun k ↦ by gcongr) hs1 hs2
    linarith
  have hG_nonneg : 0 ≤ upperBoundPM M r := by
    rw [upperBoundPM_eq_tsum hr.1 hr.2]
    exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
  have hGm_le : (upperBoundPM M r) ^ m ≤ (upperBoundPM M R) ^ m :=
    pow_le_pow_left₀ hG_nonneg hG_le m
  have hL3_le : 2 * M * (r + (1 - r) * Real.log (1 - r)) ≤
      2 * M * (R + (1 - R) * Real.log (1 - R)) := by
    have ht1 := tsum_pow_div_mul_pred_ge_two hr.1 hr.2
    have ht2 := tsum_pow_div_mul_pred_ge_two hR.1 hR.2
    have hs1 : Summable (fun k : ℕ ↦ r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ)))) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) 1 hr.1 hr.2).congr
        fun k ↦ by push_cast; ring_nf
    have hs2 : Summable (fun k : ℕ ↦ R ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ)))) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) 1 hR.1 hR.2).congr
        fun k ↦ by push_cast; ring_nf
    have hts := Summable.tsum_le_tsum (fun k ↦ by gcongr) hs1 hs2
    nlinarith
  have hL1_nonneg : 0 ≤ r ^ 2 + 4 * M ^ 2 *
      ((r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2) := by
    rw [← tsum_pow_sq_div_mul_pred_sq_ge_two hr.1 hr.2]
    have hts_nonneg : 0 ≤ ∑' k : ℕ,
        r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2) :=
      tsum_nonneg fun _ ↦ by positivity
    have hsqM : 0 ≤ M ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg r]
  have hL1_le : r ^ 2 + 4 * M ^ 2 *
      ((r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2) ≤
      R ^ 2 + 4 * M ^ 2 *
      ((R ^ 2 + 1) * realDilog (R ^ 2) + 2 * (R ^ 2 - 1) * Real.log (1 - R ^ 2) - 3 * R ^ 2) := by
    rw [← tsum_pow_sq_div_mul_pred_sq_ge_two hr.1 hr.2,
      ← tsum_pow_sq_div_mul_pred_sq_ge_two hR.1 hR.2]
    have hts : ∑' k : ℕ, r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2) ≤
        ∑' k : ℕ, R ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2) :=
      Summable.tsum_le_tsum (fun k ↦ by gcongr)
        (summable_pow_sq_div_mul_pred_sq_ge_two hr.1 hr.2)
        (summable_pow_sq_div_mul_pred_sq_ge_two hR.1 hR.2)
    have hrR2 : r ^ 2 ≤ R ^ 2 := by nlinarith
    have hsqM : 0 ≤ M ^ 2 := sq_nonneg _
    nlinarith
  have hrat_le : 1 + r / (1 - r) ≤ 1 + R / (1 - R) := by
    have h1R : 0 < 1 - R := by linarith [hR.2]
    gcongr
  have hrat_nonneg : 0 ≤ 1 + r / (1 - r) :=
    add_nonneg zero_le_one (div_nonneg hr0 (by linarith [hr.2]))
  have hprod_le : lam * (1 + r / (1 - r)) * (r ^ 2 + 4 * M ^ 2 *
        ((r ^ 2 + 1) * realDilog (r ^ 2) + 2 * (r ^ 2 - 1) * Real.log (1 - r ^ 2) - 3 * r ^ 2)) ≤
      lam * (1 + R / (1 - R)) * (R ^ 2 + 4 * M ^ 2 *
        ((R ^ 2 + 1) * realDilog (R ^ 2) +
          2 * (R ^ 2 - 1) * Real.log (1 - R ^ 2) - 3 * R ^ 2)) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul hrat_le hL1_le hL1_nonneg (hrat_nonneg.trans hrat_le))
        hlam
  linarith

/-- Strict monotonicity of `phiPMN2 m M lam` on `[0, 1)` for `1 ≤ m`, `0 < M`, `0 ≤ lam`. -/
lemma strictMonoOn_phiPMN2 {m : ℕ} (hm : 1 ≤ m) {M lam : ℝ} (hM : 0 < M) (hlam : 0 ≤ lam) :
    StrictMonoOn (phiPMN2 m M lam) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [phiPMN2_eq_phiPM, phiPMN2_eq_phiPM]
  have h1 := strictMonoOn_phiPM (by omega : 2 ≤ 2) hm hM le_rfl hlam 0 hr₁ hr₂ hlt
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have hr₂0 : 0 ≤ r₂ := hr₂.1
  have hrat_le : 1 + r₁ / (1 - r₁) ≤ 1 + r₂ / (1 - r₂) := by
    have h1r₂ : 0 < 1 - r₂ := by linarith [hr₂.2]
    gcongr
  have hrat_nonneg : 0 ≤ 1 + r₁ / (1 - r₁) :=
    add_nonneg zero_le_one (div_nonneg hr₁0 (by linarith [hr₁.2]))
  have hsq_le : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  have hextra : lam * (1 + r₁ / (1 - r₁)) * r₁ ^ 2 ≤ lam * (1 + r₂ / (1 - r₂)) * r₂ ^ 2 := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul hrat_le hsq_le (sq_nonneg r₁) (hrat_nonneg.trans hrat_le)) hlam
  linarith

/-- Strict monotonicity of `phiPMN1 m M lam` on `[0, 1)` for `0 < M` and `0 ≤ lam`. -/
lemma strictMonoOn_phiPMN1 (m : ℕ) {M lam : ℝ} (hM : 0 < M) (hlam : 0 ≤ lam) :
    StrictMonoOn (phiPMN1 m M lam) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hm2 := monotoneOn_phiPMN2 m hM hlam hr₁ hr₂ hlt.le
  have h1 : phiPMN1 m M lam r₁ = r₁ + phiPMN2 m M lam r₁ := by unfold phiPMN1 phiPMN2; ring
  have h2 : phiPMN1 m M lam r₂ = r₂ + phiPMN2 m M lam r₂ := by unfold phiPMN1 phiPMN2; ring
  linarith

/-- Existence and uniqueness of `bohrRadiusPMN2 m M lam ∈ (0, 1)` in Corollary 2.2(ii). -/
theorem existsUnique_bohrRadiusPMN2 {m : ℕ} (hm : 1 ≤ m)
    {M lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPMN2 m M lam R = 0 := by
  obtain ⟨r₁, hr₁, hpos_base⟩ := exists_pos_phiPM (by omega : 2 ≤ 2) hm hM le_rfl hlam 0
  have hpos : 0 < phiPMN2 m M lam r₁ := by
    rw [phiPMN2_eq_phiPM]
    have hr₁0 : 0 ≤ r₁ := hr₁.1.le
    have hextra : 0 ≤ lam * (1 + r₁ / (1 - r₁)) * r₁ ^ 2 :=
      mul_nonneg (mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr₁0 (by linarith [hr₁.2]))))
        (sq_nonneg r₁)
    linarith
  have hneg : phiPMN2 m M lam 0 < 0 := by
    rw [phiPMN2_eq_phiPM]
    have h0 := phiPM_zero_neg (by omega : 1 ≤ 2) hm (μ := 0) (lam := lam) hM_upper 0
    simpa using h0
  have hcont : ContinuousOn (phiPMN2 m M lam) (Icc 0 r₁) :=
    (continuousOn_phiPMN2 m M lam).mono (Icc_subset_Ico_right hr₁.2)
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hr₁.1.le hcont ⟨hneg.le, hpos.le⟩
  have hR_ne0 : R ≠ 0 := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_ner₁ : R ≠ r₁ := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR_ne0.symm, (lt_of_le_of_ne hR_Icc.2 hR_ner₁).trans hr₁.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_phiPMN2 hm hM hlam
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · have := hmono (Ioo_subset_Ico_self hR'_Ioo) (Ioo_subset_Ico_self hR_Ioo) hlt
    linarith
  · rfl
  · have := hmono (Ioo_subset_Ico_self hR_Ioo) (Ioo_subset_Ico_self hR'_Ioo) hgt
    linarith

/-- Specification of `bohrRadiusPMN2 m M lam`. -/
theorem bohrRadiusPMN2_spec {m : ℕ} (hm : 1 ≤ m)
    {M lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam) :
    bohrRadiusPMN2 m M lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPMN2 m M lam (bohrRadiusPMN2 m M lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPMN2 hm hM hM_upper hlam).exists

/-- Existence and uniqueness of `bohrRadiusPMN1 m M lam ∈ (0, 1)` in Corollary 2.2(i). -/
theorem existsUnique_bohrRadiusPMN1 {m : ℕ} (hm : 1 ≤ m)
    {M lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPMN1 m M lam R = 0 := by
  set R₂ := bohrRadiusPMN2 m M lam
  obtain ⟨hR₂, hroot₂⟩ := bohrRadiusPMN2_spec hm hM hM_upper hlam
  have hpos : 0 < phiPMN1 m M lam R₂ := by
    have hrel : phiPMN1 m M lam R₂ = R₂ + phiPMN2 m M lam R₂ := by unfold phiPMN1 phiPMN2; ring
    linarith [hR₂.1]
  have hneg : phiPMN1 m M lam 0 < 0 := by
    have hrel : phiPMN1 m M lam 0 = phiPMN2 m M lam 0 := by unfold phiPMN1 phiPMN2; ring
    rw [hrel, phiPMN2_eq_phiPM]
    have h0 := phiPM_zero_neg (by omega : 1 ≤ 2) hm (μ := 0) (lam := lam) hM_upper 0
    simpa using h0
  have hcont : ContinuousOn (phiPMN1 m M lam) (Icc 0 R₂) :=
    (continuousOn_phiPMN1 m M lam).mono (Icc_subset_Ico_right hR₂.2)
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hR₂.1.le hcont ⟨hneg.le, hpos.le⟩
  have hR_ne0 : R ≠ 0 := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_neR₂ : R ≠ R₂ := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR_ne0.symm, (lt_of_le_of_ne hR_Icc.2 hR_neR₂).trans hR₂.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_phiPMN1 m hM hlam
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · have := hmono (Ioo_subset_Ico_self hR'_Ioo) (Ioo_subset_Ico_self hR_Ioo) hlt
    linarith
  · rfl
  · have := hmono (Ioo_subset_Ico_self hR_Ioo) (Ioo_subset_Ico_self hR'_Ioo) hgt
    linarith

/-- Specification of `bohrRadiusPMN1 m M lam`. -/
theorem bohrRadiusPMN1_spec {m : ℕ} (hm : 1 ≤ m)
    {M lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam) :
    bohrRadiusPMN1 m M lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPMN1 m M lam (bohrRadiusPMN1 m M lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPMN1 hm hM hM_upper hlam).exists

/-- Existence and uniqueness of `bohrRadiusPMN3 m M μ lam ∈ (0, 1)` in Corollary 2.2(iii). -/
theorem existsUnique_bohrRadiusPMN3 {m : ℕ} (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPMN3 m M μ lam R = 0 := by
  simp_rw [phiPMN3_eq_phiPM]
  exact existsUnique_bohrRadiusPM (by omega : 2 ≤ 3) hm hM hM_upper hμ hlam 1

/-- Specification of `bohrRadiusPMN3 m M μ lam`. -/
theorem bohrRadiusPMN3_spec {m : ℕ} (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    bohrRadiusPMN3 m M μ lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPMN3 m M μ lam (bohrRadiusPMN3 m M μ lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPMN3 hm hM hM_upper hμ hlam).exists

/-- Existence and uniqueness of `bohrRadiusPMN4 m M μ lam ∈ (0, 1)` in Corollary 2.2(iv). -/
theorem existsUnique_bohrRadiusPMN4 {m : ℕ} (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiPMN4 m M μ lam R = 0 := by
  simp_rw [phiPMN4_eq_phiPM]
  exact existsUnique_bohrRadiusPM (by omega : 2 ≤ 4) hm hM hM_upper hμ hlam 1

/-- Specification of `bohrRadiusPMN4 m M μ lam`. -/
theorem bohrRadiusPMN4_spec {m : ℕ} (hm : 1 ≤ m)
    {M μ lam : ℝ} (hM : 0 < M) (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    bohrRadiusPMN4 m M μ lam ∈ Ioo (0 : ℝ) 1 ∧
      phiPMN4 m M μ lam (bohrRadiusPMN4 m M μ lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusPMN4 hm hM hM_upper hμ hlam).exists

private lemma IsClassPM.refinedBohrRogosinskiSum_N1_le_const
    {M : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (μ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN1 m M lam) :
    refinedBohrRogosinskiSum h g μ lam m 1 z r ≤ 1 + 2 * M * (1 - 2 * Real.log 2) := by
  have hM := hf.pos
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN1_spec hm hM hM_upper hlam
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundPM M r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz, ← upperBoundPM_eq_tsum hr0 hr1] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have htail1 :
      (∑' k : ℕ, (‖taylorCoeffZero h (k + 1)‖ + ‖taylorCoeffZero g (k + 1)‖) * r ^ (k + 1)) ≤
      r + 2 * M * L3M r := by
    have hmaj2 : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2)) :=
      (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr0 hr1).congr
        fun k ↦ by push_cast; ring_nf
    have hs1 : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + 1)‖ +
        ‖taylorCoeffZero g (k + 1)‖) * r ^ (k + 1)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj2
      have hc := hf.norm_taylorCoeffZero_add_le (by omega : 2 ≤ k + 1 + 1)
      push_cast at hc
      have hidx : k + 1 + 1 = k + 2 := by omega
      have hden : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1) =
          ((k : ℝ) + 2) * ((k : ℝ) + 1) := by ring
      rw [hidx] at hc ⊢
      rw [hden] at hc
      gcongr
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
      hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, pow_one, one_mul]
    have htail2 := hf.tail2_le_L3M hr0 hr1
    have heq : (∑' k : ℕ, (‖taylorCoeffZero h (k + 1 + 1)‖ +
        ‖taylorCoeffZero g (k + 1 + 1)‖) * r ^ (k + 1 + 1)) =
        ∑' k : ℕ, (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2) := by
      congr 1
    rw [heq] at htail2
    linarith
  have hlam1 := hf.quad_tail_zero_le_L1M hr0 hr1
  have hmono_R := (strictMonoOn_phiPMN1 m hM hlam).monotoneOn ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hfac_lam : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_div, ↓reduceIte, mul_zero, zero_mul, add_zero]
  unfold phiPMN1 L2M at hmono_R hroot
  linarith [mul_le_mul_of_nonneg_left hlam1 hfac_lam]

private lemma IsClassPM.refinedBohrRogosinskiSum_N2_le_const
    {M : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (μ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN2 m M lam) :
    refinedBohrRogosinskiSum h g μ lam m 2 z r ≤ 1 + 2 * M * (1 - 2 * Real.log 2) := by
  have hM := hf.pos
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN2_spec hm hM hM_upper hlam
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundPM M r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz, ← upperBoundPM_eq_tsum hr0 hr1] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have htail2 := hf.tail2_le_L3M hr0 hr1
  have hlam1 := hf.quad_tail_zero_le_L1M hr0 hr1
  have hmono_R := monotoneOn_phiPMN2 m hM hlam ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hfac_lam : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
  have hdiv : (2 - 1) / 2 = 0 := by decide
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  rw [hdiv]
  simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
  unfold phiPMN2 L2M at hmono_R hroot
  linarith [mul_le_mul_of_nonneg_left hlam1 hfac_lam]

/-- **Corollary 2.2(i)** ($N = 1$, eq. (2.1) radial liminf convention): For
$f \in \mathcal{P}^0_{\mathcal{H}}(M)$ with $0 < M < \frac{1}{2(\log 4 - 1)}$, $\lambda \ge 0$, and
$1 \le m$, we have $S^f_{\mu, \lambda, m, 1}(z, r) \le \mathrm{boundaryDistAtZero}(f)$ for all
$|z| = r \le R^{m, 1, 0}_{2, \mu, \lambda}(M)$. -/
theorem cor_2_2_N1 {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN1 m M lam) :
    refinedBohrRogosinskiSum h g μ lam m 1 z r ≤ boundaryDistAtZero (harmonicMap h g) :=
  (hf.refinedBohrRogosinskiSum_N1_le_const hM_upper μ hlam hm hz hr0 hrR).trans
    hf.boundaryDistAtZero_ge

/-- **Corollary 2.2(ii)** ($N = 2$, eq. (2.1) radial liminf convention): For
$f \in \mathcal{P}^0_{\mathcal{H}}(M)$ with $0 < M < \frac{1}{2(\log 4 - 1)}$, $\lambda \ge 0$, and
$1 \le m$, we have $S^f_{\mu, \lambda, m, 2}(z, r) \le \mathrm{boundaryDistAtZero}(f)$ for all
$|z| = r \le R^{m, 2, 0}_{2, \mu, \lambda}(M)$. -/
theorem cor_2_2_N2 {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN2 m M lam) :
    refinedBohrRogosinskiSum h g μ lam m 2 z r ≤ boundaryDistAtZero (harmonicMap h g) :=
  (hf.refinedBohrRogosinskiSum_N2_le_const hM_upper μ hlam hm hz hr0 hrR).trans
    hf.boundaryDistAtZero_ge

/-- **Corollary 2.2(iii)** ($N = 3$, eq. (2.1) radial liminf convention): For
$f \in \mathcal{P}^0_{\mathcal{H}}(M)$ with $0 < M < \frac{1}{2(\log 4 - 1)}$,
$\mu, \lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 3}(z, r) \le \mathrm{boundaryDistAtZero}(f)$ for all
$|z| = r \le R^{m, 3, 1}_{2, \mu, \lambda}(M)$. -/
theorem cor_2_2_N3 {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m)
    {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN3 m M μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 3 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN3_spec hm hf.pos hM_upper hμ hlam
  have hR_phi : phiPM 3 m M μ lam ((3 - 1) / 2) (bohrRadiusPMN3 m M μ lam) = 0 := by
    rw [show (3 - 1) / 2 = 1 by decide, ← phiPMN3_eq_phiPM]; exact hroot
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPM (by omega : 2 ≤ 3) hm hf.pos hμ hlam ((3 - 1) / 2)) hR hR_phi).1
    r ⟨hr0, hrR⟩
  linarith [hf.refinedBohrRogosinskiSum_sub_le_phiPM (m := m) hμ hlam
    (by omega : 3 ≤ 3) hz hr0 (hrR.trans_lt hR.2), hf.boundaryDistAtZero_ge]

/-- **Corollary 2.2(iv)** ($N = 4$, eq. (2.1) radial liminf convention): For
$f \in \mathcal{P}^0_{\mathcal{H}}(M)$ with $0 < M < \frac{1}{2(\log 4 - 1)}$,
$\mu, \lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 4}(z, r) \le \mathrm{boundaryDistAtZero}(f)$ for all
$|z| = r \le R^{m, 4, 1}_{2, \mu, \lambda}(M)$. -/
theorem cor_2_2_N4 {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m)
    {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN4 m M μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 4 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN4_spec hm hf.pos hM_upper hμ hlam
  have hR_phi : phiPM 4 m M μ lam ((4 - 1) / 2) (bohrRadiusPMN4 m M μ lam) = 0 := by
    rw [show (4 - 1) / 2 = 1 by decide, ← phiPMN4_eq_phiPM]; exact hroot
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPM (by omega : 2 ≤ 4) hm hf.pos hμ hlam ((4 - 1) / 2)) hR hR_phi).1
    r ⟨hr0, hrR⟩
  linarith [hf.refinedBohrRogosinskiSum_sub_le_phiPM (m := m) hμ hlam
    (by omega : 3 ≤ 4) hz hr0 (hrR.trans_lt hR.2), hf.boundaryDistAtZero_ge]

/-- **Corollary 2.2(i)** ($N = 1$, topological Euclidean boundary distance version). -/
theorem cor_2_2_N1_topological {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN1 m M lam) :
    refinedBohrRogosinskiSum h g μ lam m 1 z r ≤
      topologicalBoundaryDistAtZero (harmonicMap h g) :=
  (hf.refinedBohrRogosinskiSum_N1_le_const hM_upper μ hlam hm hz hr0 hrR).trans
    hf.topologicalBoundaryDistAtZero_ge

/-- **Corollary 2.2(ii)** ($N = 2$, topological Euclidean boundary distance version). -/
theorem cor_2_2_N2_topological {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN2 m M lam) :
    refinedBohrRogosinskiSum h g μ lam m 2 z r ≤
      topologicalBoundaryDistAtZero (harmonicMap h g) :=
  (hf.refinedBohrRogosinskiSum_N2_le_const hM_upper μ hlam hm hz hr0 hrR).trans
    hf.topologicalBoundaryDistAtZero_ge

/-- **Corollary 2.2(iii)** ($N = 3$, topological Euclidean boundary distance version). -/
theorem cor_2_2_N3_topological {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m)
    {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN3 m M μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 3 z r ≤
      topologicalBoundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN3_spec hm hf.pos hM_upper hμ hlam
  have hR_phi : phiPM 3 m M μ lam ((3 - 1) / 2) (bohrRadiusPMN3 m M μ lam) = 0 := by
    rw [show (3 - 1) / 2 = 1 by decide, ← phiPMN3_eq_phiPM]; exact hroot
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPM (by omega : 2 ≤ 3) hm hf.pos hμ hlam ((3 - 1) / 2)) hR hR_phi).1
    r ⟨hr0, hrR⟩
  linarith [hf.refinedBohrRogosinskiSum_sub_le_phiPM (m := m) hμ hlam
    (by omega : 3 ≤ 3) hz hr0 (hrR.trans_lt hR.2), hf.topologicalBoundaryDistAtZero_ge]

/-- **Corollary 2.2(iv)** ($N = 4$, topological Euclidean boundary distance version). -/
theorem cor_2_2_N4_topological {M μ lam : ℝ} (hM_upper : M < 1 / (2 * (Real.log 4 - 1)))
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m)
    {h g : ℂ → ℂ} (hf : IsClassPM M h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusPMN4 m M μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 4 z r ≤
      topologicalBoundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN4_spec hm hf.pos hM_upper hμ hlam
  have hR_phi : phiPM 4 m M μ lam ((4 - 1) / 2) (bohrRadiusPMN4 m M μ lam) = 0 := by
    rw [show (4 - 1) / 2 = 1 by decide, ← phiPMN4_eq_phiPM]; exact hroot
  have hle0 := (nonpos_and_pos_of_strictMono_root
    (strictMonoOn_phiPM (by omega : 2 ≤ 4) hm hf.pos hμ hlam ((4 - 1) / 2)) hR hR_phi).1
    r ⟨hr0, hrR⟩
  linarith [hf.refinedBohrRogosinskiSum_sub_le_phiPM (m := m) hμ hlam
    (by omega : 3 ≤ 4) hz hr0 (hrR.trans_lt hR.2), hf.topologicalBoundaryDistAtZero_ge]

/-! ### Exact Extremal Evaluations and Sharpness of Corollary 2.2 -/

private lemma extremalPM_norm_at_real {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖harmonicMap (extremalPMFst M) extremalPMSnd (r : ℂ)‖ = upperBoundPM M r := by
  have hnonneg : 0 ≤ upperBoundPM M r := by
    rw [upperBoundPM_eq_tsum hr0 hr1]
    exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
  have hval : harmonicMap (extremalPMFst M) extremalPMSnd (r : ℂ) =
      ((upperBoundPM M r : ℝ) : ℂ) := by
    simp only [harmonicMap_apply, extremalPMFst, extremalPMSnd, upperBoundPM_def,
      map_zero, add_zero]
    have hlog : Complex.log (1 - (r : ℂ)) = (Real.log (1 - r) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
    rw [hlog]
    push_cast
    ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

private lemma extremalPM_coeff_norm_of_two_le {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (extremalPMFst M) n‖ + ‖taylorCoeffZero extremalPMSnd n‖ =
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hg0 : taylorCoeffZero extremalPMSnd n = 0 := by
    unfold extremalPMSnd
    simp [taylorCoeffZero_def]
  have hden_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [taylorCoeffZero_extremalPMFst_of_two_le M hn, hg0, norm_zero, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma extremalPM_tail2_eq_L3M {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + 2)‖ +
      ‖taylorCoeffZero extremalPMSnd (k + 2)‖) * r ^ (k + 2)) =
    2 * M * L3M r := by
  unfold L3M
  have ht := tsum_pow_div_mul_pred_ge_two hr0 hr1
  have heq : (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + 2)‖ +
        ‖taylorCoeffZero extremalPMSnd (k + 2)‖) * r ^ (k + 2)) =
      (2 * M) * ∑' k : ℕ, r ^ (k + 2) / (((k + 2 : ℝ)) * ((k + 1 : ℝ))) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [extremalPM_coeff_norm_of_two_le hM (by omega : 2 ≤ k + 2)]
    push_cast; ring
  rw [heq, ht]

private lemma extremalPM_quad_tail_zero_eq_L1M {M r : ℝ} (hM : 0 < M)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + 0 + 1)‖ +
      ‖taylorCoeffZero extremalPMSnd (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) =
    L1M M r := by
  have hf := isClassPM_extremalPM hM
  have hmaj_tail : Summable (fun k : ℕ ↦
      4 * M ^ 2 * (r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2))) :=
    (summable_pow_sq_div_mul_pred_sq_ge_two hr0 hr1).mul_left (4 * M ^ 2)
  have hterm_eq : ∀ k : ℕ,
      (‖taylorCoeffZero (extremalPMFst M) (k + 1 + 0 + 1)‖ +
        ‖taylorCoeffZero extremalPMSnd (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 1 + 0 + 1)) =
      4 * M ^ 2 * (r ^ (2 * (k + 2)) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
    intro k
    have hidx : k + 1 + 0 + 1 = k + 2 := by omega
    rw [hidx, extremalPM_coeff_norm_of_two_le hM (by omega : 2 ≤ k + 2)]
    push_cast
    rw [div_pow]; ring
  have hs_all : Summable (fun k : ℕ ↦ (‖taylorCoeffZero (extremalPMFst M) (k + 0 + 1)‖ +
      ‖taylorCoeffZero extremalPMSnd (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact hmaj_tail.congr fun k ↦ (hterm_eq k).symm
  rw [← hs_all.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, one_pow, mul_one, one_mul]
  rw [L1M_eq_tsum M hr0 hr1, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun k ↦ by simpa using hterm_eq k

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f_M` at `z = (r : ℂ)` for $N = 1$. -/
theorem refinedBohrRogosinskiSum_extremalPM_N1 {M : ℝ} (hM : 0 < M) (m : ℕ) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 1 (r : ℂ) r =
      phiPMN1 m M lam r + (1 + 2 * M * (1 - 2 * Real.log 2)) := by
  have hf := isClassPM_extremalPM hM
  have hmaj2 : Summable (fun k : ℕ ↦ 2 * M / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ (k + 2)) :=
    (summable_const_div_mul_pred_mul_pow (by omega : 2 ≤ 2) (2 * M) hr0 hr1).congr
      fun k ↦ by push_cast; ring_nf
  have hs1 : Summable (fun k : ℕ ↦ (‖taylorCoeffZero (extremalPMFst M) (k + 1)‖ +
      ‖taylorCoeffZero extremalPMSnd (k + 1)‖) * r ^ (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    refine hmaj2.congr fun k ↦ ?_
    have hidx : k + 1 + 1 = k + 2 := by omega
    rw [hidx, extremalPM_coeff_norm_of_two_le hM (by omega : 2 ≤ k + 2)]
    push_cast; ring
  have htail1 : (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + 1)‖ +
      ‖taylorCoeffZero extremalPMSnd (k + 1)‖) * r ^ (k + 1)) =
      r + 2 * M * L3M r := by
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
      hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, pow_one, one_mul]
    have heq : (∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + 1 + 1)‖ +
        ‖taylorCoeffZero extremalPMSnd (k + 1 + 1)‖) * r ^ (k + 1 + 1)) =
        ∑' k : ℕ, (‖taylorCoeffZero (extremalPMFst M) (k + 2)‖ +
          ‖taylorCoeffZero extremalPMSnd (k + 2)‖) * r ^ (k + 2) := by
      congr 1
    rw [heq, extremalPM_tail2_eq_L3M hM hr0 hr1]
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_div, ↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [extremalPM_norm_at_real hM hr0 hr1, htail1,
    extremalPM_quad_tail_zero_eq_L1M hM hr0 hr1]
  unfold phiPMN1 L2M
  ring

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f_M` at `z = (r : ℂ)` for $N = 2$. -/
theorem refinedBohrRogosinskiSum_extremalPM_N2 {M : ℝ} (hM : 0 < M) (m : ℕ) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 2 (r : ℂ) r =
      phiPMN2 m M lam r + (1 + 2 * M * (1 - 2 * Real.log 2)) := by
  have hdiv : (2 - 1) / 2 = 0 := by decide
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  rw [hdiv]
  simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [extremalPM_norm_at_real hM hr0 hr1,
    extremalPM_tail2_eq_L3M hM hr0 hr1,
    extremalPM_quad_tail_zero_eq_L1M hM hr0 hr1]
  unfold phiPMN2 L2M
  ring

/-- **Sharpness of Corollary 2.2(i)** ($N = 1$, eq. (2.1) radial liminf convention). -/
theorem sharpness_cor_2_2_N1 {M μ lam : ℝ} (hM : 0 < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN1 m M lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 1 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 1 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN1_spec hm hM hM_upper hlam
  have hdist := boundaryDistAtZero_extremalPM hM hM_upper
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPM_N1 hM m μ lam hR.1.le hR.2, hroot, zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPMN1 m hM hlam) hR hroot).2 r hr
    rw [refinedBohrRogosinskiSum_extremalPM_N1 hM m μ lam (hR.1.trans hr.1).le hr.2, hdist]
    linarith

/-- **Sharpness of Corollary 2.2(ii)** ($N = 2$, eq. (2.1) radial liminf convention). -/
theorem sharpness_cor_2_2_N2 {M μ lam : ℝ} (hM : 0 < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN2 m M lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 2 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 2 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN2_spec hm hM hM_upper hlam
  have hdist := boundaryDistAtZero_extremalPM hM hM_upper
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPM_N2 hM m μ lam hR.1.le hR.2, hroot, zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPMN2 hm hM hlam) hR hroot).2 r hr
    rw [refinedBohrRogosinskiSum_extremalPM_N2 hM m μ lam (hR.1.trans hr.1).le hr.2, hdist]
    linarith

/-- **Sharpness of Corollary 2.2(iii)** ($N = 3$, eq. (2.1) radial liminf convention). -/
theorem sharpness_cor_2_2_N3 {M μ lam : ℝ} (hM : 0 < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN3 m M μ lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 3 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 3 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN3_spec hm hM hM_upper hμ hlam
  have hroot' : phiPM 3 m M μ lam 1 R = 0 := by
    rw [← phiPMN3_eq_phiPM]; exact hroot
  have hdist := boundaryDistAtZero_extremalPM hM hM_upper
  have hdiv : (3 - 1) / 2 = 1 := by decide
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPM_of_three_le hM (by omega : 3 ≤ 3) μ lam
      hR.1.le hR.2, hdiv, hroot', zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPM (by omega : 2 ≤ 3) hm hM hμ hlam 1) hR hroot').2 r hr
    rw [refinedBohrRogosinskiSum_extremalPM_of_three_le hM (by omega : 3 ≤ 3) μ lam
      (hR.1.trans hr.1).le hr.2, hdiv, hdist]
    linarith

/-- **Sharpness of Corollary 2.2(iv)** ($N = 4$, eq. (2.1) radial liminf convention). -/
theorem sharpness_cor_2_2_N4 {M μ lam : ℝ} (hM : 0 < M)
    (hM_upper : M < 1 / (2 * (Real.log 4 - 1))) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusPMN4 m M μ lam
    refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 4 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPMFst M) extremalPMSnd) <
        refinedBohrRogosinskiSum (extremalPMFst M) extremalPMSnd μ lam m 4 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusPMN4_spec hm hM hM_upper hμ hlam
  have hroot' : phiPM 4 m M μ lam 1 R = 0 := by
    rw [← phiPMN4_eq_phiPM]; exact hroot
  have hdist := boundaryDistAtZero_extremalPM hM hM_upper
  have hdiv : (4 - 1) / 2 = 1 := by decide
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPM_of_three_le hM (by omega : 3 ≤ 4) μ lam
      hR.1.le hR.2, hdiv, hroot', zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPM (by omega : 2 ≤ 4) hm hM hμ hlam 1) hR hroot').2 r hr
    rw [refinedBohrRogosinskiSum_extremalPM_of_three_le hM (by omega : 3 ≤ 4) μ lam
      (hR.1.trans hr.1).le hr.2, hdiv, hdist]
    linarith

end CorollaryPM

end Papers.arxiv_2212_05710
