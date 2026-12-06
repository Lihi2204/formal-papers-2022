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

public import Papers.arxiv_2212_05710.ClassPAlpha

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Extremal Mapping and Sharpness for $\mathcal{P}^0_{\mathcal{H}}(\alpha)$

This module formalizes the extremal mapping
$$f_\alpha(z) = h_\alpha(z) + \overline{g_\alpha(z)}, \qquad
  h_\alpha(z) = z + 2(1 - \alpha)(-z - \log(1 - z)), \quad g_\alpha(z) = 0$$
for Theorem 2.1 of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`), proving membership $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$,
exact Maclaurin coefficients, exact boundary distance
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D}))$, and sharpness of the Bohr–Rogosinski radius
$R^{m, N, t}_{1, \mu, \lambda}(\alpha)$.
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology
open scoped BigOperators Nat

section ExtremalPAlpha

/-- Analytic component $h_\alpha(z) = z + 2(1 - \alpha)(-z - \log(1 - z))$ of the extremal
mapping $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$. -/
@[expose] noncomputable def extremalPAlphaFst (α : ℝ) (z : ℂ) : ℂ :=
  z + 2 * (1 - α) * (-z - Complex.log (1 - z))

/-- Co-analytic component $g_\alpha(z) = 0$ of the extremal mapping
$f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$. -/
@[expose] def extremalPAlphaSnd : ℂ → ℂ := fun _ ↦ 0

/-- For `z ∈ Metric.ball (0 : ℂ) 1`, `1 - z` lies in `Complex.slitPlane`. -/
lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Complex derivative of `extremalPAlphaFst α` on `Metric.ball (0 : ℂ) 1`:
`deriv (extremalPAlphaFst α) z = α + (1 - α) * cayleyCaratheodoryKernel z`. -/
lemma deriv_extremalPAlphaFst (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalPAlphaFst α) z =
      (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel z := by
  have hslit := one_sub_mem_slitPlane_of_mem_ball hz
  have h1z_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((-1) / (1 - z)) z :=
    ((Complex.hasDerivAt_log hslit).comp z hd_sub).congr_deriv (by ring)
  have hd_tot : HasDerivAt (extremalPAlphaFst α)
      (1 + 2 * ((1 - α : ℝ) : ℂ) * (-1 - (-1) / (1 - z))) z := by
    unfold extremalPAlphaFst
    push_cast
    exact (hasDerivAt_id z).add (((hasDerivAt_id z).neg.sub hd_log).const_mul _)
  rw [hd_tot.deriv, cayleyCaratheodoryKernel_apply]
  push_cast
  field_simp [h1z_ne]
  ring

/-- The extremal function $f_\alpha = h_\alpha + \overline{g_\alpha}$ belongs to
$\mathcal{P}^0_{\mathcal{H}}(\alpha)$ for all $\alpha < 1$. -/
theorem isCloseToConvexPAlpha_extremalPAlpha {α : ℝ} (hα1 : α < 1) :
    IsCloseToConvexPAlpha α (extremalPAlphaFst α) extremalPAlphaSnd := by
  have hdiff : DifferentiableOn ℂ (extremalPAlphaFst α) (ball (0 : ℂ) 1) := by
    intro z hz
    have hslit := one_sub_mem_slitPlane_of_mem_ball hz
    unfold extremalPAlphaFst
    exact (differentiableAt_id.add (differentiableAt_const _ |>.mul
      (differentiableAt_id.neg.sub
        ((Complex.differentiableAt_log hslit).comp z
          (differentiableAt_id.const_sub 1))))).differentiableWithinAt
  have h0 : extremalPAlphaFst α 0 = 0 := by simp [extremalPAlphaFst]
  have hd0 : deriv (extremalPAlphaFst α) 0 = 1 := by
    rw [deriv_extremalPAlphaFst α (mem_ball_self zero_lt_one), cayleyCaratheodoryKernel_zero]
    push_cast
    ring
  have hg0 : ∀ z : ℂ, deriv extremalPAlphaSnd z = 0 := fun z ↦ by
    change deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0
    simp
  refine ⟨⟨⟨hdiff, differentiableOn_const 0, h0, hd0, rfl⟩, hg0 0⟩, ?_⟩
  intro z hz
  rw [deriv_extremalPAlphaFst α hz, hg0 z, norm_zero, sub_zero]
  have hcar_pos := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- Maclaurin coefficients of `extremalPAlphaFst α` for `n ≥ 2`:
`taylorCoeffZero (extremalPAlphaFst α) n = 2(1 - α) / n`. -/
theorem taylorCoeffZero_extremalPAlphaFst_of_two_le (α : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (extremalPAlphaFst α) n = ((2 * (1 - α) / (n : ℝ) : ℝ) : ℂ) := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hderiv_eq : EqOn (deriv (extremalPAlphaFst α))
      (fun z : ℂ ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel z)
      (ball (0 : ℂ) 1) :=
    fun z hz ↦ deriv_extremalPAlphaFst α hz
  have hit_eq : iteratedDeriv (n - 1) (deriv (extremalPAlphaFst α)) 0 =
      iteratedDeriv (n - 1)
        (fun z : ℂ ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel z) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq (n - 1)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hderiv_eq)
  have hcay_an : AnalyticAt ℂ cayleyCaratheodoryKernel 0 :=
    (isCaratheodoryOnDisc_iff.mp isCaratheodoryOnDisc_cayleyCaratheodoryKernel).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hfact : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hit_cay : iteratedDeriv (n - 1)
      (fun z : ℂ ↦ (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel z) 0 /
      ((n - 1).factorial : ℂ) = ((1 - α : ℝ) : ℂ) * 2 := by
    have hadd_it := iteratedDeriv_add (n := n - 1) (x := (0 : ℂ))
      (analyticAt_const (v := (α : ℂ))).contDiffAt
      ((analyticAt_const (v := ((1 - α : ℝ) : ℂ))).mul hcay_an).contDiffAt
    change iteratedDeriv (n - 1)
      ((fun _ : ℂ ↦ (α : ℂ)) + (fun _ : ℂ ↦ ((1 - α : ℝ) : ℂ)) * cayleyCaratheodoryKernel) 0 /
      ((n - 1).factorial : ℂ) = _
    rw [hadd_it]
    change (iteratedDeriv (n - 1) (fun _ : ℂ ↦ (α : ℂ)) 0 +
      iteratedDeriv (n - 1) (fun x : ℂ ↦ ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel x) 0) /
      ((n - 1).factorial : ℂ) = _
    rw [iteratedDeriv_const_mul_field ((1 - α : ℝ) : ℂ) cayleyCaratheodoryKernel,
      add_div, mul_div_assoc, iteratedDeriv_cayleyCaratheodoryKernel_zero hm1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm1
    rw [show n - 1 = k + 1 by omega, iteratedDeriv_succ']
    simp
  have htc_deriv : taylorCoeffZero (deriv (extremalPAlphaFst α)) (n - 1) =
      ((1 - α : ℝ) : ℂ) * 2 := by
    rw [taylorCoeffZero_def, hit_eq, hit_cay]
  rw [taylorCoeffZero_deriv] at htc_deriv
  have hn_succ : n - 1 + 1 = n := by omega
  rw [hn_succ] at htc_deriv
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  calc taylorCoeffZero (extremalPAlphaFst α) n
      = ((n : ℂ) * taylorCoeffZero (extremalPAlphaFst α) n) / (n : ℂ) := by
          field_simp [hn_ne]
    _ = (((1 - α : ℝ) : ℂ) * 2) / (n : ℂ) := by rw [htc_deriv]
    _ = 2 * (1 - (α : ℂ)) / (n : ℂ) := by push_cast; ring

/-- Nonnegativity of `r + 2(1 - α)(log(1 + r) - r)` for `0 ≤ α < 1` and `r ∈ [0, 1]`. -/
lemma radial_lower_PAlpha_nonneg {α r : ℝ} (hα0 : 0 ≤ α) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ r + 2 * (1 - α) * (Real.log (1 + r) - r) := by
  have hlog_le : Real.log (1 + r) - r ≤ 0 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)
    linarith
  have hbase : 0 ≤ 2 * Real.log (1 + r) - r := by
    let phi : ℝ → ℝ := fun x ↦ 2 * Real.log (1 + x) - x
    have hcont : ContinuousOn phi (Icc 0 1) := by
      refine (continuousOn_const.mul (Real.continuousOn_log.comp (by fun_prop)
        fun x hx ↦ ne_of_gt (by linarith [hx.1]))).sub continuousOn_id
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt phi ((1 - x) / (1 + x)) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      refine (((Real.hasDerivAt_log h1x.ne').comp x hlin).const_mul 2 |>.sub
        (hasDerivAt_id x)).congr_deriv ?_
      field_simp [h1x.ne']
      ring
    have hmono : MonotoneOn phi (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
        (fun x hx ↦
          (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ ?_)
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      exact div_nonneg (by linarith [hx.2]) (by linarith [hx.1])
    have h0 : phi 0 = 0 := by simp [phi]
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hr0, hr1⟩ hr0
    dsimp only [phi] at hle
    linarith
  nlinarith

/-- Exact boundary distance `d(f_α(0), ∂f_α(𝔻)) = 1 + 2(1 - α)(log 2 - 1)` for `0 ≤ α < 1`. -/
theorem boundaryDistAtZero_extremalPAlpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) =
      1 + 2 * (1 - α) * (Real.log 2 - 1) := by
  have hf := isCloseToConvexPAlpha_extremalPAlpha hα1
  refine boundaryDistAtZero_eq_of_sphere_inf_eq
    (L_fn := fun r ↦ r + 2 * (1 - α) * (Real.log (1 + r) - r))
    (fun r hr ↦ ?_) (tendsto_radial_lower_PAlpha α)
  refine le_antisymm ?_ ?_
  · have hneg_mem : (-(r : ℂ)) ∈ sphere (0 : ℂ) r := by
      simp [Real.norm_of_nonneg hr.1.le]
    have hbdd : BddBelow
        ((fun z : ℂ ↦ ‖harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd z -
          harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd 0‖) '' sphere (0 : ℂ) r) := by
      refine ⟨0, fun _ hmem ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := hmem
      exact norm_nonneg _
    have hle := csInf_le hbdd ⟨-(r : ℂ), hneg_mem, rfl⟩
    dsimp only at hle
    have hval : harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd (-(r : ℂ)) -
        harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd 0 =
        -(((r + 2 * (1 - α) * (Real.log (1 + r) - r) : ℝ) : ℂ)) := by
      simp only [harmonicMap_apply, extremalPAlphaFst, extremalPAlphaSnd, map_zero, add_zero,
        sub_zero, Complex.log_one]
      have hlog : Complex.log (1 - -(r : ℂ)) = (Real.log (1 + r) : ℂ) := by
        rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_log (by linarith [hr.1])]
      rw [hlog]
      push_cast
      ring
    have hnonneg : 0 ≤ r + 2 * (1 - α) * (Real.log (1 + r) - r) :=
      radial_lower_PAlpha_nonneg hα0 hr.1.le hr.2.le
    rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hle
    exact hle
  · have hne : ((fun z : ℂ ↦ ‖harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd z -
        harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd 0‖) '' sphere (0 : ℂ) r).Nonempty := by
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

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f_α` at `z = (r : ℂ)` for `3 ≤ N`
and `r ∈ [0, 1)`. -/
theorem refinedBohrRogosinskiSum_extremalPAlpha_of_three_le
    {α : ℝ} (hα1 : α < 1) {m N : ℕ} (hN : 3 ≤ N) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m N (r : ℂ) r =
      phiPAlpha N m α μ lam ((N - 1) / 2) r + (1 + 2 * (1 - α) * (Real.log 2 - 1)) := by
  set t : ℕ := (N - 1) / 2
  have ht1 : 1 ≤ t := by omega
  have ht_ne : t ≠ 0 := by omega
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hf := isCloseToConvexPAlpha_extremalPAlpha hα1
  have hfz : ‖harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd (r : ℂ)‖ =
      upperBoundPAlpha α r := by
    have hnonneg : 0 ≤ upperBoundPAlpha α r := by
      rw [upperBoundPAlpha_eq_tsum hr0 hr1]
      exact add_nonneg hr0 (tsum_nonneg fun _ ↦ by positivity)
    have hval : harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd (r : ℂ) =
        ((upperBoundPAlpha α r : ℝ) : ℂ) := by
      simp only [harmonicMap_apply, extremalPAlphaFst, extremalPAlphaSnd, upperBoundPAlpha_def,
        map_zero, add_zero]
      have hlog : Complex.log (1 - (r : ℂ)) = (Real.log (1 - r) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith)]
      rw [hlog]
      push_cast
      ring
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcoeff_norm : ∀ n : ℕ, 2 ≤ n →
      ‖taylorCoeffZero (extremalPAlphaFst α) n‖ + ‖taylorCoeffZero extremalPAlphaSnd n‖ =
        2 * (1 - α) / (n : ℝ) := by
    intro n hn
    have hg0 : taylorCoeffZero extremalPAlphaSnd n = 0 := by
      unfold extremalPAlphaSnd
      simp [taylorCoeffZero_def]
    rw [taylorCoeffZero_extremalPAlphaFst_of_two_le α hn, hg0, norm_zero, add_zero,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htail1 :
      (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + N)‖ +
        ‖taylorCoeffZero extremalPAlphaSnd (k + N)‖) * r ^ (k + N)) =
      -2 * (1 - α) * (Real.log (1 - r) + ∑ n ∈ Finset.Icc 1 (N - 1), r ^ n / (n : ℝ)) := by
    rw [tailPAlpha_eq_tsum (by omega : 1 ≤ N) hr0 hr1]
    congr 1; ext k
    rw [hcoeff_norm (k + N) (by omega)]
    push_cast
    ring
  have hfin_sq :
      (∑ n ∈ Finset.Icc 1 t,
        (‖taylorCoeffZero (extremalPAlphaFst α) n‖ + ‖taylorCoeffZero extremalPAlphaSnd n‖) ^ 2) =
      1 + 4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2 := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
      (fun n ↦ (‖taylorCoeffZero (extremalPAlphaFst α) n‖ +
        ‖taylorCoeffZero extremalPAlphaSnd n‖) ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩)
    have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase] at hsplit
    have hn1 : (‖taylorCoeffZero (extremalPAlphaFst α) 1‖ +
        ‖taylorCoeffZero extremalPAlphaSnd 1‖) ^ 2 = 1 := by
      simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
    have hrest : ∑ n ∈ Finset.Icc 2 t,
        (‖taylorCoeffZero (extremalPAlphaFst α) n‖ +
          ‖taylorCoeffZero extremalPAlphaSnd n‖) ^ 2 =
        4 * (1 - α) ^ 2 * ∑ n ∈ Finset.Icc 2 t, 1 / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hcoeff_norm n (Finset.mem_Icc.mp hn).1]
      ring
    linarith
  have hlam_sum :
      (∑' k : ℕ, (‖taylorCoeffZero (extremalPAlphaFst α) (k + t + 1)‖ +
        ‖taylorCoeffZero extremalPAlphaSnd (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) =
      4 * (1 - α) ^ 2 * ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2 := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [hcoeff_norm (k + t + 1) (by omega)]
    push_cast
    rw [div_pow]
    ring
  have hneg := neg_HAlpha_eq_tsum (α := α) hr0 hr1 t
  rw [refinedBohrRogosinskiSum_def, phiPAlpha_def, correctedGAlpha_def]
  dsimp only
  rw [show (N - 1) / 2 = t from rfl, hfz, htail1, hfin_sq, hlam_sum]
  simp only [ht_ne, ↓reduceIte]
  have hlam_eq : lam * (1 + r / (1 - r)) *
      (4 * (1 - α) ^ 2 * ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) =
      -lam * HAlpha α t r := by
    calc lam * (1 + r / (1 - r)) *
          (4 * (1 - α) ^ 2 * ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2)
        = lam * (4 * (1 - α) ^ 2 * (1 + r / (1 - r)) *
          ∑' k : ℕ, r ^ (2 * (k + t + 1)) / ((k : ℝ) + (t : ℝ) + 1) ^ 2) := by ring
      _ = lam * (-HAlpha α t r) := by rw [← hneg]
      _ = -lam * HAlpha α t r := by ring
  rw [hlam_eq]
  ring

/-- **Sharpness of Theorem 2.1**: For $0 \le \alpha < 1$, $\mu, \lambda \ge 0$, $1 \le m$, and
$5 \le N$, the extremal mapping $f_\alpha \in \mathcal{P}^0_{\mathcal{H}}(\alpha)$ attains equality
at $r = R^{m, N, t}_{1, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f_\alpha(0), \partial f_\alpha(\mathbb{D}))$ for every
$r \in (R^{m, N, t}_{1, \mu, \lambda}(\alpha), 1)$. -/
theorem sharpness_refinedBohrRogosinskiSum_PAlpha
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 5 ≤ N) :
    let R := bohrRadiusPAlpha N m α μ lam ((N - 1) / 2)
    refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m N (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalPAlphaFst α) extremalPAlphaSnd) <
        refinedBohrRogosinskiSum (extremalPAlphaFst α) extremalPAlphaSnd μ lam m N (r : ℂ) r := by
  intro R
  set t : ℕ := (N - 1) / 2
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusPAlpha_spec (by omega : 1 ≤ N) hm hα0 hα1 hμ hlam t
  have hdist := boundaryDistAtZero_extremalPAlpha hα0 hα1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalPAlpha_of_three_le hα1 (by omega : 3 ≤ N) μ lam
      hR_Ioo.1.le hR_Ioo.2, hR_eq, zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiPAlpha (by omega : 1 ≤ N) hm hα1 hμ hlam t) hR_Ioo hR_eq).2 r hr
    rw [refinedBohrRogosinskiSum_extremalPAlpha_of_three_le hα1 (by omega : 3 ≤ N) μ lam
      (hR_Ioo.1.trans hr.1).le hr.2, hdist]
    linarith

end ExtremalPAlpha

end Papers.arxiv_2212_05710
