module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiumin Ren, Wei Zhang, "Averages of
   exponential twists of the von Mangoldt function", arXiv:2203.12168,
   https://arxiv.org/abs/2203.12168, DOI: https://doi.org/10.1017/S0004972722000430. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Integral Estimates for Exponential Twists of the von Mangoldt Function

This module formalizes Section 2's oscillatory integral tools from Ren and Zhang
(`arXiv:2203.12168`), all proved under standard Lean axioms on `CircleMethod.stdExp`
($e(z) = e^{2\pi i z}$):

- **Lemma 2.1**: first- and second-derivative Van der Corput estimates for
  monotone real weights `G` bounded by `M` (`|G u| ≤ M`) without assuming `C^1` regularity of
  `F` or sign-definiteness of `G`, using Darboux's intermediate value property for derivatives to
  upgrade monotone `F'` to continuity and lifting via
  `MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn`. We establish both the
  stationary-point-permitting second-derivative bound (`norm_integral_mul_stdExp_le_of_deriv2_ge`)
  and the literal-text corollary assuming monotonicity of `1 / F'`
  (`norm_integral_mul_stdExp_le_of_deriv2_ge_of_inv_monotoneOn`).
- **Eq. (2.2)**: change of variables $v = u^\theta$ and the main-term
  oscillatory integral bound for $\int_x^{2x} e(k \alpha u^\theta)\,du$.
- **Zero-mode phase, change of variables, and Eq. (2.3)**: definition of
  $f(v) = k \alpha v + \frac{\gamma}{2\pi\theta} \log v$, exact substitution formula for
  $\int_x^{2x} u^{\rho - 1} e(k \alpha u^\theta)\,du$, and the trivial bound $\le 2 x^{\beta}$.
- **Piecewise zero-mode oscillatory bounds** (`main.tex:200-206`): uniform low-ordinate
  ($|\gamma| \le 4(1 + \theta \pi k |\alpha| (2x)^\theta)$) and high-ordinate
  ($4(1 + \theta \pi k |\alpha| (2x)^\theta) \le |\gamma|$) estimates on the dyadic zero-mode
  integral.

## Main declarations

- `Papers.arxiv_2203_12168.norm_integral_mul_stdExp_le_of_deriv_ge`: Lemma 2.1(1)
  ($\|\int_a^b G(u) e(F(u))\,du\| \le M / m$).
- `Papers.arxiv_2203_12168.norm_integral_mul_stdExp_le_of_deriv2_ge`,
  `Papers.arxiv_2203_12168.norm_integral_mul_stdExp_le_of_deriv2_ge_of_inv_monotoneOn`:
  Lemma 2.1(2) ($\|\int_a^b G(u) e(F(u))\,du\| \le 8 M / \sqrt{r}$), both without and with the
  monotonicity hypothesis on $1/F'$.
- `Papers.arxiv_2203_12168.integral_stdExp_rpow_eq`,
  `Papers.arxiv_2203_12168.norm_integral_stdExp_rpow_le`: Eq. (2.2) substitution and bound.
- `Papers.arxiv_2203_12168.zeroModePhase`, `Papers.arxiv_2203_12168.zeroModePhase_def`,
  `Papers.arxiv_2203_12168.integral_cpow_sub_one_mul_stdExp_eq`,
  `Papers.arxiv_2203_12168.norm_integral_cpow_sub_one_mul_stdExp_le_triv`: zero-mode phase,
  change of variables, and Eq. (2.3) trivial bound.
- `Papers.arxiv_2203_12168.exists_norm_zeroMode_integral_le_low`,
  `Papers.arxiv_2203_12168.exists_norm_zeroMode_integral_le_high`: piecewise zero-mode
  oscillatory bounds (`main.tex:200-206`).

## Source correspondence

- `main.tex` (lines 142--154, Lemma 2.1):
  `norm_integral_mul_stdExp_le_of_deriv_ge`, `norm_integral_mul_stdExp_le_of_deriv2_ge`,
  `norm_integral_mul_stdExp_le_of_deriv2_ge_of_inv_monotoneOn`.
- `main.tex` (lines 176--179, Eq. (2.2)):
  `integral_stdExp_rpow_eq`, `norm_integral_stdExp_rpow_le`.
- `main.tex` (lines 180--192, zero-mode substitution & Eq. (2.3)):
  `zeroModePhase`, `integral_cpow_sub_one_mul_stdExp_eq`,
  `norm_integral_cpow_sub_one_mul_stdExp_le_triv`.
- `main.tex` (lines 193--206, piecewise zero-mode bounds):
  `exists_norm_zeroMode_integral_le_low`, `exists_norm_zeroMode_integral_le_high`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12168

open CircleMethod MeasureTheory

/-! ### Private analytic helpers: monotonicity, Darboux continuity, and amplitude lifting -/

private lemma stdExp_eq_exp_I_mul_two_pi (t : ℝ) :
    stdExp t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
  rw [stdExp_def]
  push_cast
  ring_nf

private lemma monotoneOn_or_antitoneOn_inv_of_const_sign {f : ℝ → ℝ} {s : Set ℝ}
    (hsign : (∀ u ∈ s, 0 < f u) ∨ (∀ u ∈ s, f u < 0))
    (hmono : MonotoneOn f s ∨ AntitoneOn f s) :
    MonotoneOn (fun u ↦ 1 / f u) s ∨ AntitoneOn (fun u ↦ 1 / f u) s := by
  rcases hmono with hinc | hdec
  · right
    intro x hx y hy hxy
    rcases hsign with hpos | hneg
    · exact one_div_le_one_div_of_le (hpos x hx) (hinc hx hy hxy)
    · have h1 : 1 / (-f x) ≤ 1 / (-f y) :=
        one_div_le_one_div_of_le (neg_pos.mpr (hneg y hy)) (neg_le_neg (hinc hx hy hxy))
      simpa only [div_neg, neg_le_neg_iff] using h1
  · left
    intro x hx y hy hxy
    rcases hsign with hpos | hneg
    · exact one_div_le_one_div_of_le (hpos y hy) (hdec hx hy hxy)
    · have h1 : 1 / (-f y) ≤ 1 / (-f x) :=
        one_div_le_one_div_of_le (neg_pos.mpr (hneg x hx)) (neg_le_neg (hdec hx hy hxy))
      simpa only [div_neg, neg_le_neg_iff] using h1

private lemma continuousOn_deriv_of_monotoneOn {F F' : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hmono : MonotoneOn F' (Set.Icc a b)) :
    ContinuousOn F' (Set.Icc a b) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hright : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ y ∈ Set.Icc a b, x ≤ y → y - x < δ₁ →
      F' y - F' x < ε := by
    by_cases htop : F' b < F' x + ε
    · refine ⟨1, zero_lt_one, fun y hy _ _ ↦ ?_⟩
      have h1 : F' y ≤ F' b := hmono hy ⟨hx.1.trans hx.2, le_rfl⟩ hy.2
      linarith
    · have htop' : F' x + ε ≤ F' b := not_lt.mp htop
      have hderiv : ∀ u ∈ Set.Icc x b, HasDerivWithinAt F (F' u) (Set.Icc x b) u :=
        fun u hu ↦ (hF u ⟨hx.1.trans hu.1, hu.2⟩).hasDerivWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hx.2 hderiv
        (m := F' x + ε / 2) (by linarith) (by linarith)
      refine ⟨c - x, sub_pos.mpr hc_mem.1, fun y hy _ hlt ↦ ?_⟩
      have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le⟩
      have h1 : F' y ≤ F' c := hmono hy hc_Icc (by linarith)
      linarith
  have hleft : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ y ∈ Set.Icc a b, y ≤ x → x - y < δ₂ →
      F' x - F' y < ε := by
    by_cases hbot : F' x - ε < F' a
    · refine ⟨1, zero_lt_one, fun y hy _ _ ↦ ?_⟩
      have h1 : F' a ≤ F' y := hmono ⟨le_rfl, hx.1.trans hx.2⟩ hy hy.1
      linarith
    · have hbot' : F' a ≤ F' x - ε := not_lt.mp hbot
      have hderiv : ∀ u ∈ Set.Icc a x, HasDerivWithinAt F (F' u) (Set.Icc a x) u :=
        fun u hu ↦ (hF u ⟨hu.1, hu.2.trans hx.2⟩).hasDerivWithinAt
      obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hx.1 hderiv
        (m := F' x - ε / 2) (by linarith) (by linarith)
      refine ⟨x - d, sub_pos.mpr hd_mem.2, fun y hy _ hlt ↦ ?_⟩
      have hd_Icc : d ∈ Set.Icc a b := ⟨hd_mem.1.le, hd_mem.2.le.trans hx.2⟩
      have h1 : F' d ≤ F' y := hmono hd_Icc hy (by linarith)
      linarith
  obtain ⟨δ₁, hδ₁, hr⟩ := hright
  obtain ⟨δ₂, hδ₂, hl⟩ := hleft
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono hx hy hxy))]
    exact hr y hy hxy (hdist.trans_le (min_le_left _ _))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hy hx hyx))]
    exact hl y hy hyx (hdist.trans_le (min_le_right _ _))

private lemma continuousOn_deriv_of_monotoneOn_or_antitoneOn {F F' : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hmono : MonotoneOn F' (Set.Icc a b) ∨ AntitoneOn F' (Set.Icc a b)) :
    ContinuousOn F' (Set.Icc a b) := by
  rcases hmono with hinc | hdec
  · exact continuousOn_deriv_of_monotoneOn hF hinc
  · have hneg := continuousOn_deriv_of_monotoneOn (F := fun u ↦ -F u) (F' := fun u ↦ -F' u)
      (fun u hu ↦ (hF u hu).neg) hdec.neg
    have hfun : F' = fun u ↦ -(-F' u) := funext fun u ↦ (neg_neg _).symm
    rw [hfun]
    exact hneg.neg

private lemma intervalIntegrable_of_monotoneOn_mul_exp_I {g G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    IntervalIntegrable (fun u ↦ (G u : ℂ) * Complex.exp (Complex.I * (g u : ℂ))) volume a b := by
  have hG_int : IntervalIntegrable G volume a b := by
    rcases hG_mono with hinc | hdec
    · exact (Set.uIcc_of_le hab ▸ hinc).intervalIntegrable
    · exact (Set.uIcc_of_le hab ▸ hdec).intervalIntegrable
  have hexp_cont : ContinuousOn (fun u ↦ Complex.exp (Complex.I * (g u : ℂ))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg))
  simpa only [Complex.real_smul] using hG_int.smul_continuousOn hexp_cont

private lemma norm_integral_mul_exp_I_le_of_bound_monotoneOn_abs
    {g G : ℝ → ℝ} {a b B M : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hg : ContinuousOn g (Set.Icc a b))
    (hleft : ∀ x ∈ Set.Icc a b, ‖∫ t in a..x, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ B)
    (hright : ∀ x ∈ Set.Icc a b, ‖∫ t in x..b, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ B)
    (hG_le : ∀ x ∈ Set.Icc a b, |G x| ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖ ≤ 3 * B * M := by
  have hM : 0 ≤ M := (abs_nonneg (G a)).trans (hG_le a ⟨le_rfl, hab⟩)
  let G₁ : ℝ → ℝ := fun x ↦ G x + M
  have hG₁_mono : MonotoneOn G₁ (Set.Icc a b) ∨ AntitoneOn G₁ (Set.Icc a b) :=
    hG_mono.imp (fun h x hx y hy hxy ↦ by dsimp only [G₁]; linarith [h hx hy hxy])
      (fun h x hx y hy hxy ↦ by dsimp only [G₁]; linarith [h hx hy hxy])
  have hG₁_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G₁ x := fun x hx ↦ by
    have := (abs_le.mp (hG_le x hx)).1
    dsimp only [G₁]; linarith
  have hG₁_le : ∀ x ∈ Set.Icc a b, G₁ x ≤ 2 * M := fun x hx ↦ by
    have := (abs_le.mp (hG_le x hx)).2
    dsimp only [G₁]; linarith
  have hsplit : (∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) =
      (∫ x in a..b, (G₁ x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) -
      (∫ x in a..b, (M : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) := by
    have h1 := intervalIntegrable_of_monotoneOn_mul_exp_I hab hg hG₁_mono
    have hexp : ContinuousOn (fun x ↦ Complex.exp (Complex.I * (g x : ℂ))) (Set.Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg))
    have h2 : IntervalIntegrable
        (fun x ↦ (M : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) volume a b :=
      (continuousOn_const.mul hexp).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [G₁, Complex.ofReal_add]
    ring
  have hbd1 : ‖∫ x in a..b, (G₁ x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖ ≤ B * (2 * M) :=
    norm_integral_mul_exp_I_le_of_bound_monotoneOn hab hB (by linarith) hg hleft hright
      hG₁_nn hG₁_le hG₁_mono
  have hbd2 : ‖∫ x in a..b, (M : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖ ≤ B * M := by
    rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hM, mul_comm]
    exact mul_le_mul_of_nonneg_right (hleft b ⟨hab, le_rfl⟩) hM
  rw [hsplit]
  calc ‖(∫ x in a..b, (G₁ x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))) -
          ∫ x in a..b, (M : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖
      ≤ ‖∫ x in a..b, (G₁ x : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖ +
        ‖∫ x in a..b, (M : ℂ) * Complex.exp (Complex.I * (g x : ℂ))‖ := norm_sub_le _ _
    _ ≤ B * (2 * M) + B * M := add_le_add hbd1 hbd2
    _ = 3 * B * M := by ring

/-! ### Lemma 2.1: First- and second-derivative oscillatory integral bounds -/

/-- **Lemma 2.1(1)** (`main.tex:146-149`): if $F$ is differentiable on $[a, b]$
with monotone or antitone $1/F'$ and either $F' \ge m > 0$ or $F' \le -m < 0$, and $G$ is
monotone or antitone on $[a, b]$ with $|G(u)| \le M$, then
$\|\int_a^b G(u)\,e(F(u))\,du\| \le M / m$. Proved under standard Lean axioms without assuming
continuity of $F'$. -/
theorem norm_integral_mul_stdExp_le_of_deriv_ge
    {F F' G : ℝ → ℝ} {a b M m : ℝ} (hab : a ≤ b)
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hinv_mono : MonotoneOn (fun u ↦ 1 / F' u) (Set.Icc a b) ∨
      AntitoneOn (fun u ↦ 1 / F' u) (Set.Icc a b))
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b))
    (hG_le : ∀ u ∈ Set.Icc a b, |G u| ≤ M)
    (hm : 0 < m)
    (hF'_ge : (∀ u ∈ Set.Icc a b, m ≤ F' u) ∨ (∀ u ∈ Set.Icc a b, F' u ≤ -m)) :
    ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖ ≤ M / m := by
  have hM : 0 ≤ M := (abs_nonneg (G a)).trans (hG_le a ⟨le_rfl, hab⟩)
  have hF'_sign : (∀ u ∈ Set.Icc a b, 0 < F' u) ∨ (∀ u ∈ Set.Icc a b, F' u < 0) :=
    hF'_ge.imp (fun h u hu ↦ hm.trans_le (h u hu))
      (fun h u hu ↦ (h u hu).trans_lt (neg_lt_zero.mpr hm))
  have hinv_sign : (∀ u ∈ Set.Icc a b, 0 < 1 / F' u) ∨ (∀ u ∈ Set.Icc a b, 1 / F' u < 0) :=
    hF'_sign.imp (fun h u hu ↦ one_div_pos.mpr (h u hu))
      (fun h u hu ↦ one_div_neg.mpr (h u hu))
  have hF'_mono : MonotoneOn F' (Set.Icc a b) ∨ AntitoneOn F' (Set.Icc a b) := by
    have h := monotoneOn_or_antitoneOn_inv_of_const_sign hinv_sign hinv_mono
    simpa only [one_div_one_div] using h
  have hF'_cont : ContinuousOn F' (Set.Icc a b) :=
    continuousOn_deriv_of_monotoneOn_or_antitoneOn hF hF'_mono
  let g : ℝ → ℝ := fun u ↦ 2 * Real.pi * F u
  let g' : ℝ → ℝ := fun u ↦ 2 * Real.pi * F' u
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u :=
    fun u hu ↦ (hF u hu).const_mul (2 * Real.pi)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := continuousOn_const.mul hF'_cont
  have hg'_mono : MonotoneOn g' (Set.Icc a b) ∨ AntitoneOn g' (Set.Icc a b) :=
    hF'_mono.imp (fun h x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h hx hy hxy) h2pi.le)
      (fun h x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h hx hy hxy) h2pi.le)
  have hg'_abs : ∀ u ∈ Set.Icc a b, 2 * Real.pi * m ≤ |g' u| := fun u hu ↦ by
    dsimp only [g']
    rw [abs_mul, abs_of_pos h2pi]
    refine mul_le_mul_of_nonneg_left ?_ h2pi.le
    rcases hF'_ge with hpos | hneg
    · exact (hpos u hu).trans (le_abs_self _)
    · exact le_abs'.mpr (Or.inl (hneg u hu))
  have hsub_bd : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ‖∫ t in u..v, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ 1 / (Real.pi * m) := by
    intro u v hau huv hvb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have hne : ∀ t ∈ Set.Icc u v, g' t ≠ 0 := fun t ht h0 ↦ by
      have hbd := hg'_abs t (hsub ht)
      rw [h0, abs_zero] at hbd
      have : 0 < 2 * Real.pi * m := mul_pos h2pi hm
      linarith
    have hsharp := norm_integral_exp_I_le_of_monotoneOn_deriv_sharp huv
      (fun t ht ↦ hg t (hsub ht)) (hg'_cont.mono hsub)
      (hg'_mono.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub)) hne
    refine hsharp.trans ?_
    have h2pm : 0 < 2 * Real.pi * m := mul_pos h2pi hm
    have hmax : max |g' u|⁻¹ |g' v|⁻¹ ≤ (2 * Real.pi * m)⁻¹ :=
      max_le (inv_anti₀ h2pm (hg'_abs u (hsub ⟨le_rfl, huv⟩)))
        (inv_anti₀ h2pm (hg'_abs v (hsub ⟨huv, le_rfl⟩)))
    have hmul : 2 * max |g' u|⁻¹ |g' v|⁻¹ ≤ 2 * (2 * Real.pi * m)⁻¹ :=
      mul_le_mul_of_nonneg_left hmax zero_le_two
    refine hmul.trans_eq ?_
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp [hpi_ne, hm_ne]
  have hrewrite : (∫ u in a..b, (G u : ℂ) * stdExp (F u)) =
      ∫ u in a..b, (G u : ℂ) * Complex.exp (Complex.I * (g u : ℂ)) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [stdExp_eq_exp_I_mul_two_pi]
  rw [hrewrite]
  have hlift := norm_integral_mul_exp_I_le_of_bound_monotoneOn_abs hab (by positivity) hg_cont
    (fun x hx ↦ hsub_bd le_rfl hx.1 hx.2) (fun x hx ↦ hsub_bd hx.1 hx.2 le_rfl) hG_le hG_mono
  refine hlift.trans ?_
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcoeff : 3 * (1 / (Real.pi * m)) ≤ 1 / m := by
    rw [show 3 * (1 / (Real.pi * m)) = 3 / (Real.pi * m) by ring,
      div_le_div_iff₀ (mul_pos Real.pi_pos hm) hm]
    nlinarith
  calc 3 * (1 / (Real.pi * m)) * M ≤ (1 / m) * M := mul_le_mul_of_nonneg_right hcoeff hM
    _ = M / m := by ring

/-- **Lemma 2.1(2)** (`main.tex:150-153`, generalized without assuming
monotonicity of $1/F'$ so interior stationary points are permitted): if $F$ is twice
differentiable on $[a, b]$ with $F'' \ge r > 0$ or $F'' \le -r < 0$, and $G$ is monotone or
antitone on $[a, b]$ with $|G(u)| \le M$, then
$\|\int_a^b G(u)\,e(F(u))\,du\| \le 8 M / \sqrt{r}$. Proved under standard Lean axioms. -/
theorem norm_integral_mul_stdExp_le_of_deriv2_ge
    {F F' F'' G : ℝ → ℝ} {a b M r : ℝ} (hab : a ≤ b)
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hF' : ∀ u ∈ Set.Icc a b, HasDerivAt F' (F'' u) u)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b))
    (hG_le : ∀ u ∈ Set.Icc a b, |G u| ≤ M)
    (hr : 0 < r)
    (hF''_ge : (∀ u ∈ Set.Icc a b, r ≤ F'' u) ∨ (∀ u ∈ Set.Icc a b, F'' u ≤ -r)) :
    ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖ ≤ 8 * M / Real.sqrt r := by
  have hM : 0 ≤ M := (abs_nonneg (G a)).trans (hG_le a ⟨le_rfl, hab⟩)
  let g : ℝ → ℝ := fun u ↦ 2 * Real.pi * F u
  let g' : ℝ → ℝ := fun u ↦ 2 * Real.pi * F' u
  let g'' : ℝ → ℝ := fun u ↦ 2 * Real.pi * F'' u
  let μ : ℝ := 2 * Real.pi * r
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hμ : 0 < μ := mul_pos h2pi hr
  have hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u :=
    fun u hu ↦ (hF u hu).const_mul (2 * Real.pi)
  have hg' : ∀ u ∈ Set.Icc a b, HasDerivAt g' (g'' u) u :=
    fun u hu ↦ (hF' u hu).const_mul (2 * Real.pi)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun u hu ↦ (hg u hu).continuousAt.continuousWithinAt
  have hg''_ge : (∀ u ∈ Set.Icc a b, μ ≤ g'' u) ∨ (∀ u ∈ Set.Icc a b, g'' u ≤ -μ) :=
    hF''_ge.imp (fun h u hu ↦ mul_le_mul_of_nonneg_left (h u hu) h2pi.le)
      (fun h u hu ↦ by
        have := mul_le_mul_of_nonneg_left (h u hu) h2pi.le
        dsimp only [g'', μ] at this ⊢
        linarith)
  have hsub_bd : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ‖∫ t in u..v, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ 4 * Real.sqrt 2 / Real.sqrt μ := by
    intro u v hau huv hvb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    exact norm_integral_exp_I_le_of_deriv2_ge huv hμ
      (fun t ht ↦ hg t (hsub ht)) (fun t ht ↦ hg' t (hsub ht))
      (hg''_ge.imp (fun h t ht ↦ h t (hsub ht)) (fun h t ht ↦ h t (hsub ht)))
  have hrewrite : (∫ u in a..b, (G u : ℂ) * stdExp (F u)) =
      ∫ u in a..b, (G u : ℂ) * Complex.exp (Complex.I * (g u : ℂ)) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [stdExp_eq_exp_I_mul_two_pi]
  rw [hrewrite]
  have hlift := norm_integral_mul_exp_I_le_of_bound_monotoneOn_abs hab (by positivity) hg_cont
    (fun x hx ↦ hsub_bd le_rfl hx.1 hx.2) (fun x hx ↦ hsub_bd hx.1 hx.2 le_rfl) hG_le hG_mono
  refine hlift.trans ?_
  have hsqrt_μ : Real.sqrt μ = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt r := by
    dsimp only [μ]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have hsqrt_pi : (3 / 2 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hsimp : 3 * (4 * Real.sqrt 2 / Real.sqrt μ) * M =
      (12 / Real.sqrt Real.pi) * (M / Real.sqrt r) := by
    rw [hsqrt_μ]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hr' : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    field_simp [h2, hpi, hr']
    ring
  rw [hsimp]
  have h12 : 12 / Real.sqrt Real.pi ≤ 8 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
    linarith
  calc (12 / Real.sqrt Real.pi) * (M / Real.sqrt r)
      ≤ 8 * (M / Real.sqrt r) := mul_le_mul_of_nonneg_right h12 (by positivity)
    _ = 8 * M / Real.sqrt r := by ring

private lemma mul_sub_le_sub_of_deriv_ge {f f' : ℝ → ℝ} {a b r : ℝ}
    (hf : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u)
    (hge : ∀ u ∈ Set.Icc a b, r ≤ f' u)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    r * (y - x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun z hz ↦ (hf z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz ↦ hf z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hc_Icc : c ∈ Set.Icc a b := ⟨hx.1.trans hc_mem.1.le, hc_mem.2.le.trans hy.2⟩
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have h1 : f' c * (y - x) = f y - f x := by
      rw [hc_eq]; exact div_mul_cancel₀ _ hpos.ne'
    nlinarith [hge c hc_Icc]

private lemma deriv_const_sign_of_deriv2_pos_of_inv_mono {F' F'' : ℝ → ℝ} {a b r : ℝ}
    (hab : a ≤ b) (hr : 0 < r)
    (hF' : ∀ u ∈ Set.Icc a b, HasDerivAt F' (F'' u) u)
    (hF'' : ∀ u ∈ Set.Icc a b, r ≤ F'' u)
    (hinv_mono : MonotoneOn (fun u ↦ 1 / F' u) (Set.Icc a b) ∨
      AntitoneOn (fun u ↦ 1 / F' u) (Set.Icc a b)) :
    (∀ u ∈ Set.Icc a b, 0 ≤ F' u) ∨ (∀ u ∈ Set.Icc a b, F' u ≤ 0) := by
  have hmono : MonotoneOn F' (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have := mul_sub_le_sub_of_deriv_ge hF' hF'' hx hy hxy
    have : 0 ≤ r * (y - x) := mul_nonneg hr.le (sub_nonneg.mpr hxy)
    linarith
  by_cases hFa : 0 ≤ F' a
  · exact Or.inl fun u hu ↦ hFa.trans (hmono ⟨le_rfl, hab⟩ hu hu.1)
  · by_cases hFb : F' b ≤ 0
    · exact Or.inr fun u hu ↦ (hmono hu ⟨hab, le_rfl⟩ hu.2).trans hFb
    · exfalso
      have hFa' : F' a < 0 := not_le.mp hFa
      have hFb' : 0 < F' b := not_le.mp hFb
      have hF'_cont : ContinuousOn F' (Set.Icc a b) :=
        fun u hu ↦ (hF' u hu).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab hF'_cont
        (⟨hFa'.le, hFb'.le⟩ : (0 : ℝ) ∈ Set.Icc (F' a) (F' b))
      have hac : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by rw [← h] at hc_eq; linarith
      have hcb : c < b := lt_of_le_of_ne hc_mem.2 fun h ↦ by rw [h] at hc_eq; linarith
      let x : ℝ := (a + c) / 2
      have hx_Icc : x ∈ Set.Icc a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have hax : r * (x - a) ≤ F' x - F' a :=
        mul_sub_le_sub_of_deriv_ge hF' hF'' ⟨le_rfl, hab⟩ hx_Icc (by dsimp [x]; linarith)
      have hxc : r * (c - x) ≤ F' c - F' x :=
        mul_sub_le_sub_of_deriv_ge hF' hF'' hx_Icc hc_mem (by dsimp [x]; linarith)
      have hF'a_lt : F' a < F' x := by
        have : 0 < r * (x - a) := mul_pos hr (by dsimp [x]; linarith)
        linarith
      have hF'x_neg : F' x < 0 := by
        have : 0 < r * (c - x) := mul_pos hr (by dsimp [x]; linarith)
        linarith
      have hinv_ax : 1 / F' x < 1 / F' a := by
        have h1 : 1 / (-F' a) < 1 / (-F' x) :=
          one_div_lt_one_div_of_lt (neg_pos.mpr hF'x_neg) (neg_lt_neg hF'a_lt)
        simpa only [div_neg, neg_lt_neg_iff] using h1
      have hinv_xb : 1 / F' x < 1 / F' b :=
        (one_div_neg.mpr hF'x_neg).trans (one_div_pos.mpr hFb')
      rcases hinv_mono with hinc | hdec
      · exact not_le.mpr hinv_ax (hinc ⟨le_rfl, hab⟩ hx_Icc hx_Icc.1)
      · exact not_le.mpr hinv_xb (hdec hx_Icc ⟨hab, le_rfl⟩ hx_Icc.2)

private lemma norm_integral_mul_stdExp_le_of_deriv2_pos_of_inv_mono
    {F F' F'' G : ℝ → ℝ} {a b M r : ℝ} (hab : a ≤ b)
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hF' : ∀ u ∈ Set.Icc a b, HasDerivAt F' (F'' u) u)
    (hinv_mono : MonotoneOn (fun u ↦ 1 / F' u) (Set.Icc a b) ∨
      AntitoneOn (fun u ↦ 1 / F' u) (Set.Icc a b))
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b))
    (hG_le : ∀ u ∈ Set.Icc a b, |G u| ≤ M)
    (hr : 0 < r)
    (hF'' : ∀ u ∈ Set.Icc a b, r ≤ F'' u) :
    ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖ ≤ 2 * M / Real.sqrt r := by
  have hM : 0 ≤ M := (abs_nonneg (G a)).trans (hG_le a ⟨le_rfl, hab⟩)
  let δ : ℝ := 1 / Real.sqrt r
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hδ : 0 < δ := one_div_pos.mpr hsr
  have htriv : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      ‖∫ t in u..v, (G t : ℂ) * stdExp (F t)‖ ≤ M * (v - u) := by
    intro u v hau huv hvb
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := u) (b := v)
      (f := fun t ↦ (G t : ℂ) * stdExp (F t)) fun t ht ↦ by
        rw [Set.uIoc_of_le huv] at ht
        rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hG_le t ⟨hau.trans ht.1.le, ht.2.trans hvb⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hbd
  by_cases hshort : b - a ≤ δ
  · calc ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖
        ≤ M * (b - a) := htriv le_rfl hab le_rfl
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hshort hM
      _ ≤ 2 * M / Real.sqrt r := by
        simp only [δ]
        have hnn : 0 ≤ M / Real.sqrt r := by positivity
        rw [show M * (1 / Real.sqrt r) = M / Real.sqrt r by ring,
          show 2 * M / Real.sqrt r = 2 * (M / Real.sqrt r) by ring]
        linarith
  · have hlong : δ < b - a := not_le.mp hshort
    have hF_cont : ContinuousOn F (Set.Icc a b) :=
      fun u hu ↦ (hF u hu).continuousAt.continuousWithinAt
    have hint : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
        IntervalIntegrable (fun t ↦ (G t : ℂ) * stdExp (F t)) volume u v := by
      intro u v hau huv hvb
      have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
      have heq : (fun t ↦ (G t : ℂ) * stdExp (F t)) =
          fun t ↦ (G t : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * F t : ℝ) : ℂ)) :=
        funext fun t ↦ by rw [stdExp_eq_exp_I_mul_two_pi]
      rw [heq]
      exact intervalIntegrable_of_monotoneOn_mul_exp_I huv
        (continuousOn_const.mul (hF_cont.mono hsub))
        (hG_mono.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub))
    have hrδ : r * δ = Real.sqrt r := by
      dsimp only [δ]
      rw [mul_one_div, div_eq_iff hsr.ne', Real.mul_self_sqrt hr.le]
    rcases deriv_const_sign_of_deriv2_pos_of_inv_mono hab hr hF' hF'' hinv_mono with hnn | hnp
    · let c : ℝ := a + δ
      have hac : a ≤ c := by dsimp [c]; linarith
      have hcb : c ≤ b := by dsimp [c]; linarith
      have hsub_cb : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hac
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hac hcb) (hint hac hcb le_rfl)]
      have h1 : ‖∫ u in a..c, (G u : ℂ) * stdExp (F u)‖ ≤ M / Real.sqrt r := by
        refine (htriv le_rfl hac hcb).trans_eq ?_
        simp only [c, δ]; ring
      have h2 : ‖∫ u in c..b, (G u : ℂ) * stdExp (F u)‖ ≤ M / Real.sqrt r :=
        norm_integral_mul_stdExp_le_of_deriv_ge hcb
          (fun u hu ↦ hF u (hsub_cb hu))
          (hinv_mono.imp (fun h ↦ h.mono hsub_cb) (fun h ↦ h.mono hsub_cb))
          (hG_mono.imp (fun h ↦ h.mono hsub_cb) (fun h ↦ h.mono hsub_cb))
          (fun u hu ↦ hG_le u (hsub_cb hu)) hsr
          (Or.inl fun u hu ↦ by
            have hmvt := mul_sub_le_sub_of_deriv_ge hF' hF'' ⟨le_rfl, hab⟩ (hsub_cb hu)
              (hac.trans hu.1)
            have hFa : 0 ≤ F' a := hnn a ⟨le_rfl, hab⟩
            have hdu : δ ≤ u - a := by dsimp [c] at hu; linarith [hu.1]
            have hrmul : r * δ ≤ r * (u - a) := mul_le_mul_of_nonneg_left hdu hr.le
            linarith)
      calc ‖(∫ u in a..c, (G u : ℂ) * stdExp (F u)) +
              ∫ u in c..b, (G u : ℂ) * stdExp (F u)‖
          ≤ ‖∫ u in a..c, (G u : ℂ) * stdExp (F u)‖ +
            ‖∫ u in c..b, (G u : ℂ) * stdExp (F u)‖ := norm_add_le _ _
        _ ≤ M / Real.sqrt r + M / Real.sqrt r := add_le_add h1 h2
        _ = 2 * M / Real.sqrt r := by ring
    · let c : ℝ := b - δ
      have hac : a ≤ c := by dsimp [c]; linarith
      have hcb : c ≤ b := by dsimp [c]; linarith
      have hsub_ac : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hcb
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hac hcb) (hint hac hcb le_rfl)]
      have h1 : ‖∫ u in a..c, (G u : ℂ) * stdExp (F u)‖ ≤ M / Real.sqrt r :=
        norm_integral_mul_stdExp_le_of_deriv_ge hac
          (fun u hu ↦ hF u (hsub_ac hu))
          (hinv_mono.imp (fun h ↦ h.mono hsub_ac) (fun h ↦ h.mono hsub_ac))
          (hG_mono.imp (fun h ↦ h.mono hsub_ac) (fun h ↦ h.mono hsub_ac))
          (fun u hu ↦ hG_le u (hsub_ac hu)) hsr
          (Or.inr fun u hu ↦ by
            have hmvt := mul_sub_le_sub_of_deriv_ge hF' hF'' (hsub_ac hu) ⟨hab, le_rfl⟩
              (hu.2.trans hcb)
            have hFb : F' b ≤ 0 := hnp b ⟨hab, le_rfl⟩
            have hdu : δ ≤ b - u := by dsimp [c] at hu; linarith [hu.2]
            have hrmul : r * δ ≤ r * (b - u) := mul_le_mul_of_nonneg_left hdu hr.le
            linarith)
      have h2 : ‖∫ u in c..b, (G u : ℂ) * stdExp (F u)‖ ≤ M / Real.sqrt r := by
        refine (htriv hac hcb le_rfl).trans_eq ?_
        simp only [c, δ]; ring
      calc ‖(∫ u in a..c, (G u : ℂ) * stdExp (F u)) +
              ∫ u in c..b, (G u : ℂ) * stdExp (F u)‖
          ≤ ‖∫ u in a..c, (G u : ℂ) * stdExp (F u)‖ +
            ‖∫ u in c..b, (G u : ℂ) * stdExp (F u)‖ := norm_add_le _ _
        _ ≤ M / Real.sqrt r + M / Real.sqrt r := add_le_add h1 h2
        _ = 2 * M / Real.sqrt r := by ring

/-- **Lemma 2.1(2)** (`main.tex:150-153`, literal text with monotonicity of
$1/F'$): when $1/F'$ is monotone or antitone on $[a, b]$ and either $F'' \ge r > 0$ or
$F'' \le -r < 0$, $F'$ has constant sign on $[a, b]$ and a single endpoint split combined with
`norm_integral_mul_stdExp_le_of_deriv_ge` yields
$\|\int_a^b G(u)\,e(F(u))\,du\| \le 8 M / \sqrt{r}$. Proved under standard Lean axioms. -/
theorem norm_integral_mul_stdExp_le_of_deriv2_ge_of_inv_monotoneOn
    {F F' F'' G : ℝ → ℝ} {a b M r : ℝ} (hab : a ≤ b)
    (hF : ∀ u ∈ Set.Icc a b, HasDerivAt F (F' u) u)
    (hF' : ∀ u ∈ Set.Icc a b, HasDerivAt F' (F'' u) u)
    (hinv_mono : MonotoneOn (fun u ↦ 1 / F' u) (Set.Icc a b) ∨
      AntitoneOn (fun u ↦ 1 / F' u) (Set.Icc a b))
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b))
    (hG_le : ∀ u ∈ Set.Icc a b, |G u| ≤ M)
    (hr : 0 < r)
    (hF''_ge : (∀ u ∈ Set.Icc a b, r ≤ F'' u) ∨ (∀ u ∈ Set.Icc a b, F'' u ≤ -r)) :
    ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖ ≤ 8 * M / Real.sqrt r := by
  have hM : 0 ≤ M := (abs_nonneg (G a)).trans (hG_le a ⟨le_rfl, hab⟩)
  have h2 : ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖ ≤ 2 * M / Real.sqrt r := by
    rcases hF''_ge with hpos | hneg
    · exact norm_integral_mul_stdExp_le_of_deriv2_pos_of_inv_mono hab hF hF' hinv_mono
        hG_mono hG_le hr hpos
    · have hconj : ‖∫ u in a..b, (G u : ℂ) * stdExp (F u)‖ =
          ‖∫ u in a..b, (G u : ℂ) * stdExp (-F u)‖ := by
        have heq : (∫ u in a..b, (G u : ℂ) * stdExp (-F u)) =
            starRingEnd ℂ (∫ u in a..b, (G u : ℂ) * stdExp (F u)) := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
            ← integral_conj]
          congr 1
          ext u
          rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdExp]
        rw [heq, Complex.norm_conj]
      rw [hconj]
      have hinv_neg : MonotoneOn (fun u ↦ 1 / (-F' u)) (Set.Icc a b) ∨
          AntitoneOn (fun u ↦ 1 / (-F' u)) (Set.Icc a b) := by
        have hfun : (fun u ↦ 1 / (-F' u)) = fun u ↦ -(1 / F' u) := funext fun u ↦ by ring
        rw [hfun]
        exact hinv_mono.symm.imp (fun h ↦ h.neg) (fun h ↦ h.neg)
      exact norm_integral_mul_stdExp_le_of_deriv2_pos_of_inv_mono hab
        (fun u hu ↦ (hF u hu).neg) (fun u hu ↦ (hF' u hu).neg) hinv_neg
        hG_mono hG_le hr (fun u hu ↦ le_neg.mp (hneg u hu))
  refine h2.trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg r)

/-! ### Eq. (2.2): Change of variables and main-term oscillatory integral bound -/

private lemma integral_rpow_subst {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) (g : ℝ → ℂ) :
    ∫ u in x..(2 * x), ((θ * u ^ (θ - 1) : ℝ) : ℂ) * g (u ^ θ) =
      ∫ v in (x ^ θ)..((2 * x) ^ θ), g v := by
  have hxle : x ≤ 2 * x := by linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ θ) (Set.uIcc x (2 * x)) := by
    rw [Set.uIcc_of_le hxle]
    intro u hu
    exact (Real.continuousAt_rpow_const u θ (Or.inl (hx.trans_le hu.1).ne')).continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo (min x (2 * x)) (max x (2 * x)),
      HasDerivAt (fun t : ℝ ↦ t ^ θ) (θ * u ^ (θ - 1)) u := by
    intro u hu
    rw [min_eq_left hxle] at hu
    have hu_pos : 0 < u := hx.trans hu.1
    simpa only [one_mul] using (hasDerivAt_id' u).rpow_const (p := θ) (Or.inl hu_pos.ne')
  have hnn : ∀ u ∈ Set.Ioo (min x (2 * x)) (max x (2 * x)), 0 ≤ θ * u ^ (θ - 1) := by
    intro u hu
    rw [min_eq_left hxle] at hu
    have hu_pos : 0 < u := hx.trans hu.1
    positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hcont hderiv hnn
  simpa only [Function.comp_apply, Complex.real_smul] using hsub

/-- **Eq. (2.2) substitution** (`main.tex:176-179`): changing variables
$v = u^\theta$ on $[x, 2x]$ gives
$\int_x^{2x} e(k \alpha u^\theta)\,du =
\frac{1}{\theta} \int_{x^\theta}^{(2x)^\theta} v^{1/\theta - 1} e(k \alpha v)\,dv$.
Proved under standard Lean axioms. -/
theorem integral_stdExp_rpow_eq {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ) (α : ℝ) (k : ℕ) :
    ∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ) =
      ((1 / θ : ℝ) : ℂ) *
        ∫ v in (x ^ θ)..((2 * x) ^ θ),
          ((v ^ (1 / θ - 1) : ℝ) : ℂ) * stdExp ((k : ℝ) * α * v) := by
  have hsub := integral_rpow_subst hx hθ
    (fun v ↦ ((v ^ (1 / θ - 1) : ℝ) : ℂ) * stdExp ((k : ℝ) * α * v))
  have hcongr : (∫ u in x..(2 * x),
        ((θ * u ^ (θ - 1) : ℝ) : ℂ) *
          ((((u ^ θ) ^ (1 / θ - 1) : ℝ) : ℂ) * stdExp ((k : ℝ) * α * u ^ θ))) =
      (θ : ℂ) * ∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu_pos : 0 < u := hx.trans_le hu.1
    have hpow : θ * u ^ (θ - 1) * (u ^ θ) ^ (1 / θ - 1) = θ := by
      rw [← Real.rpow_mul hu_pos.le,
        show θ * (1 / θ - 1) = 1 - θ by field_simp [hθ.ne'],
        mul_assoc, ← Real.rpow_add hu_pos,
        show (θ - 1) + (1 - θ) = 0 by ring, Real.rpow_zero, mul_one]
    calc ((θ * u ^ (θ - 1) : ℝ) : ℂ) *
            ((((u ^ θ) ^ (1 / θ - 1) : ℝ) : ℂ) * stdExp ((k : ℝ) * α * u ^ θ))
        = ((θ * u ^ (θ - 1) * (u ^ θ) ^ (1 / θ - 1) : ℝ) : ℂ) *
            stdExp ((k : ℝ) * α * u ^ θ) := by push_cast; ring
      _ = (θ : ℂ) * stdExp ((k : ℝ) * α * u ^ θ) := by rw [hpow]
  rw [hcongr] at hsub
  rw [← hsub, ← mul_assoc]
  have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  rw [show ((1 / θ : ℝ) : ℂ) * (θ : ℂ) = 1 by push_cast; field_simp [hθ_ne], one_mul]

/-- **Eq. (2.2) bound** (`main.tex:176-179`): for $\alpha \neq 0$, $0 < \theta < 1$,
$x \ge 2$, and $k \ge 1$,
$\|\int_x^{2x} e(k \alpha u^\theta)\,du\| \le \frac{2}{\theta |\alpha|} k^{-1} x^{1 - \theta}$.
Proved under standard Lean axioms. -/
theorem norm_integral_stdExp_rpow_le {α θ x : ℝ} {k : ℕ}
    (hα : α ≠ 0) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 2 ≤ x) (hk : 1 ≤ k) :
    ‖∫ u in x..(2 * x), stdExp ((k : ℝ) * α * u ^ θ)‖ ≤
      (2 / (θ * |α|)) * (k : ℝ)⁻¹ * x ^ (1 - θ) := by
  have hx_pos : 0 < x := by linarith
  have hab : x ^ θ ≤ (2 * x) ^ θ := Real.rpow_le_rpow hx_pos.le (by linarith) hθ0.le
  rw [integral_stdExp_rpow_eq hx_pos hθ0 α k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hθ0)]
  have hexp_pos : 0 < 1 / θ - 1 := by
    rw [sub_pos, one_lt_div hθ0]
    exact hθ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_pos : 0 < (k : ℝ) * |α| := mul_pos hk_pos (abs_pos.mpr hα)
  have hbd := norm_integral_mul_stdExp_le_of_deriv_ge
    (F := fun v ↦ (k : ℝ) * α * v) (F' := fun _ ↦ (k : ℝ) * α)
    (G := fun v ↦ v ^ (1 / θ - 1)) (M := 2 * x ^ (1 - θ)) (m := (k : ℝ) * |α|) hab
    (fun v _ ↦ by simpa only [mul_one] using (hasDerivAt_id' v).const_mul ((k : ℝ) * α))
    (Or.inl fun _ _ _ _ _ ↦ le_rfl)
    (Or.inl fun u hu v hv huv ↦
      Real.rpow_le_rpow ((Real.rpow_pos_of_pos hx_pos θ).le.trans hu.1) huv hexp_pos.le)
    (fun v hv ↦ by
      have hv_pos : 0 < v := (Real.rpow_pos_of_pos hx_pos θ).trans_le hv.1
      rw [abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
      calc v ^ (1 / θ - 1)
          ≤ ((2 * x) ^ θ) ^ (1 / θ - 1) :=
            Real.rpow_le_rpow hv_pos.le hv.2 hexp_pos.le
        _ = (2 * x) ^ (1 - θ) := by
            rw [← Real.rpow_mul (by positivity),
              show θ * (1 / θ - 1) = 1 - θ by field_simp [hθ0.ne']]
        _ = 2 ^ (1 - θ) * x ^ (1 - θ) := Real.mul_rpow zero_le_two hx_pos.le
        _ ≤ 2 * x ^ (1 - θ) := by
            have h2 : (2 : ℝ) ^ (1 - θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            rw [Real.rpow_one] at h2
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _))
    hm_pos
    (by
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · right; intro _ _; rw [abs_of_neg hneg]; linarith
      · left; intro _ _; rw [abs_of_pos hpos])
  calc 1 / θ * ‖∫ v in x ^ θ..(2 * x) ^ θ,
          ((v ^ (1 / θ - 1) : ℝ) : ℂ) * stdExp ((k : ℝ) * α * v)‖
      ≤ 1 / θ * (2 * x ^ (1 - θ) / ((k : ℝ) * |α|)) :=
        mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hθ0.le)
    _ = 2 / (θ * |α|) * (k : ℝ)⁻¹ * x ^ (1 - θ) := by
        have hθ_ne : θ ≠ 0 := hθ0.ne'
        have hα_ne : |α| ≠ 0 := (abs_pos.mpr hα).ne'
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp [hθ_ne, hα_ne, hk_ne]

/-! ### Zero-mode phase, change of variables, and Eq. (2.3) -/

/-- The zero-mode oscillatory phase
$f(v) = k \alpha v + \frac{\gamma}{2\pi\theta} \log v$ from `main.tex:185-187`. -/
noncomputable def zeroModePhase (α : ℝ) (k : ℕ) (θ γ v : ℝ) : ℝ :=
  (k : ℝ) * α * v + γ / (2 * Real.pi * θ) * Real.log v

/-- Definitional expansion of `zeroModePhase`. -/
theorem zeroModePhase_def (α : ℝ) (k : ℕ) (θ γ v : ℝ) :
    zeroModePhase α k θ γ v = (k : ℝ) * α * v + γ / (2 * Real.pi * θ) * Real.log v := by
  rfl

/-- **Zero-mode change of variables** (`main.tex:180-187`): for $x > 0$, $\theta > 0$, and
$\rho \in \mathbb{C}$, substituting $v = u^\theta$ transforms
$\int_x^{2x} u^{\rho - 1} e(k \alpha u^\theta)\,du$ into
$\frac{1}{\theta} \int_{x^\theta}^{(2x)^\theta} v^{\mathrm{Re}(\rho)/\theta - 1}
e(f(v))\,dv$. Proved under standard Lean axioms. -/
theorem integral_cpow_sub_one_mul_stdExp_eq {x θ : ℝ} (hx : 0 < x) (hθ : 0 < θ)
    (α : ℝ) (k : ℕ) (ρ : ℂ) :
    ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ) =
      ((1 / θ : ℝ) : ℂ) *
        ∫ v in (x ^ θ)..((2 * x) ^ θ),
          ((v ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im v) := by
  have hsub := integral_rpow_subst hx hθ
    (fun v ↦ ((v ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im v))
  have hcongr : (∫ u in x..(2 * x),
        ((θ * u ^ (θ - 1) : ℝ) : ℂ) *
          ((((u ^ θ) ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im (u ^ θ)))) =
      (θ : ℂ) * ∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu_pos : 0 < u := hx.trans_le hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hpow : θ * u ^ (θ - 1) * (u ^ θ) ^ (ρ.re / θ - 1) = θ * u ^ (ρ.re - 1) := by
      rw [← Real.rpow_mul hu_pos.le,
        show θ * (ρ.re / θ - 1) = ρ.re - θ by field_simp [hθ.ne'],
        mul_assoc, ← Real.rpow_add hu_pos,
        show (θ - 1) + (ρ.re - θ) = ρ.re - 1 by ring]
    have hphase : stdExp (zeroModePhase α k θ ρ.im (u ^ θ)) =
        stdExp ((k : ℝ) * α * u ^ θ) *
          Complex.exp (Complex.I * ((ρ.im * Real.log u : ℝ) : ℂ)) := by
      rw [zeroModePhase_def, stdExp_add, Real.log_rpow hu_pos]
      congr 1
      rw [stdExp_eq_exp_I_mul_two_pi]
      have harg : 2 * Real.pi * (ρ.im / (2 * Real.pi * θ) * (θ * Real.log u)) =
          ρ.im * Real.log u := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hθ' : θ ≠ 0 := hθ.ne'
        field_simp [hpi, hθ']
      rw [harg]
    have hcpow : (u : ℂ) ^ (ρ - 1) =
        ((u ^ (ρ.re - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ρ.im * Real.log u : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le,
        Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hρ : ρ - 1 = ((ρ.re - 1 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hρ]
      push_cast
      ring
    calc ((θ * u ^ (θ - 1) : ℝ) : ℂ) *
            ((((u ^ θ) ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im (u ^ θ)))
        = ((θ * u ^ (θ - 1) * (u ^ θ) ^ (ρ.re / θ - 1) : ℝ) : ℂ) *
            stdExp (zeroModePhase α k θ ρ.im (u ^ θ)) := by push_cast; ring
      _ = (θ : ℂ) * (((u ^ (ρ.re - 1) : ℝ) : ℂ) *
            (stdExp ((k : ℝ) * α * u ^ θ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log u : ℝ) : ℂ)))) := by
          rw [hpow, hphase]; push_cast; ring
      _ = (θ : ℂ) * ((u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)) := by
          rw [hcpow]; ring
  rw [hcongr] at hsub
  rw [← hsub, ← mul_assoc]
  have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  rw [show ((1 / θ : ℝ) : ℂ) * (θ : ℂ) = 1 by push_cast; field_simp [hθ_ne], one_mul]

/-- **Eq. (2.3) trivial bound** (`main.tex:188-192`): for $x \ge 2$ and
$0 \le \mathrm{Re}(\rho) \le 1$,
$\|\int_x^{2x} u^{\rho - 1} e(k \alpha u^\theta)\,du\| \le 2 x^{\mathrm{Re}(\rho)}$.
Proved under standard Lean axioms. -/
theorem norm_integral_cpow_sub_one_mul_stdExp_le_triv {x : ℝ} (hx : 2 ≤ x)
    (α : ℝ) (k : ℕ) (θ : ℝ) {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) :
    ‖∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)‖ ≤
      2 * x ^ ρ.re := by
  have hx_pos : 0 < x := by linarith
  have hxle : x ≤ 2 * x := by linarith
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * x ^ ρ.re / x)
    (a := x) (b := 2 * x)
    (f := fun u ↦ (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)) fun u hu ↦ by
      rw [Set.uIoc_of_le hxle] at hu
      have hu_pos : 0 < u := hx_pos.trans hu.1
      rw [norm_mul, norm_stdExp, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_sub : (ρ - 1).re = ρ.re - 1 := by simp
      rw [hre_sub, Real.rpow_sub hu_pos, Real.rpow_one]
      have hnum : u ^ ρ.re ≤ 2 * x ^ ρ.re := by
        calc u ^ ρ.re ≤ (2 * x) ^ ρ.re := Real.rpow_le_rpow hu_pos.le hu.2 hre0
          _ = 2 ^ ρ.re * x ^ ρ.re := Real.mul_rpow zero_le_two hx_pos.le
          _ ≤ 2 * x ^ ρ.re := by
            have h2 : (2 : ℝ) ^ ρ.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hre1
            rw [Real.rpow_one] at h2
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
      exact div_le_div₀ (by positivity) hnum hx_pos hu.1.le
  refine hbd.trans_eq ?_
  rw [show 2 * x - x = x by ring, abs_of_pos hx_pos, div_mul_cancel₀ _ hx_pos.ne']

/-! ### Piecewise zero-mode oscillatory bounds (`main.tex:200-206`) -/

private lemma hasDerivAt_zeroModePhase (α : ℝ) (k : ℕ) (θ γ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (zeroModePhase α k θ γ) ((k : ℝ) * α + γ / (2 * Real.pi * θ * v)) v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * α * t) ((k : ℝ) * α) v := by
    simpa only [mul_one] using (hasDerivAt_id' v).const_mul ((k : ℝ) * α)
  have h2 : HasDerivAt (fun t : ℝ ↦ γ / (2 * Real.pi * θ) * Real.log t)
      (γ / (2 * Real.pi * θ) * v⁻¹) v :=
    (Real.hasDerivAt_log hv).const_mul (γ / (2 * Real.pi * θ))
  have hfun : zeroModePhase α k θ γ =
      fun t : ℝ ↦ (k : ℝ) * α * t + γ / (2 * Real.pi * θ) * Real.log t :=
    funext fun _ ↦ rfl
  rw [hfun]
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_zeroModePhase_deriv (α : ℝ) (k : ℕ) (θ γ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (k : ℝ) * α + γ / (2 * Real.pi * θ * t))
      (-(γ / (2 * Real.pi * θ * v ^ 2))) v := by
  have hfun : (fun t : ℝ ↦ (k : ℝ) * α + γ / (2 * Real.pi * θ * t)) =
      fun t : ℝ ↦ (k : ℝ) * α + γ / (2 * Real.pi * θ) * t⁻¹ :=
    funext fun t ↦ by ring
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (k : ℝ) * α) 0 v := hasDerivAt_const v _
  have h2 : HasDerivAt (fun t : ℝ ↦ γ / (2 * Real.pi * θ) * t⁻¹)
      (γ / (2 * Real.pi * θ) * (-(v ^ 2)⁻¹)) v :=
    (hasDerivAt_inv hv).const_mul (γ / (2 * Real.pi * θ))
  convert h1.add h2 using 1
  ring

private lemma zeroModePhase_deriv_mono_or_anti (α : ℝ) (k : ℕ) {θ : ℝ} (hθ : 0 < θ) (γ : ℝ)
    {a b : ℝ} (ha : 0 < a) :
    MonotoneOn (fun v : ℝ ↦ (k : ℝ) * α + γ / (2 * Real.pi * θ * v)) (Set.Icc a b) ∨
      AntitoneOn (fun v : ℝ ↦ (k : ℝ) * α + γ / (2 * Real.pi * θ * v)) (Set.Icc a b) := by
  have hden : 0 < 2 * Real.pi * θ := by positivity
  rcases le_total 0 γ with hγ | hγ
  · right
    intro u hu v _ huv
    have hu_pos : 0 < u := ha.trans_le hu.1
    have hdiv : γ / (2 * Real.pi * θ * v) ≤ γ / (2 * Real.pi * θ * u) :=
      div_le_div_of_nonneg_left hγ (mul_pos hden hu_pos)
        (mul_le_mul_of_nonneg_left huv hden.le)
    dsimp only; linarith
  · left
    intro u hu v _ huv
    have hu_pos : 0 < u := ha.trans_le hu.1
    have h1 : (-γ) / (2 * Real.pi * θ * v) ≤ (-γ) / (2 * Real.pi * θ * u) :=
      div_le_div_of_nonneg_left (neg_nonneg.mpr hγ) (mul_pos hden hu_pos)
        (mul_le_mul_of_nonneg_left huv hden.le)
    have h2 : γ / (2 * Real.pi * θ * u) ≤ γ / (2 * Real.pi * θ * v) := by
      simpa only [neg_div, neg_le_neg_iff] using h1
    dsimp only; linarith

private lemma zeroModeWeight_mono_and_le {x θ β : ℝ} (hx : 0 < x) (hθ : 0 < θ) (hβ1 : β < 1) :
    (MonotoneOn (fun v : ℝ ↦ v ^ (β / θ - 1)) (Set.Icc (x ^ θ) ((2 * x) ^ θ)) ∨
      AntitoneOn (fun v : ℝ ↦ v ^ (β / θ - 1)) (Set.Icc (x ^ θ) ((2 * x) ^ θ))) ∧
    ∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ), |v ^ (β / θ - 1)| ≤ 2 * x ^ (β - θ) := by
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx θ
  rcases le_total 0 (β / θ - 1) with hexp | hexp
  · refine ⟨Or.inl fun u hu v hv huv ↦
      Real.rpow_le_rpow (hxθ.le.trans hu.1) huv hexp, fun v hv ↦ ?_⟩
    have hv_pos : 0 < v := hxθ.trans_le hv.1
    rw [abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
    calc v ^ (β / θ - 1)
        ≤ ((2 * x) ^ θ) ^ (β / θ - 1) := Real.rpow_le_rpow hv_pos.le hv.2 hexp
      _ = (2 * x) ^ (β - θ) := by
          rw [← Real.rpow_mul (by positivity),
            show θ * (β / θ - 1) = β - θ by field_simp [hθ.ne']]
      _ = 2 ^ (β - θ) * x ^ (β - θ) := Real.mul_rpow zero_le_two hx.le
      _ ≤ 2 * x ^ (β - θ) := by
          have h2 : (2 : ℝ) ^ (β - θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx.le _)
  · refine ⟨Or.inr fun u hu v hv huv ↦
      Real.rpow_le_rpow_of_nonpos (hxθ.trans_le hu.1) huv hexp, fun v hv ↦ ?_⟩
    have hv_pos : 0 < v := hxθ.trans_le hv.1
    rw [abs_of_nonneg (Real.rpow_nonneg hv_pos.le _)]
    calc v ^ (β / θ - 1)
        ≤ (x ^ θ) ^ (β / θ - 1) := Real.rpow_le_rpow_of_nonpos hxθ hv.1 hexp
      _ = x ^ (β - θ) := by
          rw [← Real.rpow_mul hx.le,
            show θ * (β / θ - 1) = β - θ by field_simp [hθ.ne']]
      _ ≤ 2 * x ^ (β - θ) := by
          linarith [Real.rpow_nonneg hx.le (β - θ)]

/-- **Piecewise zero-mode bound (low-ordinate regime)** (`main.tex:200-202`): for
$0 < \theta < 1$, there exists $C > 0$ (depending only on $\theta$) such that whenever $x \ge 2$,
$0 < \mathrm{Re}(\rho) < 1$, and
$|\mathrm{Im}(\rho)| \le 4(1 + \theta \pi k |\alpha| (2x)^\theta)$,
$$\|\int_x^{2x} u^{\rho - 1} e(k \alpha u^\theta)\,du\| \le
  \frac{C\,x^{\mathrm{Re}(\rho)}}{\sqrt{1 + \theta k |\alpha| x^\theta}}.$$
Proved under standard Lean axioms. -/
theorem exists_norm_zeroMode_integral_le_low {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (k : ℕ) (x : ℝ) (ρ : ℂ),
      2 ≤ x → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) →
      ‖∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)‖ ≤
        C * x ^ ρ.re / Real.sqrt (1 + θ * (k : ℝ) * |α| * x ^ θ) := by
  refine ⟨112 / Real.sqrt θ, by positivity, fun α k x ρ hx hre0 hre1 _ ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hxθ_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
  have hab : x ^ θ ≤ (2 * x) ^ θ := Real.rpow_le_rpow hx_pos.le (by linarith) hθ0.le
  have hsθ_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
  have hsθ_lt : Real.sqrt θ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hC_ge : (112 : ℝ) ≤ 112 / Real.sqrt θ := by
    rw [le_div_iff₀ hsθ_pos]; linarith
  set X : ℝ := θ * (k : ℝ) * |α| * x ^ θ
  have hX_nn : 0 ≤ X := by positivity
  have h1X_pos : 0 < 1 + X := by linarith
  set A : ℝ := θ * Real.pi * (k : ℝ) * |α| * x ^ θ
  have hA_eq : A = Real.pi * X := by dsimp only [A, X]; ring
  by_cases hreg1 : A ≤ 1
  · have htriv := norm_integral_cpow_sub_one_mul_stdExp_le_triv hx α k θ hre0.le hre1.le
    have hX_le : X ≤ 1 := by
      have : 3 * X ≤ 1 := by nlinarith [Real.pi_gt_three]
      linarith
    have hsq : Real.sqrt (1 + X) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    refine htriv.trans ?_
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h1X_pos)]
    have hxβ : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
    nlinarith
  · have hA_gt : 1 < A := not_le.mp hreg1
    have hX_gt : (1 / 4 : ℝ) < X := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    have hkα_pos : 0 < (k : ℝ) * |α| := by
      by_contra hle
      have h0 : (k : ℝ) * |α| = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have hA0 : A = 0 := by
        calc A = θ * Real.pi * ((k : ℝ) * |α|) * x ^ θ := by dsimp only [A]; ring
          _ = 0 := by rw [h0]; ring
      linarith
    have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, abs_zero, mul_zero] at hkα_pos; exact lt_irrefl 0 hkα_pos
    obtain ⟨hG_mono, hG_le⟩ := zeroModeWeight_mono_and_le hx_pos hθ0 hre1
    rw [integral_cpow_sub_one_mul_stdExp_eq hx_pos hθ0 α k ρ, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hθ0)]
    by_cases hreg2 : |ρ.im| ≤ A
    · let m : ℝ := (k : ℝ) * |α| / 2
      have hm_pos : 0 < m := by positivity
      have hf'_ge : (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            m ≤ (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v)) ∨
          (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v) ≤ -m) := by
        have hterm : ∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            |ρ.im / (2 * Real.pi * θ * v)| ≤ m := fun v hv ↦ by
          have hv_pos : 0 < v := hxθ_pos.trans_le hv.1
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * θ * v)]
          calc |ρ.im| / (2 * Real.pi * θ * v)
              ≤ A / (2 * Real.pi * θ * x ^ θ) :=
                div_le_div₀ (by positivity) hreg2 (by positivity)
                  (mul_le_mul_of_nonneg_left hv.1 (by positivity))
            _ = m := by
                dsimp only [A, m]
                have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
                have hθ' : θ ≠ 0 := hθ0.ne'
                have hxθ' : x ^ θ ≠ 0 := hxθ_pos.ne'
                field_simp [hpi, hθ', hxθ']
        rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
        · right; intro v hv
          have h1 := (abs_le.mp (hterm v hv)).2
          have h2 : (k : ℝ) * α = -((k : ℝ) * |α|) := by rw [abs_of_neg hα_neg]; ring
          dsimp only [m] at h1 ⊢; linarith
        · left; intro v hv
          have h1 := (abs_le.mp (hterm v hv)).1
          have h2 : (k : ℝ) * α = (k : ℝ) * |α| := by rw [abs_of_pos hα_pos]
          dsimp only [m] at h1 ⊢; linarith
      have hf'_sign : (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            0 < (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v)) ∨
          (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v) < 0) :=
        hf'_ge.imp (fun h v hv ↦ hm_pos.trans_le (h v hv))
          (fun h v hv ↦ (h v hv).trans_lt (neg_lt_zero.mpr hm_pos))
      have hinv_mono := monotoneOn_or_antitoneOn_inv_of_const_sign hf'_sign
        (zeroModePhase_deriv_mono_or_anti α k hθ0 ρ.im hxθ_pos)
      have hbd := norm_integral_mul_stdExp_le_of_deriv_ge hab
        (fun v hv ↦ hasDerivAt_zeroModePhase α k θ ρ.im (hxθ_pos.trans_le hv.1).ne')
        hinv_mono hG_mono hG_le hm_pos hf'_ge
      have hmain : 1 / θ * (2 * x ^ (ρ.re - θ) / m) = 4 * x ^ ρ.re / X := by
        rw [Real.rpow_sub hx_pos]
        dsimp only [m, X]
        have hθ' : θ ≠ 0 := hθ0.ne'
        have hxθ' : x ^ θ ≠ 0 := hxθ_pos.ne'
        have hkα' : (k : ℝ) * |α| ≠ 0 := hkα_pos.ne'
        field_simp [hθ', hxθ', hkα']
        ring
      have hsq5 : Real.sqrt (1 + X) ≤ 5 * X := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      calc 1 / θ * ‖∫ v in x ^ θ..(2 * x) ^ θ,
              ((v ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im v)‖
          ≤ 1 / θ * (2 * x ^ (ρ.re - θ) / m) :=
            mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hθ0.le)
        _ = 4 * x ^ ρ.re / X := hmain
        _ ≤ 20 * x ^ ρ.re / Real.sqrt (1 + X) := by
            rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr h1X_pos)]
            have hxβ : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
            nlinarith
        _ ≤ 112 / Real.sqrt θ * x ^ ρ.re / Real.sqrt (1 + X) := by
            refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have hxβ : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
            nlinarith
    · have hγ_gt : A < |ρ.im| := not_le.mp hreg2
      have hγ_ne : ρ.im ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hγ_gt; linarith
      let r : ℝ := (k : ℝ) * |α| / (8 * x ^ θ)
      have hr_pos : 0 < r := by positivity
      have h2xθ : (2 * x) ^ θ ≤ 2 * x ^ θ := by
        rw [Real.mul_rpow zero_le_two hx_pos.le]
        have h2 : (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hθ1.le
        rw [Real.rpow_one] at h2
        exact mul_le_mul_of_nonneg_right h2 hxθ_pos.le
      have hf''_ge : (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            r ≤ -(ρ.im / (2 * Real.pi * θ * v ^ 2))) ∨
          (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            -(ρ.im / (2 * Real.pi * θ * v ^ 2)) ≤ -r) := by
        have habs_ge : ∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
            r ≤ |ρ.im| / (2 * Real.pi * θ * v ^ 2) := fun v hv ↦ by
          have hv_pos : 0 < v := hxθ_pos.trans_le hv.1
          have hv_le : v ≤ 2 * x ^ θ := hv.2.trans h2xθ
          have hv2 : v ^ 2 ≤ 4 * (x ^ θ) ^ 2 := by nlinarith
          calc r = A / (2 * Real.pi * θ * (4 * (x ^ θ) ^ 2)) := by
                dsimp only [r, A]
                have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
                have hθ' : θ ≠ 0 := hθ0.ne'
                have hxθ' : x ^ θ ≠ 0 := hxθ_pos.ne'
                field_simp [hpi, hθ', hxθ']
                ring
            _ ≤ |ρ.im| / (2 * Real.pi * θ * v ^ 2) :=
                div_le_div₀ (by positivity) hγ_gt.le (by positivity)
                  (mul_le_mul_of_nonneg_left hv2 (by positivity))
        rcases lt_or_gt_of_ne hγ_ne with hγ_neg | hγ_pos
        · left; intro v hv
          have h1 := habs_ge v hv
          rw [abs_of_neg hγ_neg] at h1
          simpa only [neg_div] using h1
        · right; intro v hv
          have h1 := habs_ge v hv
          rw [abs_of_pos hγ_pos] at h1
          linarith
      have hbd := norm_integral_mul_stdExp_le_of_deriv2_ge hab
        (fun v hv ↦ hasDerivAt_zeroModePhase α k θ ρ.im (hxθ_pos.trans_le hv.1).ne')
        (fun v hv ↦ hasDerivAt_zeroModePhase_deriv α k θ ρ.im (hxθ_pos.trans_le hv.1).ne')
        hG_mono hG_le hr_pos hf''_ge
      have hden_eq : θ * x ^ θ * Real.sqrt r = Real.sqrt (θ * X / 8) := by
        have hsq : (θ * x ^ θ * Real.sqrt r) ^ 2 = θ * X / 8 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le]
          dsimp only [r, X]
          have hxθ' : x ^ θ ≠ 0 := hxθ_pos.ne'
          field_simp [hxθ']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      have hmain : 1 / θ * (8 * (2 * x ^ (ρ.re - θ)) / Real.sqrt r) =
          16 * x ^ ρ.re / Real.sqrt (θ * X / 8) := by
        rw [← hden_eq, Real.rpow_sub hx_pos]
        have hθ' : θ ≠ 0 := hθ0.ne'
        have hxθ' : x ^ θ ≠ 0 := hxθ_pos.ne'
        have hsr' : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        field_simp [hθ', hxθ', hsr']
        ring
      have hden_cmp : Real.sqrt (1 + X) ≤ 7 / Real.sqrt θ * Real.sqrt (θ * X / 8) := by
        have h1X_le : 1 + X ≤ 5 * X := by linarith
        have hrhs : 0 ≤ 7 / Real.sqrt θ * Real.sqrt (θ * X / 8) := by positivity
        rw [Real.sqrt_le_left hrhs, mul_pow, div_pow, Real.sq_sqrt hθ0.le,
          Real.sq_sqrt (by positivity)]
        have hθ' : θ ≠ 0 := hθ0.ne'
        have hsimp : (7 : ℝ) ^ 2 / θ * (θ * X / 8) = 49 / 8 * X := by
          field_simp [hθ']; ring
        rw [hsimp]
        linarith
      calc 1 / θ * ‖∫ v in x ^ θ..(2 * x) ^ θ,
              ((v ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im v)‖
          ≤ 1 / θ * (8 * (2 * x ^ (ρ.re - θ)) / Real.sqrt r) :=
            mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hθ0.le)
        _ = 16 * x ^ ρ.re / Real.sqrt (θ * X / 8) := hmain
        _ ≤ 112 / Real.sqrt θ * x ^ ρ.re / Real.sqrt (1 + X) := by
            have hθX_pos : 0 < θ * X / 8 := by positivity
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hθX_pos) (Real.sqrt_pos.mpr h1X_pos)]
            have hxβ : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
            calc 16 * x ^ ρ.re * Real.sqrt (1 + X)
                ≤ 16 * x ^ ρ.re * (7 / Real.sqrt θ * Real.sqrt (θ * X / 8)) :=
                  mul_le_mul_of_nonneg_left hden_cmp (by positivity)
              _ = 112 / Real.sqrt θ * x ^ ρ.re * Real.sqrt (θ * X / 8) := by ring

/-- **Piecewise zero-mode bound (high-ordinate regime)** (`main.tex:204-206`): for
$0 < \theta < 1$, there exists $C > 0$ such that whenever $x \ge 2$,
$0 < \mathrm{Re}(\rho) < 1$, and
$4(1 + \theta \pi k |\alpha| (2x)^\theta) \le |\mathrm{Im}(\rho)|$,
$$\|\int_x^{2x} u^{\rho - 1} e(k \alpha u^\theta)\,du\| \le
  \frac{C\,x^{\mathrm{Re}(\rho)}}{1 + |\mathrm{Im}(\rho)|}.$$
Proved under standard Lean axioms. -/
theorem exists_norm_zeroMode_integral_le_high {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (k : ℕ) (x : ℝ) (ρ : ℂ),
      2 ≤ x → 0 < ρ.re → ρ.re < 1 →
      4 * (1 + θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ) ≤ |ρ.im| →
      ‖∫ u in x..(2 * x), (u : ℂ) ^ (ρ - 1) * stdExp ((k : ℝ) * α * u ^ θ)‖ ≤
        C * x ^ ρ.re / (1 + |ρ.im|) := by
  refine ⟨128, by norm_num, fun α k x ρ hx _ hre1 him ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hxθ_pos : 0 < x ^ θ := Real.rpow_pos_of_pos hx_pos θ
  have h2xθ_pos : 0 < (2 * x) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hab : x ^ θ ≤ (2 * x) ^ θ := Real.rpow_le_rpow hx_pos.le (by linarith) hθ0.le
  have hγ_ge4 : 4 ≤ |ρ.im| := by
    have hnn : 0 ≤ θ * Real.pi * (k : ℝ) * |α| * (2 * x) ^ θ := by positivity
    linarith
  have hγ_pos : 0 < |ρ.im| := by linarith
  have hγ_ne : ρ.im ≠ 0 := abs_pos.mp hγ_pos
  let m : ℝ := |ρ.im| / (4 * Real.pi * θ * (2 * x) ^ θ)
  have hm_pos : 0 < m := by positivity
  have hkα_le : (k : ℝ) * |α| ≤ m := by
    dsimp only [m]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hf'_ge : (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
        m ≤ (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v)) ∨
      (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
        (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v) ≤ -m) := by
    have hlow : ∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
        2 * m ≤ |ρ.im| / (2 * Real.pi * θ * v) := fun v hv ↦ by
      have hv_pos : 0 < v := hxθ_pos.trans_le hv.1
      calc 2 * m = |ρ.im| / (2 * Real.pi * θ * (2 * x) ^ θ) := by
            dsimp only [m]
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hθ' : θ ≠ 0 := hθ0.ne'
            have h2xθ' : (2 * x) ^ θ ≠ 0 := h2xθ_pos.ne'
            field_simp [hpi, hθ', h2xθ']
            ring
        _ ≤ |ρ.im| / (2 * Real.pi * θ * v) :=
            div_le_div_of_nonneg_left hγ_pos.le (by positivity)
              (mul_le_mul_of_nonneg_left hv.2 (by positivity))
    have hkα_abs : |(k : ℝ) * α| ≤ m := by
      rw [abs_mul, Nat.abs_cast]
      exact hkα_le
    rcases lt_or_gt_of_ne hγ_ne with hγ_neg | hγ_pos'
    · right; intro v hv
      have h1 := hlow v hv
      rw [abs_of_neg hγ_neg, neg_div] at h1
      have h2 := (abs_le.mp hkα_abs).2
      linarith
    · left; intro v hv
      have h1 := hlow v hv
      rw [abs_of_pos hγ_pos'] at h1
      have h2 := (abs_le.mp hkα_abs).1
      linarith
  have hf'_sign : (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
        0 < (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v)) ∨
      (∀ v ∈ Set.Icc (x ^ θ) ((2 * x) ^ θ),
        (k : ℝ) * α + ρ.im / (2 * Real.pi * θ * v) < 0) :=
    hf'_ge.imp (fun h v hv ↦ hm_pos.trans_le (h v hv))
      (fun h v hv ↦ (h v hv).trans_lt (neg_lt_zero.mpr hm_pos))
  have hinv_mono := monotoneOn_or_antitoneOn_inv_of_const_sign hf'_sign
    (zeroModePhase_deriv_mono_or_anti α k hθ0 ρ.im hxθ_pos)
  obtain ⟨hG_mono, hG_le⟩ := zeroModeWeight_mono_and_le hx_pos hθ0 hre1
  rw [integral_cpow_sub_one_mul_stdExp_eq hx_pos hθ0 α k ρ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hθ0)]
  have hbd := norm_integral_mul_stdExp_le_of_deriv_ge hab
    (fun v hv ↦ hasDerivAt_zeroModePhase α k θ ρ.im (hxθ_pos.trans_le hv.1).ne')
    hinv_mono hG_mono hG_le hm_pos hf'_ge
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
    have h2 : (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hθ1.le
    rwa [Real.rpow_one] at h2
  have hmain : 1 / θ * (2 * x ^ (ρ.re - θ) / m) =
      8 * Real.pi * 2 ^ θ * x ^ ρ.re / |ρ.im| := by
    rw [Real.rpow_sub hx_pos]
    dsimp only [m]
    rw [Real.mul_rpow zero_le_two hx_pos.le]
    have hθ' : θ ≠ 0 := hθ0.ne'
    have hxθ' : x ^ θ ≠ 0 := hxθ_pos.ne'
    have hγ' : |ρ.im| ≠ 0 := hγ_pos.ne'
    have hpi' : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hθ', hxθ', hγ', hpi']
    ring
  calc 1 / θ * ‖∫ v in x ^ θ..(2 * x) ^ θ,
          ((v ^ (ρ.re / θ - 1) : ℝ) : ℂ) * stdExp (zeroModePhase α k θ ρ.im v)‖
      ≤ 1 / θ * (2 * x ^ (ρ.re - θ) / m) :=
        mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hθ0.le)
    _ = 8 * Real.pi * 2 ^ θ * x ^ ρ.re / |ρ.im| := hmain
    _ ≤ 128 * x ^ ρ.re / (1 + |ρ.im|) := by
        rw [div_le_div_iff₀ hγ_pos (by linarith)]
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hxβ : 0 ≤ x ^ ρ.re := Real.rpow_nonneg hx_pos.le _
        have hcoef : 8 * Real.pi * 2 ^ θ ≤ 64 := by nlinarith [Real.rpow_nonneg zero_le_two θ]
        have h1γ : 1 + |ρ.im| ≤ 2 * |ρ.im| := by linarith
        calc 8 * Real.pi * 2 ^ θ * x ^ ρ.re * (1 + |ρ.im|)
            ≤ 64 * x ^ ρ.re * (2 * |ρ.im|) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcoef hxβ) h1γ (by positivity) (by positivity)
          _ = 128 * x ^ ρ.re * |ρ.im| := by ring

end Papers.arxiv_2203_12168
