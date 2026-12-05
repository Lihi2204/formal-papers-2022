module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.FourierRegularized
public import Papers.arxiv_2211_09709.ContourDirect
public import TauCeti.Analysis.Contour.Curve.Rectangle

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Rectangular Contour Closure and Residue Representation

This module closes the regularized inverse Fourier integral on an upper-half-plane rectangle
enclosing the `a`-poles `i / a_j`, shows that the top and vertical boundary integrals vanish in
the large-rectangle limit, passes to the `ε → 0⁺` limit via dominated convergence on both the
convolution side and small isolating circles around each `a`-pole, and derives the residue-sum,
general contour-cycle, and circular contour-integral formulas for `scatteringWinProb` in both the
`t`-plane and the rotated `w`-plane (`t = i w`).

All results are proved under standard Lean axioms.

## Main declarations

- **Rectangular contour identity**: `regularizedConv_eq_rectBoundary`.
- **Residue-sum formulas**: `scatteringWinProb_eq_neg_sum_residueT`,
  `scatteringWinProb_eq_neg_sum_residueW`.
- **General contour-cycle formulas**: `scatteringWinProb_eq_cycleIntegralT`,
  `scatteringWinProb_eq_cycleIntegralW`.
- **Circular contour-integral formulas**: `scatteringWinProb_eq_contourIntegralT`,
  `scatteringWinProb_eq_contourIntegralW`.

## Source correspondence

- Section 4.1, Eq. (4.15): `regularizedConv_eq_rectBoundary`.
- Section 4.1, Eq. (4.16): `scatteringWinProb_eq_cycleIntegralT`,
  `scatteringWinProb_eq_contourIntegralT`.
- Section 4.1, Eq. (4.17): `scatteringWinProb_eq_neg_sum_residueT`,
  `scatteringWinProb_eq_neg_sum_residueW`.
- Section 4.1, Eq. (4.18): `scatteringWinProb_eq_cycleIntegralW`,
  `scatteringWinProb_eq_contourIntegralW`.

## Formalization Notes

None in the displayed formulas of Section 4.1: Eq. (4.18) holds as stated under the rotation
$t = i w$ (equivalently $w = -i t$), whereas the transitional prose immediately preceding
Eq. (4.18) writes $i t = w$.
-/

public section

namespace Papers.arxiv_2211_09709

open Complex ENNReal Filter MeasureTheory Metric Set Topology
open scoped Convolution FourierTransform Interval Real

noncomputable section

/-! ### Rectangular Contour Closure and Regularization Limit -/

private def regContourIntegrandT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (ε : ℝ) (t : ℂ) : ℂ :=
  (∏ i, 1 / (1 + Complex.I * a i * t)) *
    (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / (t + Complex.I * ε))

private lemma one_add_mul_ne_zero_of_eq (c z₀ : ℂ) {z : ℂ} (hc : c ≠ 0) (hz₀ : 1 + c * z₀ = 0)
    (hz : z ≠ z₀) : 1 + c * z ≠ 0 := by
  have hfac : 1 + c * z = c * (z - z₀) := by linear_combination hz₀
  rw [hfac]; exact mul_ne_zero hc (sub_ne_zero.mpr hz)

private lemma one_add_I_mul_ne_zero {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : z ≠ Complex.I * (a : ℂ)⁻¹) : 1 + Complex.I * a * z ≠ 0 :=
  one_add_mul_ne_zero_of_eq (Complex.I * a) (Complex.I * (a : ℂ)⁻¹)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha))
    (by calc 1 + Complex.I * (a : ℂ) * (Complex.I * (a : ℂ)⁻¹)
          = 1 + (Complex.I * Complex.I) * ((a : ℂ) * (a : ℂ)⁻¹) := by ring
        _ = 0 := by
          rw [Complex.I_mul_I, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha)]; ring)
    hz

private lemma one_sub_I_mul_ne_zero {b : ℝ} (hb : b ≠ 0) {z : ℂ}
    (hz : z ≠ -Complex.I * (b : ℂ)⁻¹) : 1 - Complex.I * b * z ≠ 0 := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact one_add_mul_ne_zero_of_eq (-(Complex.I * b)) (-Complex.I * (b : ℂ)⁻¹)
    (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)))
    (by calc 1 + -(Complex.I * (b : ℂ)) * (-Complex.I * (b : ℂ)⁻¹)
          = 1 + (Complex.I * Complex.I) * ((b : ℂ) * (b : ℂ)⁻¹) := by ring
        _ = 0 := by
          rw [Complex.I_mul_I, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb)]; ring)
    hz

private lemma meromorphicAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, MeromorphicAt (f i) z) :
    MeromorphicAt (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MeromorphicAt.const]
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableWithinAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (U : Set ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, DifferentiableWithinAt ℂ (f i) U z) :
    DifferentiableWithinAt ℂ (fun w => ∏ i ∈ s, f i w) U z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableWithinAt_const]
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma meromorphicAt_regContourIntegrandT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ε : ℝ) (z : ℂ) :
    MeromorphicAt (regContourIntegrandT a b ε) z :=
  ((meromorphicAt_finset_prod Finset.univ (fun i w => 1 / (1 + Complex.I * a i * w)) z
    fun i _ => analyticAt_const.meromorphicAt.div (by fun_prop)).mul
    (meromorphicAt_finset_prod Finset.univ (fun j w => 1 / (1 - Complex.I * b j * w)) z
    fun j _ => analyticAt_const.meromorphicAt.div (by fun_prop))).mul
    (analyticAt_const.meromorphicAt.div (by fun_prop))

private lemma meromorphicAt_directIntegrandW {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (z : ℂ) :
    MeromorphicAt (directIntegrandW a b) z := by
  rw [funext (directIntegrandW_def a b)]
  exact ((meromorphicAt_finset_prod Finset.univ (fun i w => 1 / (1 - a i * w)) z
    fun i _ => analyticAt_const.meromorphicAt.div (by fun_prop)).mul
    (meromorphicAt_finset_prod Finset.univ (fun j w => 1 / (1 + b j * w)) z
    fun j _ => analyticAt_const.meromorphicAt.div (by fun_prop))).mul
    (analyticAt_const.meromorphicAt.div (by fun_prop))

private lemma differentiableOn_regContourIntegrandT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (ε : ℝ) :
    DifferentiableOn ℂ (regContourIntegrandT a b ε)
      (univ \ ↑((Finset.univ.image (fun i => Complex.I * (a i : ℂ)⁻¹)) ∪
        (Finset.univ.image (fun j => -Complex.I * (b j : ℂ)⁻¹)) ∪
        {-Complex.I * (ε : ℂ)})) := by
  intro z hz
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, Finset.mem_singleton, true_and, not_or, not_exists] at hz
  rcases hz with ⟨⟨ha_ne, hb_ne⟩, heps_ne⟩
  refine DifferentiableWithinAt.mul (DifferentiableWithinAt.mul ?_ ?_) ?_
  · exact differentiableWithinAt_finset_prod Finset.univ _ _ z fun i _ =>
      (differentiableAt_const 1).differentiableWithinAt.div (by fun_prop)
        (one_add_I_mul_ne_zero (ha i).ne' (fun h => ha_ne i h.symm))
  · exact differentiableWithinAt_finset_prod Finset.univ _ _ z fun j _ =>
      (differentiableAt_const 1).differentiableWithinAt.div (by fun_prop)
        (one_sub_I_mul_ne_zero (hb j).ne' (fun h => hb_ne j h.symm))
  · exact (differentiableAt_const 1).differentiableWithinAt.div (by fun_prop)
      (fun h => heps_ne (by linear_combination h))

private lemma differentiableOn_directIntegrandW {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    DifferentiableOn ℂ (directIntegrandW a b)
      (univ \ ↑((Finset.univ.image (fun i => (a i : ℂ)⁻¹)) ∪
        (Finset.univ.image (fun j => -(b j : ℂ)⁻¹)) ∪ {(0 : ℂ)})) := by
  rw [funext (directIntegrandW_def a b)]
  intro w hw
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, Finset.mem_singleton, true_and, not_or, not_exists] at hw
  rcases hw with ⟨⟨ha_ne, hb_ne⟩, h0_ne⟩
  refine DifferentiableWithinAt.mul (DifferentiableWithinAt.mul ?_ ?_) ?_
  · exact differentiableWithinAt_finset_prod Finset.univ _ _ w fun i _ =>
      (differentiableAt_const 1).differentiableWithinAt.div (by fun_prop)
        (by rw [sub_eq_add_neg, ← neg_mul]
            exact one_add_mul_ne_zero_of_eq (-(a i : ℂ)) (a i : ℂ)⁻¹
              (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ha i).ne'))
              (by rw [neg_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha i).ne'),
                    add_neg_cancel])
              (fun h => ha_ne i h.symm))
  · exact differentiableWithinAt_finset_prod Finset.univ _ _ w fun j _ =>
      (differentiableAt_const 1).differentiableWithinAt.div (by fun_prop)
        (one_add_mul_ne_zero_of_eq (b j : ℂ) (-(b j : ℂ)⁻¹)
          (Complex.ofReal_ne_zero.mpr (hb j).ne')
          (by rw [mul_neg, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hb j).ne'),
                add_neg_cancel])
          (fun h => hb_ne j h.symm))
  · exact (differentiableAt_const 1).differentiableWithinAt.div (by fun_prop) h0_ne

private lemma rectBoundary_regContourIntegrandT_eq {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 < ε) {R k : ℝ} (hR0 : 0 < R) (hk0 : 0 < k)
    (hk : ∀ i, (a i)⁻¹ < k) :
    ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary (-R : ℂ) (R + k * Complex.I)) t •
        regContourIntegrandT a b ε (Complex.rectBoundary (-R : ℂ) (R + k * Complex.I) t) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ,
          TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
  classical
  let z₀ : ℂ := (-R : ℂ)
  let w₀ : ℂ := (R : ℂ) + k * Complex.I
  let S_A : Finset ℂ := Finset.univ.image (fun i => Complex.I * (a i : ℂ)⁻¹)
  let S_B : Finset ℂ := Finset.univ.image (fun j => -Complex.I * (b j : ℂ)⁻¹)
  let U : Set ℂ := {z : ℂ | -ε / 2 < z.im} \ (↑S_B : Set ℂ)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).sdiff S_B.finite_toSet.isClosed
  have hU_sub : Rectangle z₀ w₀ ⊆ U := by
    intro z hz
    have him0 : 0 ≤ z.im := by
      have hz2 : z.im ∈ Icc (0 : ℝ) k := by simpa [z₀, w₀, uIcc_of_le hk0.le] using hz.2
      exact hz2.1
    refine ⟨by simp only [mem_ofPred_eq]; linarith, fun hzB => ?_⟩
    simp only [S_B, Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hzB
    obtain ⟨j, rfl⟩ := hzB
    have hneg : (-Complex.I * (b j : ℂ)⁻¹).im < 0 := by simp [inv_pos.mpr (hb j)]
    linarith
  have hdiff : DifferentiableOn ℂ (regContourIntegrandT a b ε) (U \ ↑S_A) := by
    refine (differentiableOn_regContourIntegrandT a b ha hb ε).mono fun z hz => ?_
    rcases hz with ⟨⟨hz_im, hzB⟩, hzA⟩
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
      Finset.mem_singleton, not_or]
    refine ⟨⟨hzA, hzB⟩, fun heps => ?_⟩
    have him_eq : z.im = -ε := by rw [heps]; simp
    simp only [mem_ofPred_eq] at hz_im; linarith
  have hSA_in : ∀ s ∈ S_A, s ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
    intro s hs; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨?_, ?_⟩ <;> simp [z₀, w₀, hR0, inv_pos.mpr (ha i), hk i]
  have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (↑S_A : Set ℂ) := by
    intro t _ htS
    have hint : Complex.rectBoundary z₀ w₀ t ∈ interior (Rectangle z₀ w₀) := by
      rw [Complex.interior_rectangle (by simp [z₀, w₀]; linarith) (by simp [z₀, w₀]; linarith)]
      exact hSA_in _ (Finset.mem_coe.mp htS)
    exact disjoint_left.1 disjoint_interior_frontier hint (Complex.rectBoundary_mem_frontier t)
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hdiff
    (fun s _ _ => meromorphicAt_regContourIntegrandT a b ε s)
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t _ => hU_sub (Complex.rectBoundary_mem_rectangle t))
    ((Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm) hoff
    (TauCeti.Contour.isNullHomologous_rectBoundary hU_sub)
  rw [hres]; congr 1
  exact Finset.sum_congr rfl fun s hs => by
    rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hSA_in s hs), one_mul]

private lemma norm_regContourIntegrandT_le {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ)
    {ε c R : ℝ} (hc : 0 < c) (hR : 0 < R) {z : ℂ}
    (ha_bd : ∀ i, c * R ≤ ‖1 + Complex.I * a i * z‖)
    (hb_bd : ∀ j, c * R ≤ ‖1 - Complex.I * b j * z‖)
    (hz_bd : R ≤ ‖z + Complex.I * ε‖) :
    ‖regContourIntegrandT a b ε z‖ ≤ c⁻¹ ^ (m + n) * R⁻¹ ^ (m + n + 1) := by
  have hcR : 0 < c * R := mul_pos hc hR
  rw [regContourIntegrandT, norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : (∏ i : Fin m, ‖1 / (1 + Complex.I * a i * z)‖) ≤ (c * R)⁻¹ ^ m := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_fin])
    rw [norm_div, norm_one, one_div]; exact inv_anti₀ hcR (ha_bd i)
  have h2 : (∏ j : Fin n, ‖1 / (1 - Complex.I * b j * z)‖) ≤ (c * R)⁻¹ ^ n := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_fin])
    rw [norm_div, norm_one, one_div]; exact inv_anti₀ hcR (hb_bd j)
  have h3 : ‖1 / (z + Complex.I * ε)‖ ≤ R⁻¹ := by
    rw [norm_div, norm_one, one_div]; exact inv_anti₀ hR hz_bd
  calc (∏ i : Fin m, ‖1 / (1 + Complex.I * a i * z)‖) *
        (∏ j : Fin n, ‖1 / (1 - Complex.I * b j * z)‖) * ‖1 / (z + Complex.I * ε)‖
      ≤ (c * R)⁻¹ ^ m * (c * R)⁻¹ ^ n * R⁻¹ := by gcongr
    _ = c⁻¹ ^ (m + n) * R⁻¹ ^ (m + n + 1) := by rw [mul_inv, mul_pow, mul_pow]; ring

private lemma realIntegral_regContourIntegrandT_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ t : ℝ, regContourIntegrandT a b ε t =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ,
          TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let c : ℝ := min
    (Finset.univ.inf' Finset.univ_nonempty fun i => a i / 2)
    (Finset.univ.inf' Finset.univ_nonempty fun j => b j)
  have hc_pos : 0 < c := lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => half_pos (ha i))
    ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ => hb j)
  have hca : ∀ i, c ≤ a i / 2 := fun i =>
    (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hcb : ∀ j, c ≤ b j := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun i => 2 / a i)
  have hMa : ∀ i, 2 / a i ≤ M := fun i =>
    (Finset.le_sup' (fun i => 2 / a i) (Finset.mem_univ i)).trans (le_max_right _ _)
  have h_rect_ev : ∀ᶠ R : ℝ in atTop,
      ((∫ x : ℝ in -R..R, regContourIntegrandT a b ε x) -
        (∫ x : ℝ in -R..R, regContourIntegrandT a b ε (x + R * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R, regContourIntegrandT a b ε (R + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R, regContourIntegrandT a b ε (-R + y * Complex.I))) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ,
          TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
    filter_upwards [eventually_gt_atTop M] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hRa : ∀ i, (a i)⁻¹ < R := fun i =>
      lt_of_lt_of_le (by rw [← one_div]; exact div_lt_div_of_pos_right (by norm_num) (ha i))
        ((hMa i).trans hR.le)
    let z₀ : ℂ := (-R : ℂ)
    let w₀ : ℂ := (R : ℂ) + R * Complex.I
    have hcont : ContinuousOn (regContourIntegrandT a b ε) (frontier (Rectangle z₀ w₀)) := by
      refine (differentiableOn_regContourIntegrandT a b ha hb ε).continuousOn.mono fun z hz => ?_
      have him0 : 0 ≤ z.im := by
        have hz2 : z.im ∈ Icc (0 : ℝ) R := by
          simpa [z₀, w₀, uIcc_of_le hR_pos.le] using
            ((isClosed_rectangle z₀ w₀).frontier_subset hz).2
        exact hz2.1
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, Finset.mem_singleton, true_and, not_or, not_exists]
      refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, fun heps => ?_⟩
      · have hint : Complex.I * (a i : ℂ)⁻¹ ∈ interior (Rectangle z₀ w₀) := by
          rw [Complex.interior_rectangle (by simp [z₀, w₀]; linarith)
            (by simp [z₀, w₀]; linarith)]
          refine ⟨?_, ?_⟩ <;> simp [z₀, w₀, hR_pos, inv_pos.mpr (ha i), hRa i]
        exact disjoint_left.1 disjoint_interior_frontier hint (hi ▸ hz)
      · have him_eq : z.im = -(b j)⁻¹ := by rw [← hj]; simp
        have hpos : 0 < (b j)⁻¹ := inv_pos.mpr (hb j)
        linarith
      · have him_eq : z.im = -ε := by rw [heps]; simp
        linarith
    have hint_rect := Complex.integral_rectBoundary hcont
    have h0 : ∀ x : ℝ, (x : ℂ) + (0 : ℝ) * Complex.I = x := fun x => by simp
    have hnegR : ((-R : ℝ) : ℂ) = -(R : ℂ) := by push_cast; rfl
    simp only [z₀, w₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_re, add_im, mul_im, zero_add, neg_im, neg_zero,
      smul_eq_mul] at hint_rect
    simp_rw [h0, hnegR] at hint_rect
    rw [← hint_rect]
    exact rectBoundary_regContourIntegrandT_eq a b ha hb hε hR_pos hR_pos hRa
  have hint_L1 : MeasureTheory.Integrable (fun t : ℝ => regContourIntegrandT a b ε t) := by
    refine (integrable_inv_one_add_I_prod hm hn a b ha hb hε).const_mul (-Complex.I) |>.congr
      (ae_of_all _ fun t => ?_)
    dsimp only
    have hrel : (ε : ℂ) - Complex.I * t = -Complex.I * ((t : ℂ) + Complex.I * ε) := by
      calc (ε : ℂ) - Complex.I * t
          = -(Complex.I * Complex.I) * ε - Complex.I * t := by
              rw [Complex.I_mul_I, neg_neg, one_mul]
        _ = -Complex.I * ((t : ℂ) + Complex.I * ε) := by ring
    simp only [regContourIntegrandT]
    calc -Complex.I * (((∏ i, 1 / (1 + Complex.I * a i * t)) *
          (∏ j, 1 / (1 - Complex.I * b j * t))) * (1 / ((ε : ℂ) - Complex.I * t)))
        = (-Complex.I * ((∏ i, 1 / (1 + Complex.I * a i * t)) *
            (∏ j, 1 / (1 - Complex.I * b j * t)))) /
            (-Complex.I * ((t : ℂ) + Complex.I * ε)) := by
          rw [hrel, mul_one_div, ← mul_div_assoc]
      _ = ((∏ i, 1 / (1 + Complex.I * a i * t)) * (∏ j, 1 / (1 - Complex.I * b j * t))) /
            ((t : ℂ) + Complex.I * ε) :=
          mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero)
      _ = ((∏ i, 1 / (1 + Complex.I * a i * t)) * (∏ j, 1 / (1 - Complex.I * b j * t))) *
            (1 / ((t : ℂ) + Complex.I * ε)) := by rw [mul_one_div]
  have hpow_tendsto :
      Tendsto (fun R : ℝ => c⁻¹ ^ (m' + 1 + (n' + 1)) * R⁻¹ ^ (m' + 1 + (n' + 1)))
        atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => c⁻¹ ^ (m' + 1 + (n' + 1)) * R⁻¹ ^ (m' + 1 + (n' + 1)))
        atTop (𝓝 (c⁻¹ ^ (m' + 1 + (n' + 1)) * (0 : ℝ) ^ (m' + 1 + (n' + 1)))) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow (m' + 1 + (n' + 1)))
    simpa [zero_pow (by positivity)] using h
  have hedge : ∀ (lo hi : ℝ → ℝ) (γ : ℝ → ℝ → ℂ) (k_len : ℝ)
      (hlen : ∀ R > M, |hi R - lo R| = k_len * R)
      (hbd_ev : ∀ R > M, ∀ t ∈ uIoc (lo R) (hi R),
        (∀ i, c * R ≤ ‖1 + Complex.I * a i * γ R t‖) ∧
        (∀ j, c * R ≤ ‖1 - Complex.I * b j * γ R t‖) ∧
        R ≤ ‖γ R t + Complex.I * ε‖),
      Tendsto (fun R : ℝ => ∫ t : ℝ in lo R..hi R, regContourIntegrandT a b ε (γ R t))
        atTop (𝓝 0) := by
    intro lo hi γ k_len hlen hbd_ev
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa [mul_assoc] using hpow_tendsto.const_mul k_len))
    filter_upwards [eventually_gt_atTop M] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      norm_regContourIntegrandT_le a b hc_pos hR_pos (hbd_ev R hR t ht).1
        (hbd_ev R hR t ht).2.1 (hbd_ev R hR t ht).2.2
    rw [hlen R hR] at hint_le
    refine hint_le.trans_eq ?_
    rw [show m'.succ + n'.succ = m' + 1 + (n' + 1) from rfl, pow_succ']
    calc c⁻¹ ^ (m' + 1 + (n' + 1)) * (R⁻¹ * R⁻¹ ^ (m' + 1 + (n' + 1))) * (k_len * R)
        = k_len * (c⁻¹ ^ (m' + 1 + (n' + 1)) * R⁻¹ ^ (m' + 1 + (n' + 1))) * (R * R⁻¹) := by
          ring
      _ = k_len * ((c ^ (m' + 1 + (n' + 1)))⁻¹ * (R ^ (m' + 1 + (n' + 1)))⁻¹) := by
          rw [mul_inv_cancel₀ hR_pos.ne', mul_one, inv_pow, inv_pow]
  have htop := hedge (fun R => -R) (fun R => R) (fun R x => x + R * Complex.I) 2
    (fun R hR => by
      rw [sub_neg_eq_add, ← two_mul,
        abs_of_pos (by linarith [lt_of_le_of_lt (by positivity) hR])])
    fun R hR x _ =>
      have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
      ⟨fun i => by
        have h2ai : 2 ≤ a i * R := by
          rw [mul_comm]; exact (div_le_iff₀ (ha i)).mp ((hMa i).trans hR.le)
        have hre : c * R ≤ |1 - a i * R| := by
          rw [abs_of_nonpos (by linarith)]
          linarith [mul_le_mul_of_nonneg_right (hca i) hR_pos.le]
        exact hre.trans (by
          simpa [sub_eq_add_neg, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] using
            Complex.abs_re_le_norm (1 + Complex.I * a i * (x + R * Complex.I))),
      fun j => by
        have hre : c * R ≤ |1 + b j * R| := by
          rw [abs_of_nonneg (by linarith [mul_nonneg (hb j).le hR_pos.le])]
          exact (mul_le_mul_of_nonneg_right (hcb j) hR_pos.le).trans (by linarith)
        exact hre.trans (by
          simpa [sub_re, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] using
            Complex.abs_re_le_norm (1 - Complex.I * b j * (x + R * Complex.I))),
      by
        have him : R ≤ |R + ε| := by rw [abs_of_pos (by linarith)]; linarith
        exact him.trans (by
          simpa [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] using
            Complex.abs_im_le_norm ((x : ℂ) + R * Complex.I + Complex.I * ε))⟩
  have hvert : ∀ (sign : ℝ), |sign| = 1 →
      Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..R,
        regContourIntegrandT a b ε (sign * R + y * Complex.I)) atTop (𝓝 0) := fun sign hsign =>
    hedge (fun _ => 0) (fun R => R) (fun R y => sign * R + y * Complex.I) 1
      (fun R hR => by rw [sub_zero, one_mul, abs_of_pos (lt_of_le_of_lt (by positivity) hR)])
      fun R hR y _ =>
        have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
        ⟨fun i => by
          have him : c * R ≤ |a i * (sign * R)| := by
            rw [abs_mul, abs_mul, hsign, one_mul, abs_of_pos (ha i), abs_of_pos hR_pos]
            linarith [mul_le_mul_of_nonneg_right (hca i) hR_pos.le, mul_pos (ha i) hR_pos]
          exact him.trans (by
            simpa [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] using
              Complex.abs_im_le_norm (1 + Complex.I * a i * (sign * R + y * Complex.I))),
        fun j => by
          have him : c * R ≤ |-(b j * (sign * R))| := by
            rw [abs_neg, abs_mul, abs_mul, hsign, one_mul, abs_of_pos (hb j), abs_of_pos hR_pos]
            exact mul_le_mul_of_nonneg_right (hcb j) hR_pos.le
          exact him.trans (by
            simpa [sub_im, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] using
              Complex.abs_im_le_norm (1 - Complex.I * b j * (sign * R + y * Complex.I))),
        by
          have hre : R ≤ |sign * R| := by rw [abs_mul, hsign, one_mul, abs_of_pos hR_pos]
          exact hre.trans (by
            simpa [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im] using
              Complex.abs_re_le_norm ((sign * R : ℂ) + y * Complex.I + Complex.I * ε))⟩
  have hsum_tendsto :
      Tendsto (fun R : ℝ =>
        (∫ x : ℝ in -R..R, regContourIntegrandT a b ε x) -
        (∫ x : ℝ in -R..R, regContourIntegrandT a b ε (x + R * Complex.I)) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R, regContourIntegrandT a b ε (R + y * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..R, regContourIntegrandT a b ε (-R + y * Complex.I)))
      atTop (𝓝 (∫ t : ℝ, regContourIntegrandT a b ε t)) := by
    have hlim :=
      (((intervalIntegral_tendsto_integral hint_L1 tendsto_neg_atTop_atBot tendsto_id).sub
        htop).add ((tendsto_const_nhds (x := Complex.I)).mul
          (by simpa [one_mul] using hvert 1 (by simp)))).sub
        ((tendsto_const_nhds (x := Complex.I)).mul
          (by simpa [neg_one_mul] using hvert (-1) (by simp)))
    simpa only [id_eq, sub_zero, mul_zero, add_zero] using hlim
  exact tendsto_nhds_unique hsum_tendsto
    (tendsto_const_nhds.congr' (h_rect_ev.mono fun _ h => h.symm))

/-- Rectangular contour-integral representation of the regularized `(m + n + 1)`-fold
convolution at `0`: for any half-width `R > 0` and any height `k` exceeding all inverse speeds
`(a i)⁻¹`, the rescaled regularized convolution equals `-(1 / (2 * π * I))` times the contour
integral of the regularized rational integrand around `Complex.rectBoundary (-R) (R + k * I)`. -/
theorem regularizedConv_eq_rectBoundary {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 < ε) {R k : ℝ} (hR : 0 < R) (hk : ∀ i, (a i)⁻¹ < k) :
    ((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
      iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
        List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]) 0 =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in (0 : ℝ)..4,
          deriv (Complex.rectBoundary (-R : ℂ) (R + k * Complex.I)) t •
            ((∏ i, 1 / (1 + Complex.I * a i *
                Complex.rectBoundary (-R : ℂ) (R + k * Complex.I) t)) *
              (∏ j, 1 / (1 - Complex.I * b j *
                Complex.rectBoundary (-R : ℂ) (R + k * Complex.I) t)) *
              (1 / (Complex.rectBoundary (-R : ℂ) (R + k * Complex.I) t +
                Complex.I * ε))) := by
  have hk0 : 0 < k := (inv_pos.mpr (ha ⟨0, hm⟩)).trans (hk ⟨0, hm⟩)
  rw [regularizedConv_eq_realIntegral hm hn a b ha hb hε]
  congr 1
  change (∫ t : ℝ, regContourIntegrandT a b ε t) =
    ∫ t in (0 : ℝ)..4, deriv (Complex.rectBoundary (-R : ℂ) (R + k * Complex.I)) t •
      regContourIntegrandT a b ε (Complex.rectBoundary (-R : ℂ) (R + k * Complex.I) t)
  rw [realIntegral_regContourIntegrandT_eq hm hn a b ha hb hε,
    rectBoundary_regContourIntegrandT_eq a b ha hb hε hR hk0 hk]

private lemma tendsto_residue_regContourIntegrandT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {p : ℂ} (hp : p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ) :
    Tendsto (fun ε : ℝ => TauCeti.Contour.residue (regContourIntegrandT a b ε) p)
      (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.Contour.residue (directIntegrandT a b) p)) := by
  classical
  let S_A : Finset ℂ := Finset.univ.image (fun i => Complex.I * (a i : ℂ)⁻¹)
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hp
  set p : ℂ := Complex.I * (a i₀ : ℂ)⁻¹
  have hp_im : 0 < p.im := by simp [p, inv_pos.mpr (ha i₀)]
  let S_other : Finset ℂ := S_A.erase p
  obtain ⟨r, hr_pos, hr_im, hr_sep⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r ≤ p.im ∧
      ∀ q ∈ S_A, q ≠ p → 3 * r ≤ dist q p := by
    by_cases hne : S_other.Nonempty
    · refine ⟨min (p.im / 3) ((S_other.inf' hne fun q => dist q p) / 3),
        lt_min (by linarith) (div_pos ((Finset.lt_inf'_iff hne).2 fun q hq =>
          dist_pos.mpr (Finset.ne_of_mem_erase hq)) (by norm_num)),
        by linarith [min_le_left (p.im / 3) ((S_other.inf' hne fun q => dist q p) / 3)],
        fun q hq hqp => ?_⟩
      linarith [min_le_right (p.im / 3) ((S_other.inf' hne fun q => dist q p) / 3),
        Finset.inf'_le (fun q => dist q p) (Finset.mem_erase.mpr ⟨hqp, hq⟩)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨p.im / 3, by linarith, by linarith, fun q hq hqp =>
        absurd (hne ▸ Finset.mem_erase.mpr ⟨hqp, hq⟩) (Finset.notMem_empty q)⟩
  have him_ball : ∀ z ∈ Metric.ball p (2 * r), p.im / 3 < z.im := fun z hz => by
    have habs : |z.im - p.im| ≤ dist z p := by
      simpa [Complex.dist_eq, sub_im] using Complex.abs_im_le_norm (z - p)
    have h1 := (abs_lt.mp (habs.trans_lt (Metric.mem_ball.mp hz))).1
    have h3 : 3 * (p.im - z.im) < 6 * r := by linarith
    linarith
  have hcircle_eq : ∀ ε : ℝ, 0 ≤ ε →
      ∮ z in C(p, r), regContourIntegrandT a b ε z =
        2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
    intro ε hε
    let U_p : Set ℂ := Metric.ball p (2 * r)
    have hCU : TauCeti.Contour.Cycle.IsIn (TauCeti.Contour.circleCycle p r) U_p := by
      rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle,
        abs_of_pos hr_pos]
      intro z hz; rw [Metric.mem_ball, Metric.mem_sphere.mp hz]; linarith
    have hnull :
        TauCeti.Contour.Cycle.IsNullHomologous (TauCeti.Contour.circleCycle p r) U_p := by
      rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
      intro z hz; rw [Metric.mem_ball, not_lt] at hz
      exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr_pos.le
        (by linarith)
    have hoff : ∀ s ∈ ({p} : Finset ℂ),
        s ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle p r) := by
      intro s hs; rw [Finset.mem_singleton.mp hs, TauCeti.Contour.Cycle.trace_circleCycle,
        Metric.mem_sphere, dist_self]; exact (abs_ne_zero.mpr hr_pos.ne').symm
    have hdiff :
        DifferentiableOn ℂ (regContourIntegrandT a b ε) (U_p \ ↑({p} : Finset ℂ)) := by
      refine (differentiableOn_regContourIntegrandT a b ha hb ε).mono fun z hz => ?_
      rw [Set.mem_sdiff, Finset.coe_singleton, Set.mem_singleton_iff] at hz
      have hdist : dist z p < 2 * r := Metric.mem_ball.mp hz.1
      have him_pos : p.im / 3 < z.im := him_ball z hz.1
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, Finset.mem_singleton, true_and, not_or, not_exists]
      refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, fun heps => ?_⟩
      · by_cases hqp : Complex.I * (a i : ℂ)⁻¹ = p
        · exact hz.2 (hi.symm.trans hqp)
        · have h3r := hr_sep _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hqp
          rw [hi] at h3r; linarith
      · have him_eq : z.im = -(b j)⁻¹ := by rw [← hj]; simp
        have hpos : 0 < (b j)⁻¹ := inv_pos.mpr (hb j)
        linarith
      · have him_eq : z.im = -ε := by rw [heps]; simp
        linarith
    have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
      Metric.isOpen_ball hdiff (fun s _ _ => meromorphicAt_regContourIntegrandT a b ε s)
      hCU hoff hnull
    rw [TauCeti.Contour.Cycle.integral_circleCycle, Finset.sum_singleton,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr_pos),
      one_mul] at hres
    exact hres
  have hint_tendsto :
      Tendsto (fun ε : ℝ => ∮ z in C(p, r), regContourIntegrandT a b ε z)
        (𝓝[>] (0 : ℝ)) (𝓝 (∮ z in C(p, r), directIntegrandT a b z)) := by
    simp_rw [circleIntegral]
    let g₀ : ℂ → ℂ := fun z =>
      (∏ i, 1 / (1 + Complex.I * a i * z)) * (∏ j, 1 / (1 - Complex.I * b j * z))
    have hg₀_cont : ContinuousOn g₀ (sphere p r) :=
      ContinuousOn.mul
        (continuousOn_finsetProd Finset.univ fun i _ =>
          continuousOn_const.div (by fun_prop) fun z hz =>
            one_add_I_mul_ne_zero (ha i).ne' fun hzp => by
              have hdist : dist z p < 2 * r := by rw [Metric.mem_sphere.mp hz]; linarith
              by_cases hqp : Complex.I * (a i : ℂ)⁻¹ = p
              · have hr0 : r = 0 := by rw [← Metric.mem_sphere.mp hz, hzp.trans hqp, dist_self]
                linarith
              · have h3r := hr_sep _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hqp
                rw [← hzp] at h3r; linarith)
        (continuousOn_finsetProd Finset.univ fun j _ =>
          continuousOn_const.div (by fun_prop) fun z hz =>
            one_sub_I_mul_ne_zero (hb j).ne' fun hzj => by
              have him_pos := him_ball z
                (by rw [Metric.mem_ball, Metric.mem_sphere.mp hz]; linarith)
              have him_eq : z.im = -(b j)⁻¹ := by rw [hzj]; simp
              have hpos : 0 < (b j)⁻¹ := inv_pos.mpr (hb j)
              linarith)
    have hderiv_cont : Continuous (deriv (circleMap p r)) := by
      rw [funext (deriv_circleMap p r)]; fun_prop
    have hcomp_cont : ContinuousOn
        (fun θ : ℝ => ‖deriv (circleMap p r) θ * g₀ (circleMap p r θ)‖)
        (Icc 0 (2 * Real.pi)) :=
      (hderiv_cont.mul (hg₀_cont.comp_continuous (continuous_circleMap p r)
        fun θ => circleMap_mem_sphere p hr_pos.le θ)).norm.continuousOn
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => K * (p.im / 3)⁻¹) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont_ε : ContinuousOn (regContourIntegrandT a b ε) (sphere p r) :=
        hg₀_cont.mul (continuousOn_const.div (by fun_prop) fun z hz h => by
          have him_pos := him_ball z
            (by rw [Metric.mem_ball, Metric.mem_sphere.mp hz]; linarith)
          have him := congrArg Complex.im h; simp at him; linarith [hε.out])
      rw [uIoc_of_le Real.two_pi_pos.le]
      exact hderiv_cont.aestronglyMeasurable.smul
        (hcont_ε.circleIntegrable hr_pos.le).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with θ hθ
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      have hK_θ : ‖deriv (circleMap p r) θ * g₀ (circleMap p r θ)‖ ≤ K := by
        simpa [Real.norm_eq_abs, abs_norm] using hK θ (Ioc_subset_Icc_self hθ)
      have him_pos := him_ball (circleMap p r θ)
        (by rw [Metric.mem_ball]; simp [circleMap, abs_of_pos hr_pos]; linarith)
      have hden : p.im / 3 ≤ ‖circleMap p r θ + Complex.I * ε‖ := by
        have him_le := Complex.abs_im_le_norm (circleMap p r θ + Complex.I * ε)
        have him_val : (circleMap p r θ + Complex.I * ε).im = (circleMap p r θ).im + ε := by
          simp
        rw [him_val, abs_of_pos (by linarith [hε.out])] at him_le
        linarith [hε.out]
      have hreg_eq : deriv (circleMap p r) θ • regContourIntegrandT a b ε (circleMap p r θ) =
          (deriv (circleMap p r) θ * g₀ (circleMap p r θ)) *
            (1 / (circleMap p r θ + Complex.I * ε)) := by
        simp only [regContourIntegrandT, g₀, smul_eq_mul]; ring
      rw [hreg_eq, norm_mul, norm_div, norm_one, one_div]
      exact mul_le_mul hK_θ (inv_anti₀ (by linarith) hden) (inv_nonneg.mpr (norm_nonneg _))
        ((norm_nonneg _).trans hK_θ)
    · filter_upwards with θ _
      have hne0 : circleMap p r θ ≠ 0 := by
        have him_pos := him_ball (circleMap p r θ)
          (by rw [Metric.mem_ball]; simp [circleMap, abs_of_pos hr_pos]; linarith)
        intro h0; rw [h0, zero_im] at him_pos; linarith
      have hc : ContinuousWithinAt
          (fun ε : ℝ => circleMap p r θ + Complex.I * (ε : ℂ)) (Ioi 0) 0 :=
        (by fun_prop :
          Continuous fun ε : ℝ => circleMap p r θ + Complex.I * (ε : ℂ)).continuousWithinAt
      have hc' : Tendsto (fun ε : ℝ => circleMap p r θ + Complex.I * (ε : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 (circleMap p r θ)) := by
        simpa using (hc.tendsto : Tendsto _ (𝓝[>] (0 : ℝ)) _)
      have hdiv : Tendsto (fun ε : ℝ => (1 : ℂ) / (circleMap p r θ + Complex.I * (ε : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℂ) / circleMap p r θ)) :=
        tendsto_const_nhds.div hc' hne0
      have hmul : Tendsto (fun ε : ℝ => deriv (circleMap p r) θ * g₀ (circleMap p r θ) *
          ((1 : ℂ) / (circleMap p r θ + Complex.I * (ε : ℂ))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (deriv (circleMap p r) θ * g₀ (circleMap p r θ) *
            ((1 : ℂ) / circleMap p r θ))) :=
        tendsto_const_nhds.mul hdiv
      have hrhs : deriv (circleMap p r) θ * g₀ (circleMap p r θ) *
          ((1 : ℂ) / circleMap p r θ) =
          deriv (circleMap p r) θ • directIntegrandT a b (circleMap p r θ) := by
        simp only [directIntegrandT_def, g₀, smul_eq_mul, mul_assoc]
      rw [hrhs] at hmul
      refine hmul.congr' (Eventually.of_forall fun ε => ?_)
      simp only [regContourIntegrandT, g₀, smul_eq_mul]; ring
  have hres0 := hcircle_eq 0 le_rfl
  have hcont0 : directIntegrandT a b = regContourIntegrandT a b 0 := by
    ext t; simp [directIntegrandT_def, regContourIntegrandT]
  rw [← hcont0] at hres0
  have htend_mul :
      Tendsto (fun ε : ℝ => 2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (regContourIntegrandT a b ε) p)
        (𝓝[>] (0 : ℝ))
        (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.residue (directIntegrandT a b) p)) := by
    rw [← hres0]
    refine hint_tendsto.congr' (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_)
    dsimp only; rw [← hcircle_eq ε hε.le]
  have hmul_eq : (fun ε : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (2 * (Real.pi : ℂ) * Complex.I *
        TauCeti.Contour.residue (regContourIntegrandT a b ε) p)) =
      fun ε : ℝ => TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
    ext ε; rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have hlim_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue (directIntegrandT a b) p) =
      TauCeti.Contour.residue (directIntegrandT a b) p := by
    rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have htend := htend_mul.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  rw [hmul_eq, hlim_eq] at htend
  exact htend

private lemma scatteringWinProb_eq_neg_sum_residueT_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -∑ p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ,
        TauCeti.Contour.residue (directIntegrandT a b) p := by
  have hprob : (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      (rescaledExpWinIntegral a b : ℂ) := by
    rw [scatteringWinProb_ofFn_eq_hypercubeWinVolume (Or.inl hm) a b ha hb,
      hypercubeWinVolume_eq_expWinIntegral a b,
      expWinIntegral_eq_rescaledExpWinIntegral a b ha hb]
  rw [hprob, rescaledExpWinIntegral_eq_iteratedConv a b ha hb]
  let S_A : Finset ℂ := Finset.univ.image (fun i => Complex.I * (a i : ℂ)⁻¹)
  have h_eq_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
        iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
          List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]) 0 =
      -∑ p ∈ S_A, TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [regularizedConv_eq_realIntegral hm hn a b ha hb hε.out]
    have hint_eq :
        (∫ t : ℝ, (∏ i, 1 / (1 + Complex.I * a i * t)) *
          (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / ((t : ℂ) + Complex.I * ε))) =
        ∫ t : ℝ, regContourIntegrandT a b ε t := rfl
    rw [hint_eq, realIntegral_regContourIntegrandT_eq hm hn a b ha hb hε.out]
    symm
    calc -∑ p ∈ S_A, TauCeti.Contour.residue (regContourIntegrandT a b ε) p
        = -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)) *
            ∑ p ∈ S_A, TauCeti.Contour.residue (regContourIntegrandT a b ε) p := by
          rw [inv_mul_cancel₀ Complex.two_pi_I_ne_zero, neg_one_mul]
      _ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (2 * (Real.pi : ℂ) * Complex.I *
              ∑ p ∈ S_A, TauCeti.Contour.residue (regContourIntegrandT a b ε) p) := by
          rw [one_div]; ring
  have hmeas_H : Measurable heavisideNeg := by
    rw [show heavisideNeg = fun x => if x < 0 then (1 : ℂ) else 0 from funext heavisideNeg_def]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hlhs_tendsto :
      Tendsto (fun ε : ℝ =>
        ((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
          iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
            List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]) 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((∏ i, a i : ℝ) : ℂ)⁻¹ * ((∏ j, b j : ℝ) : ℂ)⁻¹ *
          iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
            List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNeg]) 0)) := by
    refine tendsto_const_nhds.mul ?_
    rw [iteratedConv_ab_eq_prod_integral a b ha hb heavisideNeg hmeas_H 1
      (fun z => by by_cases hz : z < 0 <;> simp [hz, not_lt.mp])]
    have hconv_eq : ∀ {ε : ℝ}, 0 < ε →
        iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
          List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]) 0 =
        ∫ p : (Fin m → ℝ) × (Fin n → ℝ),
          (∏ i, piecewisePosExp (a i) (p.1 i)) * (∏ j, piecewiseNegExp (b j) (p.2 j)) *
            heavisideNegReg ε (-(∑ i, p.1 i + ∑ j, p.2 j)) := fun {ε} hε =>
      iteratedConv_ab_eq_prod_integral a b ha hb (heavisideNegReg ε)
        (by rw [funext (heavisideNegReg_def ε)]
            exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const) 1
        (fun z => by
          by_cases hz : z < 0
          · rw [heavisideNegReg_of_neg hz, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hε.le hz.le
          · rw [heavisideNegReg_of_nonneg (not_lt.mp hz), norm_zero]; exact zero_le_one)
    have hconv_ev :
        (fun ε : ℝ => iteratedConv (List.ofFn (fun i => piecewisePosExp (a i)) ++
          List.ofFn (fun j => piecewiseNegExp (b j)) ++ [heavisideNegReg ε]) 0) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => ∫ p : (Fin m → ℝ) × (Fin n → ℝ),
          (∏ i, piecewisePosExp (a i) (p.1 i)) * (∏ j, piecewiseNegExp (b j) (p.2 j)) *
            heavisideNegReg ε (-(∑ i, p.1 i + ∑ j, p.2 j))) :=
      Eventually.mono self_mem_nhdsWithin fun ε hε => hconv_eq hε
    rw [tendsto_congr' hconv_ev]
    let bound : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p =>
      (∏ i, ‖piecewisePosExp (a i) (p.1 i)‖) * (∏ j, ‖piecewiseNegExp (b j) (p.2 j)‖)
    have hbound_int : MeasureTheory.Integrable bound :=
      (integrable_fin_prod (fun i => fun x => ‖piecewisePosExp (a i) x‖)
        (fun i => (integrable_piecewisePosExp (ha i)).norm)).mul_prod
        (integrable_fin_prod (fun j => fun y => ‖piecewiseNegExp (b j) y‖)
          (fun j => (integrable_piecewiseNegExp (hb j)).norm))
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have ha_int := integrable_fin_prod _ (fun i => integrable_piecewisePosExp (ha i))
      have hb_int := integrable_fin_prod _ (fun j => integrable_piecewiseNegExp (hb j))
      have hH_meas : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
          heavisideNegReg ε (-(∑ i, p.1 i + ∑ j, p.2 j))) := by
        have h1 : Measurable (heavisideNegReg ε) := by
          rw [funext (heavisideNegReg_def ε)]
          exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
        exact h1.comp ((Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).comp measurable_fst).add
          (Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).comp measurable_snd)).neg
      exact (ha_int.mul_prod hb_int).1.mul hH_meas.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with p
      rw [norm_mul, norm_mul, norm_prod, norm_prod]
      have hH_le : ‖heavisideNegReg ε (-(∑ i, p.1 i + ∑ j, p.2 j))‖ ≤ 1 := by
        by_cases hz : -(∑ i, p.1 i + ∑ j, p.2 j) < 0
        · rw [heavisideNegReg_of_neg hz, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonneg_of_nonpos hε.out.le hz.le
        · rw [heavisideNegReg_of_nonneg (not_lt.mp hz), norm_zero]; exact zero_le_one
      exact mul_le_of_le_one_right (by positivity) hH_le
    · filter_upwards with p
      by_cases hz : -(∑ i, p.1 i + ∑ j, p.2 j) < 0
      · simp_rw [heavisideNegReg_of_neg hz, heavisideNeg_of_neg hz]
        have hc : Continuous (fun ε : ℝ =>
            ((Real.exp (ε * -(∑ i, p.1 i + ∑ j, p.2 j)) : ℝ) : ℂ)) := by fun_prop
        have hlim_exp : Tendsto (fun ε : ℝ =>
            ((Real.exp (ε * -(∑ i, p.1 i + ∑ j, p.2 j)) : ℝ) : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
          simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
        simpa using tendsto_const_nhds.mul hlim_exp
      · simp_rw [heavisideNegReg_of_nonneg (not_lt.mp hz), heavisideNeg_of_nonneg (not_lt.mp hz),
          mul_zero]; exact tendsto_const_nhds
  have hrhs_tendsto :
      Tendsto (fun ε : ℝ => -∑ p ∈ S_A, TauCeti.Contour.residue (regContourIntegrandT a b ε) p)
        (𝓝[>] (0 : ℝ))
        (𝓝 (-∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandT a b) p)) :=
    Tendsto.neg (tendsto_finsetSum S_A fun p hp =>
      tendsto_residue_regContourIntegrandT a b ha hb hp)
  exact tendsto_nhds_unique hlhs_tendsto
    (hrhs_tendsto.congr' (h_eq_ev.mono fun _ h => h.symm))

/-! ### Residue-Sum, Cycle, and Circle Contour Representations -/

private lemma residue_directIntegrandW_eq {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (p : ℂ) :
    TauCeti.Contour.residue (directIntegrandW a b) p =
      TauCeti.Contour.residue (directIntegrandT a b) (Complex.I * p) := by
  have heq : directIntegrandW a b =
      fun w => Complex.I * directIntegrandT a b (Complex.I * w) :=
    funext fun w => (I_mul_directIntegrandT_I_mul a b w).symm
  rw [heq, TauCeti.Contour.residue_const_mul,
    TauCeti.Contour.residue_comp_const_mul (directIntegrandT a b) Complex.I p, inv_I]
  ring_nf; simp

private lemma sum_residueW_eq_sum_residueT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    (∑ p ∈ Finset.image (fun i => (a i : ℂ)⁻¹) Finset.univ,
        TauCeti.Contour.residue (directIntegrandW a b) p) =
      ∑ p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ,
        TauCeti.Contour.residue (directIntegrandT a b) p := by
  classical
  have him : Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ =
      (Finset.image (fun i => (a i : ℂ)⁻¹) Finset.univ).image (Complex.I * ·) := by
    rw [Finset.image_image]; rfl
  rw [him, Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ Complex.I_ne_zero h)]
  exact Finset.sum_congr rfl fun p _ => residue_directIntegrandW_eq a b p

private lemma sum_residueW_of_n_zero {m : ℕ} (hm : 0 < m)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    -∑ p ∈ Finset.image (fun i => (a i : ℂ)⁻¹) Finset.univ,
        TauCeti.Contour.residue (directIntegrandW a finZeroElim) p = 1 := by
  classical
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let S_W : Finset ℂ := Finset.univ.image (fun i => (a i : ℂ)⁻¹)
  let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun i => 2 / a i)
  have hMa : ∀ i, 2 / a i ≤ M := fun i =>
    (Finset.le_sup' (fun i => 2 / a i) (Finset.mem_univ i)).trans (le_max_right _ _)
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => a i / 2
  have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => half_pos (ha i)
  have hca : ∀ i, c ≤ a i / 2 := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hres0 : TauCeti.Contour.residue (directIntegrandW a finZeroElim) 0 = 1 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (meromorphicAt_directIntegrandW a _ 0) ?_
    have hlim : Tendsto (fun w : ℂ => ∏ i, (1 : ℂ) / (1 - a i * w)) (𝓝[≠] 0) (𝓝 1) := by
      have hc_cont : ContinuousAt (fun w : ℂ => ∏ i, (1 : ℂ) / (1 - a i * w)) 0 :=
        tendsto_finsetProd Finset.univ fun i _ =>
          continuousAt_const.div (by fun_prop) (by simp)
      simpa using hc_cont.continuousWithinAt.tendsto
    refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun w hw => ?_)
    have hw0 : w ≠ 0 := by simpa using hw
    have hb0 :
        (∏ j : Fin 0, (1 : ℂ) / (1 + (((finZeroElim : Fin 0 → ℝ) j : ℝ) : ℂ) * w)) = 1 :=
      Fin.prod_univ_zero _
    simp only [directIntegrandW_def, hb0, mul_one, sub_zero]
    field_simp
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  have hbig : ∀ᶠ R : ℝ in atTop,
      ∮ w in C(0, R), directIntegrandW a finZeroElim w =
        2 * (Real.pi : ℂ) * Complex.I *
          (1 + ∑ p ∈ S_W, TauCeti.Contour.residue (directIntegrandW a finZeroElim) p) := by
    filter_upwards [eventually_gt_atTop M] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hRa : ∀ i, (a i)⁻¹ < R := fun i =>
      lt_of_lt_of_le (by rw [← one_div]; exact div_lt_div_of_pos_right (by norm_num) (ha i))
        ((hMa i).trans hR.le)
    let S : Finset ℂ := S_W ∪ {(0 : ℂ)}
    have hoff : ∀ s ∈ S, s ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle 0 R) := by
      intro s hs
      rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere, dist_zero_right,
        abs_of_pos hR_pos]
      simp only [S, S_W, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        Finset.mem_singleton, true_and] at hs
      rcases hs with ⟨i, rfl⟩ | rfl
      · rw [← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.mpr (ha i)).le]
        exact (hRa i).ne
      · simpa using hR_pos.ne
    have hdiff : DifferentiableOn ℂ (directIntegrandW a finZeroElim) (univ \ ↑S) :=
      (differentiableOn_directIntegrandW a finZeroElim ha (fun j => j.elim0)).mono
        fun w hw => by simpa [S, S_W] using hw
    have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous isOpen_univ hdiff
      (fun s _ _ => meromorphicAt_directIntegrandW a _ s)
      (TauCeti.Contour.Cycle.isIn_iff.mpr (subset_univ _)) hoff
      (TauCeti.Contour.Cycle.isNullHomologous_univ _)
    rw [TauCeti.Contour.Cycle.integral_circleCycle] at hres
    have hdisj : Disjoint S_W {(0 : ℂ)} := by
      rw [Finset.disjoint_singleton_right]
      simp only [S_W, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ha i).ne') hi
    rw [hres, Finset.sum_union hdisj, Finset.sum_singleton,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hR_pos),
      one_mul, hres0, add_comm]
    congr 2
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    have hlt : dist ((a i : ℂ)⁻¹) 0 < R := by
      rw [dist_zero_right, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.mpr (ha i)).le]
      exact hRa i
    rw [TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt, one_mul]
  have htend0 : Tendsto (fun R : ℝ => ∮ w in C(0, R), directIntegrandW a finZeroElim w)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => 2 * Real.pi * (c⁻¹ ^ (m' + 1) * R⁻¹ ^ (m' + 1)))
        atTop (𝓝 (2 * Real.pi * (c⁻¹ ^ (m' + 1) * (0 : ℝ) ^ (m' + 1)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow (m' + 1)))
    rw [zero_pow (Nat.succ_ne_zero m'), mul_zero, mul_zero] at hpow
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow)
    filter_upwards [eventually_gt_atTop M] with R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hbd : ∀ w ∈ sphere (0 : ℂ) R,
        ‖directIntegrandW a finZeroElim w‖ ≤ c⁻¹ ^ (m' + 1) * R⁻¹ ^ (m' + 1 + 1) := by
      intro w hw
      have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      have hb0 :
          (∏ j : Fin 0, (1 : ℂ) / (1 + (((finZeroElim : Fin 0 → ℝ) j : ℝ) : ℂ) * w)) = 1 :=
        Fin.prod_univ_zero _
      rw [directIntegrandW_def, hb0, mul_one, norm_mul, norm_prod]
      have h1 : (∏ i : Fin (m' + 1), ‖1 / (1 - a i * w)‖) ≤ (c * R)⁻¹ ^ (m' + 1) := by
        calc (∏ i : Fin (m' + 1), ‖1 / (1 - a i * w)‖)
            ≤ ∏ _i : Fin (m' + 1), (c * R)⁻¹ := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
              rw [norm_div, norm_one, one_div]
              have h2ai : 2 ≤ a i * R := by
                rw [mul_comm]; exact (div_le_iff₀ (ha i)).mp ((hMa i).trans hR.le)
              have hsub : c * R ≤ ‖1 - (a i : ℂ) * w‖ := by
                have hle : ‖(a i : ℂ) * w‖ - ‖(1 : ℂ)‖ ≤ ‖1 - (a i : ℂ) * w‖ :=
                  (norm_sub_norm_le _ _).trans (by rw [norm_sub_rev])
                have hnorm_aw : ‖(a i : ℂ) * w‖ = a i * R := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha i), hw_norm]
                rw [hnorm_aw, norm_one] at hle
                linarith [mul_le_mul_of_nonneg_right (hca i) hR_pos.le]
              exact inv_anti₀ (mul_pos hc_pos hR_pos) hsub
          _ = (c * R)⁻¹ ^ (m' + 1) := by simp
      have h2 : ‖(1 : ℂ) / w‖ = R⁻¹ := by rw [norm_div, norm_one, hw_norm, one_div]
      calc (∏ i : Fin (m' + 1), ‖(1 : ℂ) / (1 - a i * w)‖) * ‖(1 : ℂ) / w‖
          ≤ (c * R)⁻¹ ^ (m' + 1) * R⁻¹ := mul_le_mul h1 h2.le (norm_nonneg _) (by positivity)
        _ = c⁻¹ ^ (m' + 1) * R⁻¹ ^ (m' + 1 + 1) := by rw [mul_inv, mul_pow]; ring
    have hci := circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hbd
    have hR_pow : R * R⁻¹ ^ (m' + 1 + 1) = R⁻¹ ^ (m' + 1) := by
      rw [pow_succ']; field_simp [hR_pos.ne']
    calc ‖∮ z in C(0, R), directIntegrandW a finZeroElim z‖
        ≤ 2 * Real.pi * R * (c⁻¹ ^ (m' + 1) * R⁻¹ ^ (m' + 1 + 1)) := hci
      _ = 2 * Real.pi * (c⁻¹ ^ (m' + 1) * (R * R⁻¹ ^ (m' + 1 + 1))) := by ring
      _ = 2 * Real.pi * (c⁻¹ ^ (m' + 1) * R⁻¹ ^ (m' + 1)) := by rw [hR_pow]
  have hconst_eq : 2 * (Real.pi : ℂ) * Complex.I *
      (1 + ∑ p ∈ S_W, TauCeti.Contour.residue (directIntegrandW a finZeroElim) p) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hbig.mono fun _ h => h.symm)) htend0
  have hsum0 := (mul_eq_zero.mp hconst_eq).resolve_left Complex.two_pi_I_ne_zero
  exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum0)

/-- Negative sum of the residues of `directIntegrandT a b` over the distinct upper-half-plane
`a`-poles `I * (a i)⁻¹` equals `scatteringWinProb (List.ofFn a) (List.ofFn b)`. -/
theorem scatteringWinProb_eq_neg_sum_residueT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -∑ p ∈ Finset.image (fun i => Complex.I * (a i : ℂ)⁻¹) Finset.univ,
        TauCeti.Contour.residue (directIntegrandT a b) p := by
  classical
  rcases m with _ | m'
  · rw [Subsingleton.elim a finZeroElim, List.ofFn_zero, scatteringWinProb_nil_left]; simp
  · rcases n with _ | n'
    · rw [Subsingleton.elim b finZeroElim, List.ofFn_succ, List.ofFn_zero,
        scatteringWinProb_cons_nil, ← sum_residueW_eq_sum_residueT]
      simpa using (sum_residueW_of_n_zero (Nat.succ_pos m') a ha).symm
    · exact scatteringWinProb_eq_neg_sum_residueT_of_pos (Nat.succ_pos m') (Nat.succ_pos n')
        a b ha hb

/-- Negative sum of the residues of `directIntegrandW a b` over the distinct positive real
`a`-poles `(a i)⁻¹` equals `scatteringWinProb (List.ofFn a) (List.ofFn b)`. -/
theorem scatteringWinProb_eq_neg_sum_residueW {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -∑ p ∈ Finset.image (fun i => (a i : ℂ)⁻¹) Finset.univ,
        TauCeti.Contour.residue (directIntegrandW a b) p := by
  rw [sum_residueW_eq_sum_residueT, scatteringWinProb_eq_neg_sum_residueT a b ha hb]

private lemma cycleIntegral_eq_of_poles (f : ℂ → ℂ) (S_A S_B : Finset ℂ)
    (hdiff : DifferentiableOn ℂ f (univ \ ↑(S_A ∪ S_B ∪ {(0 : ℂ)})))
    (hmero : ∀ s, MeromorphicAt f s)
    (hdisj_AB : Disjoint S_A S_B) (h0_A : (0 : ℂ) ∉ S_A) (h0_B : (0 : ℂ) ∉ S_B)
    (Γ : TauCeti.Contour.Cycle)
    (hA_avoid : ∀ s ∈ S_A, s ∉ TauCeti.Contour.Cycle.trace Γ)
    (h0_avoid : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace Γ)
    (hB_avoid : ∀ s ∈ S_B, s ∉ TauCeti.Contour.Cycle.trace Γ)
    (hA_wind : ∀ s ∈ S_A, TauCeti.Contour.Cycle.windingNumber s Γ = 1)
    (h0_wind : TauCeti.Contour.Cycle.windingNumber 0 Γ = 0)
    (hB_wind : ∀ s ∈ S_B, TauCeti.Contour.Cycle.windingNumber s Γ = 0) :
    TauCeti.Contour.Cycle.integral f Γ =
      2 * (Real.pi : ℂ) * Complex.I * ∑ p ∈ S_A, TauCeti.Contour.residue f p := by
  classical
  have hoff : ∀ s ∈ S_A ∪ S_B ∪ {(0 : ℂ)}, s ∉ TauCeti.Contour.Cycle.trace Γ := by
    intro s hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (hsA | hsB) | rfl
    · exact hA_avoid s hsA
    · exact hB_avoid s hsB
    · exact h0_avoid
  have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous isOpen_univ hdiff
    (fun s _ _ => hmero s) (TauCeti.Contour.Cycle.isIn_iff.mpr (subset_univ _)) hoff
    (TauCeti.Contour.Cycle.isNullHomologous_univ Γ)
  have hdisj_AB0 : Disjoint (S_A ∪ S_B) {(0 : ℂ)} :=
    Finset.disjoint_singleton_right.mpr (by simp [h0_A, h0_B])
  have hB0 :
      ∑ s ∈ S_B, TauCeti.Contour.Cycle.windingNumber s Γ * TauCeti.Contour.residue f s = 0 :=
    Finset.sum_eq_zero fun s hs => by rw [hB_wind s hs, zero_mul]
  rw [hres, Finset.sum_union hdisj_AB0, Finset.sum_union hdisj_AB, Finset.sum_singleton,
    h0_wind, zero_mul, add_zero, hB0, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun s hs => by rw [hA_wind s hs, one_mul]

/-- Contour-cycle representation of `scatteringWinProb` in the `t`-plane for any 1-cycle winding
once around every `a`-pole `I * (a i)⁻¹` and zero times around `0` and every `b`-pole
`-I * (b j)⁻¹`. -/
theorem scatteringWinProb_eq_cycleIntegralT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (Γ : TauCeti.Contour.Cycle)
    (ha_avoid : ∀ i, Complex.I * (a i : ℂ)⁻¹ ∉ TauCeti.Contour.Cycle.trace Γ)
    (h0_avoid : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace Γ)
    (hb_avoid : ∀ j, -Complex.I * (b j : ℂ)⁻¹ ∉ TauCeti.Contour.Cycle.trace Γ)
    (ha_wind : ∀ i, TauCeti.Contour.Cycle.windingNumber (Complex.I * (a i : ℂ)⁻¹) Γ = 1)
    (h0_wind : TauCeti.Contour.Cycle.windingNumber 0 Γ = 0)
    (hb_wind : ∀ j, TauCeti.Contour.Cycle.windingNumber (-Complex.I * (b j : ℂ)⁻¹) Γ = 0) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        TauCeti.Contour.Cycle.integral (directIntegrandT a b) Γ := by
  classical
  let S_A : Finset ℂ := Finset.univ.image (fun i => Complex.I * (a i : ℂ)⁻¹)
  let S_B : Finset ℂ := Finset.univ.image (fun j => -Complex.I * (b j : ℂ)⁻¹)
  have hdiff : DifferentiableOn ℂ (directIntegrandT a b) (univ \ ↑(S_A ∪ S_B ∪ {(0 : ℂ)})) := by
    have heq : directIntegrandT a b = regContourIntegrandT a b 0 := by
      ext t; simp [directIntegrandT_def, regContourIntegrandT]
    rw [heq]; simpa [S_A, S_B] using differentiableOn_regContourIntegrandT a b ha hb 0
  have hmero : ∀ s, MeromorphicAt (directIntegrandT a b) s := fun s => by
    have heq : directIntegrandT a b = regContourIntegrandT a b 0 := by
      ext t; simp [directIntegrandT_def, regContourIntegrandT]
    rw [heq]; exact meromorphicAt_regContourIntegrandT a b 0 s
  have hint := cycleIntegral_eq_of_poles (directIntegrandT a b) S_A S_B hdiff hmero
    (Finset.disjoint_left.mpr fun s hsA hsB => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsA
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hsB
      have him1 : 0 < (Complex.I * (a i : ℂ)⁻¹).im := by simp [inv_pos.mpr (ha i)]
      have him2 : (-Complex.I * (b j : ℂ)⁻¹).im < 0 := by simp [inv_pos.mpr (hb j)]
      rw [hj] at him2; linarith)
    (by simp only [S_A, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; exact mul_ne_zero Complex.I_ne_zero
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ha i).ne')) hi)
    (by simp only [S_B, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hb j).ne')) hj)
    Γ
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_avoid i)
    h0_avoid
    (fun s hs => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hb_avoid j)
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_wind i)
    h0_wind
    (fun s hs => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hb_wind j)
  rw [hint, scatteringWinProb_eq_neg_sum_residueT a b ha hb]
  symm
  calc -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (2 * (Real.pi : ℂ) * Complex.I *
          ∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandT a b) p)
      = -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)) *
          ∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandT a b) p := by rw [one_div]; ring
    _ = -∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandT a b) p := by
        rw [inv_mul_cancel₀ Complex.two_pi_I_ne_zero, neg_one_mul]

/-- Contour-cycle representation of `scatteringWinProb` in the rotated `w`-plane for any 1-cycle
winding once around every `a`-pole `(a i)⁻¹` and zero times around `0` and every `b`-pole
`-(b j)⁻¹`. -/
theorem scatteringWinProb_eq_cycleIntegralW {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (Γ : TauCeti.Contour.Cycle)
    (ha_avoid : ∀ i, (a i : ℂ)⁻¹ ∉ TauCeti.Contour.Cycle.trace Γ)
    (h0_avoid : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace Γ)
    (hb_avoid : ∀ j, -(b j : ℂ)⁻¹ ∉ TauCeti.Contour.Cycle.trace Γ)
    (ha_wind : ∀ i, TauCeti.Contour.Cycle.windingNumber ((a i : ℂ)⁻¹) Γ = 1)
    (h0_wind : TauCeti.Contour.Cycle.windingNumber 0 Γ = 0)
    (hb_wind : ∀ j, TauCeti.Contour.Cycle.windingNumber (-(b j : ℂ)⁻¹) Γ = 0) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        TauCeti.Contour.Cycle.integral (directIntegrandW a b) Γ := by
  classical
  let S_A : Finset ℂ := Finset.univ.image (fun i => (a i : ℂ)⁻¹)
  let S_B : Finset ℂ := Finset.univ.image (fun j => -(b j : ℂ)⁻¹)
  have hint := cycleIntegral_eq_of_poles (directIntegrandW a b) S_A S_B
    (differentiableOn_directIntegrandW a b ha hb) (meromorphicAt_directIntegrandW a b)
    (Finset.disjoint_left.mpr fun s hsA hsB => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsA
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hsB
      have hre1 : 0 < ((a i : ℂ)⁻¹).re := by simp [inv_pos.mpr (ha i)]
      have hre2 : (-(b j : ℂ)⁻¹).re < 0 := by simp [inv_pos.mpr (hb j)]
      rw [hj] at hre2; linarith)
    (by simp only [S_A, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ha i).ne') hi)
    (by simp only [S_B, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj; exact neg_ne_zero.mpr
          (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hb j).ne')) hj)
    Γ
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_avoid i)
    h0_avoid
    (fun s hs => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hb_avoid j)
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_wind i)
    h0_wind
    (fun s hs => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hb_wind j)
  rw [hint, scatteringWinProb_eq_neg_sum_residueW a b ha hb]
  symm
  calc -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (2 * (Real.pi : ℂ) * Complex.I *
          ∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandW a b) p)
      = -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)) *
          ∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandW a b) p := by rw [one_div]; ring
    _ = -∑ p ∈ S_A, TauCeti.Contour.residue (directIntegrandW a b) p := by
        rw [inv_mul_cancel₀ Complex.two_pi_I_ne_zero, neg_one_mul]

/-- Circular contour-integral representation of `scatteringWinProb` in the `t`-plane over any
circle enclosing all `a`-poles `I * (a i)⁻¹` while keeping `0` and all `b`-poles
`-I * (b j)⁻¹` strictly outside its closed disc. -/
theorem scatteringWinProb_eq_contourIntegralT {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (ha_in : ∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.ball c R)
    (h0_out : (0 : ℂ) ∉ Metric.closedBall c R)
    (hb_out : ∀ j, -Complex.I * (b j : ℂ)⁻¹ ∉ Metric.closedBall c R) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(c, R), directIntegrandT a b t := by
  rw [← TauCeti.Contour.Cycle.integral_circleCycle]
  refine scatteringWinProb_eq_cycleIntegralT a b ha hb (TauCeti.Contour.circleCycle c R)
    (fun i h => by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR] at h
      exact (ha_in i).ne (Metric.mem_sphere.mp h))
    (fun h => by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR] at h
      exact h0_out (Metric.sphere_subset_closedBall h))
    (fun j h => by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR] at h
      exact (hb_out j) (Metric.sphere_subset_closedBall h))
    (fun i => TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (ha_in i))
    (TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using h0_out)))
    (fun j => TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using hb_out j)))

/-- Circular contour-integral representation of `scatteringWinProb` in the rotated `w`-plane over
any circle enclosing all `a`-poles `(a i)⁻¹` while keeping `0` and all `b`-poles `-(b j)⁻¹`
strictly outside its closed disc. -/
theorem scatteringWinProb_eq_contourIntegralW {m n : ℕ}
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (ha_in : ∀ i, (a i : ℂ)⁻¹ ∈ Metric.ball c R)
    (h0_out : (0 : ℂ) ∉ Metric.closedBall c R)
    (hb_out : ∀ j, -(b j : ℂ)⁻¹ ∉ Metric.closedBall c R) :
    (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ w in C(c, R), directIntegrandW a b w := by
  rw [← TauCeti.Contour.Cycle.integral_circleCycle]
  refine scatteringWinProb_eq_cycleIntegralW a b ha hb (TauCeti.Contour.circleCycle c R)
    (fun i h => by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR] at h
      exact (ha_in i).ne (Metric.mem_sphere.mp h))
    (fun h => by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR] at h
      exact h0_out (Metric.sphere_subset_closedBall h))
    (fun j h => by
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hR] at h
      exact (hb_out j) (Metric.sphere_subset_closedBall h))
    (fun i => TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (ha_in i))
    (TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using h0_out)))
    (fun j => TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (not_le.mp (by simpa [Metric.mem_closedBall] using hb_out j)))

end

end Papers.arxiv_2211_09709
