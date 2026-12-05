module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.TanInversion

import Papers.arxiv_2204_09306.LambertWInversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Abstract Cosine-Type and Sine-Type Branch Zeros

Existence, branch uniqueness, simplicity, and three-term Lambert $W$ asymptotic error estimates
for cosine-type and sine-type real asymptotic branches, supporting Theorems 1–3 of R. B. Paris,
*On the $\nu$-zeros of the Bessel functions of purely imaginary order* (`arXiv:2204.09306v1`):

1. **Cosine branch**: `existsUnique_branch_zero_of_cos_asymp` (for $L_{i\nu}$ and $F_{i\nu}$).
2. **Sine branch**: `existsUnique_branch_zero_of_sin_asymp` (for $K_{i\nu}$ and $-G_{i\nu}$).

## Main declarations

* `Papers.arxiv_2204_09306.existsUnique_branch_zero_of_cos_asymp`,
  `Papers.arxiv_2204_09306.existsUnique_branch_zero_of_sin_asymp`: abstract branch zero
  existence, uniqueness, simplicity, and three-term asymptotic error theorems.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 2.1: `existsUnique_branch_zero_of_cos_asymp`,
    `existsUnique_branch_zero_of_sin_asymp`.
  - Section 3: `existsUnique_branch_zero_of_cos_asymp`,
    `existsUnique_branch_zero_of_sin_asymp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Abstract branch zero existence and uniqueness theorems -/

private lemma half_lt_cos_of_abs_le_pi_div_four {t : ℝ} (ht : |t| ≤ Real.pi / 4) :
    (1 / 2 : ℝ) < Real.cos t := by
  have ht1 : |t| < 1 := ht.trans_lt (by linarith [Real.pi_lt_four])
  have ht2 : t ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ ht1 (abs_nonneg t) two_ne_zero
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

private lemma tendsto_shift_mul_pi_atTop (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + s) * Real.pi) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos

private lemma one_add_log_phaseParam_mul_pos {x R₀ t : ℝ} (hx : 0 < x)
    (hR₀ : max 2 (x / 2 + 1) ≤ R₀) (ht : R₀ ≤ t) :
    0 < 1 + Real.log (phaseParam x * t) := by
  have ht_pos : 0 < t := lt_trans (half_pos hx) (by linarith [(le_max_right _ _).trans hR₀])
  rw [one_add_log_phaseParam_mul hx ht_pos]
  exact Real.log_pos (by rw [lt_div_iff₀ hx]; linarith [(le_max_right _ _).trans hR₀])

private lemma branch_strictAnti_and_deriv {x R₀ : ℝ} (hx : 0 < x)
    (hR₀ : max 2 (x / 2 + 1) ≤ R₀) {f f' F_der : ℝ → ℝ}
    {sgn_val target_val ν₁ ν₂ : ℝ} (hsgn : |sgn_val| = 1) (hR₁ : R₀ ≤ ν₁)
    (hderiv : ∀ ν : ℝ, R₀ ≤ ν → HasDerivAt f (f' ν) ν)
    (hf' : ∀ ν : ℝ, R₀ ≤ ν →
      |f' ν - F_der ν * (1 + Real.log (phaseParam x * ν))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)))
    (hF_der : ∀ ν : ℝ, sgn_val * F_der ν = -Real.cos (target_val - phaseFn ν x))
    (hph₁ : phaseFn ν₁ x = target_val - Real.pi / 4)
    (hph₂ : phaseFn ν₂ x = target_val + Real.pi / 4) :
    (∀ t ∈ Icc ν₁ ν₂,
      HasDerivAt (fun s ↦ sgn_val * f s) (sgn_val * f' t) t ∧
        sgn_val * f' t < -(1 / 4) * (1 + Real.log (phaseParam x * t)) ∧
        sgn_val * f' t < 0) ∧
      StrictAntiOn (fun s ↦ sgn_val * f s) (Icc ν₁ ν₂) := by
  have hmono := strictMonoOn_phaseFn hx
  have hx2 : x / 2 < R₀ := by linarith [(le_max_right _ _).trans hR₀]
  have hderiv_all : ∀ t ∈ Icc ν₁ ν₂,
      HasDerivAt (fun s ↦ sgn_val * f s) (sgn_val * f' t) t ∧
        sgn_val * f' t < -(1 / 4) * (1 + Real.log (phaseParam x * t)) ∧
        sgn_val * f' t < 0 := fun t ht ↦ by
    have ht_R₀ : R₀ ≤ t := hR₁.trans ht.1
    have htx2 : x / 2 < t := lt_of_lt_of_le hx2 ht_R₀
    have hcos_gt : (1 / 2 : ℝ) < Real.cos (target_val - phaseFn t x) :=
      half_lt_cos_of_abs_le_pi_div_four (abs_le.mpr ⟨by
        linarith [hph₂ ▸ hmono.monotoneOn htx2 (lt_of_lt_of_le htx2 ht.2) ht.2], by
        linarith [hph₁ ▸ hmono.monotoneOn (lt_of_lt_of_le hx2 hR₁) htx2 ht.1]⟩)
    have hL_pos := one_add_log_phaseParam_mul_pos hx hR₀ ht_R₀
    have hfd_bd : |sgn_val * f' t - (-Real.cos (target_val - phaseFn t x)) *
        (1 + Real.log (phaseParam x * t))| ≤ (1 / 4) * (1 + Real.log (phaseParam x * t)) := by
      rw [show sgn_val * f' t - (-Real.cos (target_val - phaseFn t x)) *
          (1 + Real.log (phaseParam x * t)) =
        sgn_val * (f' t - F_der t * (1 + Real.log (phaseParam x * t))) by
        rw [mul_sub, ← mul_assoc, hF_der t], abs_mul, hsgn, one_mul]
      exact hf' t ht_R₀
    have hup : sgn_val * f' t < -(1 / 4) * (1 + Real.log (phaseParam x * t)) := by
      nlinarith [(abs_le.mp hfd_bd).2]
    exact ⟨(hderiv t ht_R₀).const_mul sgn_val, hup, hup.trans (by nlinarith)⟩
  refine ⟨hderiv_all, strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ sgn_val * f' t)
    (convex_Icc ν₁ ν₂) (fun t ht ↦ (hderiv_all t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv_all t (interior_subset ht)).1.hasDerivWithinAt)
    fun t ht ↦ (hderiv_all t (interior_subset ht)).2.2⟩

private lemma branch_endpoint_signs (a : ℕ → ℝ) {f F_val : ℝ → ℝ}
    {x R₀ R_eff C₀ sgn_val target_val ν₁ ν₂ : ℝ} (hC₀ : 0 ≤ C₀)
    (hR_eff_R₀ : R₀ ≤ R_eff) (hR_eff_two : 2 ≤ R_eff)
    (hR_eff_E : 2 * (|a 2| + |a 4| + |a 6|) + 1 ≤ R_eff)
    (hR_eff_O : 4 * (|a 1| + |a 3| + |a 5|) + 1 ≤ R_eff)
    (hR_eff_C0 : 16 * C₀ + 1 ≤ R_eff)
    (hsgn_sq : sgn_val ^ 2 = 1) (hsgn_abs : |sgn_val| = 1)
    (hf : ∀ ν : ℝ, R₀ ≤ ν → |f ν - F_val ν| ≤ C₀ / ν ^ 7)
    (hF_val : ∀ ν : ℝ, F_val ν =
      sgn_val * (Real.sin (target_val - phaseFn ν x) * evenSeriesPoly a ν -
        Real.cos (target_val - phaseFn ν x) * oddSeriesPoly a ν))
    (hν₁_ge : R_eff ≤ ν₁) (hν₂_ge : R_eff ≤ ν₂)
    (hph₁ : phaseFn ν₁ x = target_val - Real.pi / 4)
    (hph₂ : phaseFn ν₂ x = target_val + Real.pi / 4) :
    0 < sgn_val * f ν₁ ∧ sgn_val * f ν₂ < 0 := by
  have hval {t : ℝ} (ht : R_eff ≤ t) :
      (1 / 2 : ℝ) ≤ evenSeriesPoly a t ∧ |oddSeriesPoly a t| ≤ 1 / 4 ∧ C₀ / t ^ 7 ≤ 1 / 16 := by
    have ht1 : 1 ≤ t := (by linarith : (1 : ℝ) ≤ 2).trans (hR_eff_two.trans ht)
    have ht_pos : 0 < t := by linarith
    have hKE : 2 * (|a 2| + |a 4| + |a 6|) ≤ t ^ 2 := (by linarith : 2 * _ ≤ t).trans (by nlinarith)
    have h1 : |evenSeriesPoly a t - 1| ≤ 1 / 2 := (abs_evenSeriesPoly_sub_one_le a ht1).trans
      (by rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) zero_lt_two]; linarith)
    have hO : |oddSeriesPoly a t| ≤ 1 / 4 := (abs_oddSeriesPoly_le a ht1).trans
      (by rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith)
    have hC : C₀ / t ^ 7 ≤ 1 / 16 :=
      (div_le_div_of_nonneg_left hC₀ ht_pos (le_self_pow₀ ht1 (by norm_num))).trans
        (by rw [div_le_div_iff₀ ht_pos (by norm_num)]; linarith)
    exact ⟨by linarith [(abs_le.mp h1).1], hO, hC⟩
  have hsqrt2 : (1 / 8 : ℝ) < Real.sqrt 2 / 8 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
  obtain ⟨hE₁, hO₁, hC₁⟩ := hval hν₁_ge; obtain ⟨hE₂, hO₂, hC₂⟩ := hval hν₂_ge
  have hres₁ : |sgn_val * f ν₁ - sgn_val * F_val ν₁| ≤ C₀ / ν₁ ^ 7 := by
    rw [← mul_sub, abs_mul, hsgn_abs, one_mul]; exact hf ν₁ (hR_eff_R₀.trans hν₁_ge)
  have hres₂ : |sgn_val * f ν₂ - sgn_val * F_val ν₂| ≤ C₀ / ν₂ ^ 7 := by
    rw [← mul_sub, abs_mul, hsgn_abs, one_mul]; exact hf ν₂ (hR_eff_R₀.trans hν₂_ge)
  have hF₁_gt : (1 / 8 : ℝ) < sgn_val * F_val ν₁ := by
    rw [hF_val ν₁, ← mul_assoc, ← sq, hsgn_sq, one_mul, hph₁,
      show target_val - (target_val - Real.pi / 4) = Real.pi / 4 by ring,
      Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hEO₁ : (1 / 4 : ℝ) ≤ evenSeriesPoly a ν₁ - oddSeriesPoly a ν₁ := by
      linarith [hE₁, (abs_le.mp hO₁).2]
    have hprod : Real.sqrt 2 / 8 ≤ Real.sqrt 2 / 2 * (evenSeriesPoly a ν₁ - oddSeriesPoly a ν₁) :=
      (by ring : Real.sqrt 2 / 8 = Real.sqrt 2 / 2 * (1 / 4)).trans_le (by gcongr)
    linarith
  have hF₂_lt : sgn_val * F_val ν₂ < -(1 / 8 : ℝ) := by
    rw [hF_val ν₂, ← mul_assoc, ← sq, hsgn_sq, one_mul, hph₂,
      show target_val - (target_val + Real.pi / 4) = -(Real.pi / 4) by ring,
      Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hEO₂ : (1 / 4 : ℝ) ≤ evenSeriesPoly a ν₂ + oddSeriesPoly a ν₂ := by
      linarith [hE₂, (abs_le.mp hO₂).1]
    have hprod : Real.sqrt 2 / 8 ≤ Real.sqrt 2 / 2 * (evenSeriesPoly a ν₂ + oddSeriesPoly a ν₂) :=
      (by ring : Real.sqrt 2 / 8 = Real.sqrt 2 / 2 * (1 / 4)).trans_le (by gcongr)
    linarith
  exact ⟨by linarith [(abs_le.mp hres₁).1, hC₁], by linarith [(abs_le.mp hres₂).2, hC₂]⟩

private lemma branch_zero_mem_Icc {x R_eff C_tan : ℝ} (a : ℕ → ℝ) {target_val ν₁ ν₂ ν' : ℝ}
    (hx : 0 < x) (hC_tan : 0 ≤ C_tan) (hR_eff_x2 : x / 2 < R_eff) (hR_eff_two : 2 ≤ R_eff)
    (hR_eff_y : 2 * (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a| + C_tan) + 1 ≤
      R_eff)
    (htarg : phaseFn R_eff x + Real.pi / 2 ≤ target_val)
    (hν₁_mem : ν₁ ∈ Ioi (x / 2)) (hν₂_mem : ν₂ ∈ Ioi (x / 2))
    (hν₁_eq : phaseFn ν₁ x = target_val - Real.pi / 4)
    (hν₂_eq : phaseFn ν₂ x = target_val + Real.pi / 4)
    (hν'x2 : x / 2 < ν') (hν'ph : |phaseFn ν' x - target_val| < Real.pi / 2)
    (htan : R_eff ≤ ν' → |(target_val - phaseFn ν' x) - epsApprox3 a ν'| ≤ C_tan / ν' ^ 7) :
    ν' ∈ Icc ν₁ ν₂ := by
  have hmono := strictMonoOn_phaseFn hx
  have hν'_gt : R_eff < ν' := lt_of_not_ge fun hle ↦ by
    have := hmono.monotoneOn hν'x2 hR_eff_x2 hle; linarith [(abs_lt.mp hν'ph).1]
  have hν'1 : 1 ≤ ν' := (by linarith : (1 : ℝ) ≤ 2).trans (hR_eff_two.trans hν'_gt.le)
  let ε' := target_val - phaseFn ν' x
  have hε'_pi4 : |ε'| ≤ Real.pi / 4 := by
    have hCtan_le : C_tan / ν' ^ 7 ≤ C_tan / ν' := by gcongr; exact le_self_pow₀ hν'1 (by norm_num)
    have htri : |ε'| ≤ C_tan / ν' ^ 7 +
        (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|) / ν' := by
      simpa [sub_add_cancel] using (abs_add_le (ε' - epsApprox3 a ν') (epsApprox3 a ν')).trans
        (add_le_add (htan hν'_gt.le) (abs_epsApprox3_le a hν'1))
    have hhalf : (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a| + C_tan) / ν' ≤
        1 / 2 := by rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
    have hsum : C_tan / ν' ^ 7 +
        (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|) / ν' ≤ 1 / 2 := by
      linarith [show C_tan / ν' +
        (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|) / ν' =
        (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a| + C_tan) / ν' by ring]
    linarith [Real.pi_gt_three]
  refine ⟨le_of_not_gt fun hlt ↦ ?_, le_of_not_gt fun hlt ↦ ?_⟩
  · have := hmono hν'x2 hν₁_mem hlt; linarith [hν₁_eq, (abs_le.mp hε'_pi4).2]
  · have := hmono hν₂_mem hν'x2 hlt; linarith [hν₂_eq, (abs_le.mp hε'_pi4).1]

private lemma existsUnique_branch_zero_core {x : ℝ} (hx : 0 < x) (a : ℕ → ℝ)
    {f f' : ℝ → ℝ} {R₀ C₀ : ℝ} (hR₀ : max 2 (x / 2 + 1) ≤ R₀) (hC₀ : 0 ≤ C₀)
    {m target sgn : ℕ → ℝ} {F_val F_der : ℝ → ℝ}
    (hm_atTop : Tendsto m atTop atTop)
    (htarget : ∀ n : ℕ, target n = m n + Real.pi / 4)
    (hsgn : ∀ n : ℕ, sgn n = 1 ∨ sgn n = -1)
    (hderiv : ∀ ν : ℝ, R₀ ≤ ν → HasDerivAt f (f' ν) ν)
    (hf : ∀ ν : ℝ, R₀ ≤ ν → |f ν - F_val ν| ≤ C₀ / ν ^ 7)
    (hf' : ∀ ν : ℝ, R₀ ≤ ν →
      |f' ν - F_der ν * (1 + Real.log (phaseParam x * ν))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)))
    (hF_val : ∀ n ν : ℝ, ∀ k : ℕ, target k = n →
      F_val ν = sgn k * (Real.sin (n - phaseFn ν x) * evenSeriesPoly a ν -
        Real.cos (n - phaseFn ν x) * oddSeriesPoly a ν))
    (hF_der : ∀ k : ℕ, ∀ ν : ℝ,
      sgn k * F_der ν = -Real.cos (target k - phaseFn ν x)) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, N₀ ≤ n →
      (∃! ν : ℝ, x / 2 < ν ∧ |phaseFn ν x - target n| < Real.pi / 2 ∧ f ν = 0) ∧
      (∀ ν : ℝ, x / 2 < ν → |phaseFn ν x - target n| < Real.pi / 2 → f ν = 0 →
        f' ν ≠ 0 ∧
          |ν - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
            x (m n)| ≤
            C / (asympBaseXi x (m n) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (m n))))) := by
  obtain ⟨R_tan, hR_tan, C_tan, hC_tan, htan⟩ := exists_abs_sub_epsApprox3_le a hC₀
  obtain ⟨M₀, hM₀, C, hC, hlamW⟩ :=
    exists_abs_sub_zeroAsympApprox3_le (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
      hx hC_tan
  let K_E := |a 2| + |a 4| + |a 6|; let K_O := |a 1| + |a 3| + |a 5|
  let K_y := |tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|
  let R_a := max (4 * K_O + 1) (max (16 * C₀ + 1) (2 * (K_y + C_tan) + 1))
  let R_eff := max R₀ (max R_tan (max (2 * K_E + 1) R_a))
  have hR_eff_R₀ : R₀ ≤ R_eff := le_max_left _ _
  have hR_eff_tan : R_tan ≤ R_eff := le_max_of_le_right (le_max_left _ _)
  have hR_eff_E : 2 * K_E + 1 ≤ R_eff := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hR_eff_a : R_a ≤ R_eff := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hR_eff_O : 4 * K_O + 1 ≤ R_eff := (le_max_left _ _).trans hR_eff_a
  have hR_eff_C0 : 16 * C₀ + 1 ≤ R_eff := (le_max_of_le_right (le_max_left _ _)).trans hR_eff_a
  have hR_eff_y : 2 * (K_y + C_tan) + 1 ≤ R_eff :=
    (le_max_of_le_right (le_max_right _ _)).trans hR_eff_a
  have hR_eff_x2 : x / 2 < R_eff := by linarith [(le_max_right _ _).trans hR₀]
  have hR_eff_two : 2 ≤ R_eff := ((le_max_left _ _).trans hR₀).trans hR_eff_R₀
  have htarget_atTop : Tendsto target atTop atTop :=
    (hm_atTop.atTop_add tendsto_const_nhds).congr fun n ↦ (htarget n).symm
  obtain ⟨N₀, hN₀⟩ := ((htarget_atTop.eventually_ge_atTop (phaseFn R_eff x + Real.pi / 2)).and
    (hm_atTop.eventually_ge_atTop M₀)).exists_forall_of_atTop
  refine ⟨N₀, C, hC, fun n hn ↦ ?_⟩
  obtain ⟨htarg_ge, hm_ge⟩ := hN₀ n hn
  have hsgn_sq : sgn n ^ 2 = 1 := by rcases hsgn n with h | h <;> simp [h]
  have hsgn_abs : |sgn n| = 1 := by rcases hsgn n with h | h <;> simp [h]
  have hsgn_ne : sgn n ≠ 0 := by rcases hsgn n with h | h <;> norm_num [h]
  obtain ⟨B_raw, hB_raw⟩ :=
    ((tendsto_phaseFn_atTop hx).eventually_ge_atTop (target n + Real.pi / 2)).exists_forall_of_atTop
  let B := max B_raw (R_eff + 1)
  have hRB : R_eff ≤ B := by linarith [le_max_right B_raw (R_eff + 1)]
  have hB_ge : target n + Real.pi / 2 ≤ phaseFn B x := hB_raw B (le_max_left _ _)
  have hphase_cont : ContinuousOn (fun t : ℝ ↦ phaseFn t x) (Icc R_eff B) := fun t ht ↦
    (hasDerivAt_phaseFn hx (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨ν₁, hν₁_Icc, hν₁_eq⟩ := intermediate_value_Icc hRB hphase_cont
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      target n - Real.pi / 4 ∈ Icc (phaseFn R_eff x) (phaseFn B x))
  obtain ⟨ν₂, hν₂_Icc, hν₂_eq⟩ := intermediate_value_Icc hRB hphase_cont
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      target n + Real.pi / 4 ∈ Icc (phaseFn R_eff x) (phaseFn B x))
  dsimp only at hν₁_eq hν₂_eq
  have hν₁_mem : ν₁ ∈ Ioi (x / 2) := lt_of_lt_of_le hR_eff_x2 hν₁_Icc.1
  have hν₂_mem : ν₂ ∈ Ioi (x / 2) := lt_of_lt_of_le hR_eff_x2 hν₂_Icc.1
  have hmono := strictMonoOn_phaseFn hx
  have hν₁_gt : R_eff < ν₁ := lt_of_not_ge fun hle ↦ by
    have := hmono.monotoneOn hν₁_mem hR_eff_x2 hle; linarith [Real.pi_pos]
  have hν₁₂ : ν₁ < ν₂ := lt_of_not_ge fun hle ↦ by
    have := hmono.monotoneOn hν₂_mem hν₁_mem hle; linarith [Real.pi_pos]
  obtain ⟨hf_neg_deriv, hstrict_anti⟩ := branch_strictAnti_and_deriv hx hR₀ hsgn_abs
    (hR_eff_R₀.trans hν₁_gt.le) hderiv hf' (hF_der n) hν₁_eq hν₂_eq
  obtain ⟨hf_ν₁, hf_ν₂⟩ := branch_endpoint_signs a hC₀ hR_eff_R₀ hR_eff_two hR_eff_E hR_eff_O
    hR_eff_C0 hsgn_sq hsgn_abs hf (fun ν ↦ hF_val (target n) ν n rfl) hν₁_gt.le
    (hν₁_gt.trans hν₁₂).le hν₁_eq hν₂_eq
  obtain ⟨ν, hν_Icc, hν_zero_sgn⟩ := intermediate_value_Icc' hν₁₂.le
    (fun t ht ↦ (hf_neg_deriv t ht).1.continuousAt.continuousWithinAt) ⟨hf_ν₂.le, hf_ν₁.le⟩
  have hν_zero : f ν = 0 := (mul_eq_zero.mp hν_zero_sgn).resolve_left hsgn_ne
  have hν_x2 : x / 2 < ν := lt_of_lt_of_le hν₁_mem hν_Icc.1
  have hν_phase : |phaseFn ν x - target n| < Real.pi / 2 := abs_lt.mpr
    ⟨by linarith [Real.pi_pos, hν₁_eq ▸ hmono.monotoneOn hν₁_mem hν_x2 hν_Icc.1],
      by linarith [Real.pi_pos, hν₂_eq ▸ hmono.monotoneOn hν_x2 hν₂_mem hν_Icc.2]⟩
  have htan_of {u : ℝ} (hu_eff : R_eff ≤ u) (hu_ph : |phaseFn u x - target n| < Real.pi / 2)
      (hu_z : f u = 0) : |(target n - phaseFn u x) - epsApprox3 a u| ≤ C_tan / u ^ 7 := by
    have h1 : |F_val u| ≤ C₀ / u ^ 7 := by
      have h2 := hf u (hR_eff_R₀.trans hu_eff); rwa [hu_z, zero_sub, abs_neg] at h2
    rw [hF_val (target n) u n rfl, abs_mul, hsgn_abs, one_mul] at h1
    exact htan u (target n - phaseFn u x) (hR_eff_tan.trans hu_eff)
      (by rw [abs_sub_comm]; exact hu_ph.le) h1
  have huniq :
      ∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - target n| < Real.pi / 2 → f ν' = 0 → ν' = ν := by
    intro ν' hν'x2 hν'ph hν'z
    have hν'_Icc := branch_zero_mem_Icc a hx hC_tan hR_eff_x2 hR_eff_two hR_eff_y htarg_ge
      hν₁_mem hν₂_mem hν₁_eq hν₂_eq hν'x2 hν'ph (fun hu ↦ htan_of hu hν'ph hν'z)
    have hz_eq : sgn n * f ν' = sgn n * f ν := by simp [hν'z, hν_zero]
    rcases lt_trichotomy ν' ν with hlt | rfl | hgt
    · exact absurd hz_eq (ne_of_gt (hstrict_anti hν'_Icc hν_Icc hlt))
    · rfl
    · exact absurd hz_eq (ne_of_lt (hstrict_anti hν_Icc hν'_Icc hgt))
  refine ⟨⟨ν, ⟨hν_x2, hν_phase, hν_zero⟩, fun ν' ⟨h1, h2, h3⟩ ↦ huniq ν' h1 h2 h3⟩,
    fun ν' h1 h2 h3 ↦ ?_⟩
  rcases (huniq ν' h1 h2 h3).symm with rfl
  have hderiv_neg := (hf_neg_deriv ν hν_Icc).2.2
  refine ⟨fun hzero ↦ by rw [hzero, mul_zero] at hderiv_neg; exact lt_irrefl 0 hderiv_neg, ?_⟩
  have htan_bd := htan_of (hν₁_gt.le.trans hν_Icc.1) hν_phase hν_zero
  refine hlamW (m n) ν hm_ge hν_x2 ?_
  rwa [show phaseFn ν x - (m n + Real.pi / 4 -
      (tanInvCoeffA0 a / ν + tanInvCoeffA1 a / ν ^ 3 + tanInvCoeffA2 a / ν ^ 5)) =
    -((target n - phaseFn ν x) - epsApprox3 a ν) by rw [htarget n, epsApprox3_def]; ring, abs_neg]

/-- **Abstract cosine-type branch zero existence and uniqueness** (applicable to $L_{i\nu}$ and
$F_{i\nu}$): under asymptotic approximation bounds of order $O(\nu^{-7})$ for $f$ and
$(1/4)(1 + \log(\lambda\nu))$ for $f'$, there exists $N_0 \in \mathbb{N}$ such that for every
$n \ge N_0$, $f$ has a unique zero $\nu_n > x/2$ in the branch
$|\Phi(\nu, x) - (n + 1/2)\pi| < \pi/2$, this zero is simple ($f'(\nu_n) \ne 0$), and it
satisfies the three-term `zeroAsympApprox3` bound with shift `mPlus n`. -/
theorem existsUnique_branch_zero_of_cos_asymp {x : ℝ} (hx : 0 < x) (a : ℕ → ℝ)
    {f f' : ℝ → ℝ} {R₀ C₀ : ℝ} (hR₀ : max 2 (x / 2 + 1) ≤ R₀) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ ν : ℝ, R₀ ≤ ν → HasDerivAt f (f' ν) ν)
    (hf : ∀ ν : ℝ, R₀ ≤ ν →
      |f ν - (Real.cos (phaseFn ν x) * evenSeriesPoly a ν -
        Real.sin (phaseFn ν x) * oddSeriesPoly a ν)| ≤ C₀ / ν ^ 7)
    (hf' : ∀ ν : ℝ, R₀ ≤ ν →
      |f' ν - (-Real.sin (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν))) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, N₀ ≤ n →
      (∃! ν : ℝ, x / 2 < ν ∧ |phaseFn ν x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
        f ν = 0) ∧
      (∀ ν : ℝ, x / 2 < ν → |phaseFn ν x - ((n : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
        f ν = 0 →
        f' ν ≠ 0 ∧
          |ν - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
            x (mPlus n)| ≤
            C / (asympBaseXi x (mPlus n) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (mPlus n))))) := by
  have htrig (k : ℕ) (ν : ℝ) : let ε := ((k : ℝ) + 1 / 2) * Real.pi - phaseFn ν x
      Real.cos (phaseFn ν x) = (-1 : ℝ) ^ k * Real.sin ε ∧
        Real.sin (phaseFn ν x) = (-1 : ℝ) ^ k * Real.cos ε := by
    intro ε
    have hph : phaseFn ν x = (k : ℝ) * Real.pi - (ε - Real.pi / 2) := by dsimp only [ε]; ring
    rw [hph, Real.cos_nat_mul_pi_sub, Real.sin_nat_mul_pi_sub,
      show ε - Real.pi / 2 = -(Real.pi / 2 - ε) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub, Real.sin_neg, Real.sin_pi_div_two_sub]
    exact ⟨rfl, by ring⟩
  refine existsUnique_branch_zero_core hx a hR₀ hC₀
    ((tendsto_shift_mul_pi_atTop (1 / 4)).congr fun n ↦ (mPlus_def n).symm)
    (fun n ↦ by rw [mPlus_def]; ring) (fun n ↦ neg_one_pow_eq_or ℝ n) hderiv hf hf' ?_ ?_
  · intro n ν k hk; subst hk; obtain ⟨hc, hs⟩ := htrig k ν; rw [hc, hs]; ring
  · intro k ν; obtain ⟨_, hs⟩ := htrig k ν
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]
    rw [hs]; linear_combination -Real.cos (((k : ℝ) + 1 / 2) * Real.pi - phaseFn ν x) * hsq

/-- **Abstract sine-type branch zero existence and uniqueness** (applicable to $K_{i\nu}$ and
$-G_{i\nu}$): under asymptotic approximation bounds of order $O(\nu^{-7})$ for $f$ and
$(1/4)(1 + \log(\lambda\nu))$ for $f'$, there exists $N_0 \in \mathbb{N}$ such that for every
$n \ge N_0$, $f$ has a unique zero $\nu_n > x/2$ in the branch
$|\Phi(\nu, x) - n\pi| < \pi/2$, this zero is simple ($f'(\nu_n) \ne 0$), and it satisfies the
three-term `zeroAsympApprox3` bound with shift `mMinus n`. -/
theorem existsUnique_branch_zero_of_sin_asymp {x : ℝ} (hx : 0 < x) (a : ℕ → ℝ)
    {f f' : ℝ → ℝ} {R₀ C₀ : ℝ} (hR₀ : max 2 (x / 2 + 1) ≤ R₀) (hC₀ : 0 ≤ C₀)
    (hderiv : ∀ ν : ℝ, R₀ ≤ ν → HasDerivAt f (f' ν) ν)
    (hf : ∀ ν : ℝ, R₀ ≤ ν →
      |f ν - (Real.sin (phaseFn ν x) * evenSeriesPoly a ν +
        Real.cos (phaseFn ν x) * oddSeriesPoly a ν)| ≤ C₀ / ν ^ 7)
    (hf' : ∀ ν : ℝ, R₀ ≤ ν →
      |f' ν - (Real.cos (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν))) :
    ∃ N₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ n : ℕ, N₀ ≤ n →
      (∃! ν : ℝ, x / 2 < ν ∧ |phaseFn ν x - (n : ℝ) * Real.pi| < Real.pi / 2 ∧ f ν = 0) ∧
      (∀ ν : ℝ, x / 2 < ν → |phaseFn ν x - (n : ℝ) * Real.pi| < Real.pi / 2 → f ν = 0 →
        f' ν ≠ 0 ∧
          |ν - zeroAsympApprox3 (tanInvCoeffA0 a) (tanInvCoeffA1 a) (tanInvCoeffA2 a)
            x (mMinus n)| ≤
            C / (asympBaseXi x (mMinus n) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (mMinus n))))) := by
  have htrig (k : ℕ) (ν : ℝ) : let ε := (k : ℝ) * Real.pi - phaseFn ν x
      Real.sin (phaseFn ν x) = -((-1 : ℝ) ^ k * Real.sin ε) ∧
        Real.cos (phaseFn ν x) = (-1 : ℝ) ^ k * Real.cos ε := by
    intro ε; have hph : phaseFn ν x = (k : ℝ) * Real.pi - ε := by dsimp only [ε]; ring
    rw [hph, Real.sin_nat_mul_pi_sub, Real.cos_nat_mul_pi_sub]; exact ⟨rfl, rfl⟩
  refine existsUnique_branch_zero_core (sgn := fun k ↦ -((-1 : ℝ) ^ k)) hx a hR₀ hC₀
    ((tendsto_shift_mul_pi_atTop (-1 / 4)).congr fun n ↦ by rw [mMinus_def]; ring)
    (fun n ↦ by rw [mMinus_def]; ring)
    (fun n ↦ by rcases neg_one_pow_eq_or ℝ n with h | h <;> [right; left] <;> simp [h])
    hderiv hf hf' ?_ ?_
  · intro n ν k hk; subst hk; obtain ⟨hs, hc⟩ := htrig k ν; rw [hs, hc]; ring
  · intro k ν; obtain ⟨_, hc⟩ := htrig k ν
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]
    rw [hc]; linear_combination -Real.cos ((k : ℝ) * Real.pi - phaseFn ν x) * hsq

end Papers.arxiv_2204_09306

end
