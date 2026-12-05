module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2210_09567.Domains
public import Papers.arxiv_2210_09567.NewmanKernel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Root-Exponential and Interior-Geometric Rational Approximation on Slit/Sector Discs

Rational approximation on closed subsectors of the slit unit disc under standard Lean axioms:
1. Reusable Newman--Blaschke--Shirokov rational kernel approximation
   (`exists_rational_approx_rayCauchyIntegral`) for ray Cauchy integrals along $[-a, 0)$.
2. Keyhole contour decomposition (`slitUnitDisc_cauchy_eq`) of bounded holomorphic functions on
   `slitUnitDisc` vanishing as $O(\|z\|^\delta)$ at $0$.
3. Root-exponential uniform convergence $O(e^{-C\sqrt{n}})$ on $\overline{\rho A_\Theta}$ with
   geometric convergence on compact subsets of $\rho A_\Theta$ (`exists_rational_approx_sectorDisc`)
   and concrete witness $z^{1/2}$ (`exists_rational_approx_sectorDisc_sqrt_witness`).

## Main declarations

* `Papers.«arxiv-2210.09567».exists_rational_approx_rayCauchyIntegral`.
* `Papers.«arxiv-2210.09567».slitArcIntegral`,
  `Papers.«arxiv-2210.09567».differentiableOn_slitArcIntegral`,
  `Papers.«arxiv-2210.09567».slitUnitDisc_cauchy_eq`.
* `Papers.«arxiv-2210.09567».exists_rational_approx_sectorDisc`,
  `Papers.«arxiv-2210.09567».exists_rational_approx_sectorDisc_sqrt_witness`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`), Section 5 Theorem and proof
(lines 460--536): `exists_rational_approx_rayCauchyIntegral`, `slitUnitDisc_cauchy_eq`,
`exists_rational_approx_sectorDisc`.

-/

public section

namespace Papers.arxiv_2210_09567

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped Pointwise Polynomial Real

/-! ### 1. Reusable Ray-Cauchy Rational Kernel Approximation -/

private noncomputable def newmanRayNumPoly (a : ℝ) (m : ℕ) (g : ℝ → ℂ) : ℂ[X] :=
  polyIntervalIntegral 0 a (4 * m - 1) fun t ↦
    if 0 < t then Polynomial.C (g t) * newmanKernelNumPoly m (-(t : ℂ)) else 0

private noncomputable def newmanRayRationalApprox (a : ℝ) (g : ℝ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  if 4 ≤ n then (newmanRayNumPoly a (n / 4) g).eval z / (newmanDenPoly (n / 4)).eval z else 0

private noncomputable def newmanRemIntegrand (m : ℕ) (g : ℝ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  g t * (((newmanDenPoly m).eval (-(t : ℂ)) / (newmanNumPoly m).eval (-(t : ℂ))) *
    ((newmanNumPoly m).eval z / (newmanDenPoly m).eval z) *
    (shirokovPoly 2 m).eval (-(z - (-(t : ℂ)))) / (-(t : ℂ) - z))

private lemma isRationalOfDegOn_newmanRayRationalApprox (a : ℝ) (g : ℝ → ℂ) {ρ Θ' : ℝ}
    (hΘ₀ : 0 < Θ') (hΘ₁ : Θ' < Real.pi / 2) {n : ℕ} (_hn : 1 ≤ n) :
    IsRationalOfDegOn n (closedRightSector ρ Θ') (newmanRayRationalApprox a g n) := by
  by_cases hn4 : 4 ≤ n
  · have hm : 1 ≤ n / 4 := by omega
    rw [isRationalOfDegOn_iff]
    refine ⟨newmanRayNumPoly a (n / 4) g, newmanDenPoly (n / 4),
      (natDegree_polyIntervalIntegral_le _ _ _ _).trans (by omega),
      (natDegree_newmanDenPoly_le hm).trans (by omega),
      fun z hz ↦ eval_newmanDenPoly_ne_zero_of_re_nonneg _
        (re_nonneg_of_mem_closedRightSector hΘ₀.le hΘ₁.le hz),
      fun z _ ↦ by simp [newmanRayRationalApprox, hn4]⟩
  · have heq : newmanRayRationalApprox a g n = fun z ↦ (0 : ℂ[X]).eval z := by
      ext z; simp [newmanRayRationalApprox, hn4]
    rw [heq]; exact isRationalOfDegOn_of_polynomial (P := 0) _ (Nat.zero_le n)

private lemma rayCauchy_sub_and_integrableOn_newmanRem {a δ B₀ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hδ : 0 < δ) (hB₀ : 0 ≤ B₀)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) {n : ℕ} (hn4 : 4 ≤ n) {z : ℂ} (hz_re : 0 ≤ z.re) :
    IntegrableOn (newmanRemIntegrand (n / 4) g z) (Ioc 0 a) volume ∧
      rayCauchyIntegral a g z - newmanRayRationalApprox a g n z =
        ∫ t in Ioc 0 a, newmanRemIntegrand (n / 4) g z t := by
  set m : ℕ := n / 4; have hm : 1 ≤ m := by omega
  let F : ℝ → ℂ[X] := fun t ↦
    if 0 < t then Polynomial.C (g t) * newmanKernelNumPoly m (-(t : ℂ)) else 0
  have hdeg : ∀ t, (F t).natDegree ≤ 4 * m - 1 := fun t ↦ by
    dsimp [F]; by_cases ht : 0 < t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_newmanKernelNumPoly_le hm _)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]; simp
  have hint_k : ∀ k, IntervalIntegrable (fun t ↦ (F t).coeff k) volume 0 a :=
    intervalIntegrable_newmanKernel_coeff ha₀ ha₁ hδ hB₀ hg_cont hg_bdd hm
  have hint_ev : IntervalIntegrable (fun t ↦ (F t).eval z) volume 0 a :=
    (IntervalIntegrable.sum (Finset.range (4 * m)) fun k _ ↦
      (hint_k k).mul_const (z ^ k)).congr fun t _ ↦ by
      rw [Finset.sum_apply]
      exact (Polynomial.eval_eq_sum_range' (by have := hdeg t; omega) z).symm
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀.le).mp
    (intervalIntegrable_rayCauchy_of_re_nonneg ha₀ hδ hB₀ hg_cont hg_bdd hz_re)
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀.le).mp
    (hint_ev.div_const ((newmanDenPoly m).eval z))
  have hpt : EqOn (fun t ↦ g t / (-(t : ℂ) - z) - (F t).eval z / (newmanDenPoly m).eval z)
      (newmanRemIntegrand m g z) (Ioc 0 a) := fun t ht ↦ by
    dsimp [F, newmanRemIntegrand]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.1 h),
      Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc, show g t / (-(t : ℂ) - z) -
        g t * ((newmanKernelNumPoly m (-(t : ℂ))).eval z / (newmanDenPoly m).eval z) =
        g t * ((-(t : ℂ) - z)⁻¹ -
          (newmanKernelNumPoly m (-(t : ℂ))).eval z / (newmanDenPoly m).eval z) by ring,
      newmanKernel_remainder_identity m ht.1 hz_re]
  refine ⟨(h1.sub h2).congr_fun hpt measurableSet_Ioc, ?_⟩
  have hr_eq : newmanRayRationalApprox a g n z =
      ∫ t in Ioc 0 a, (F t).eval z / (newmanDenPoly m).eval z := by
    simp only [newmanRayRationalApprox, hn4, ↓reduceIte, newmanRayNumPoly]
    change (polyIntervalIntegral 0 a (4 * m - 1) F).eval z / (newmanDenPoly m).eval z = _
    rw [eval_polyIntervalIntegral (fun t _ ↦ hdeg t) (fun k _ ↦ hint_k k) z,
      ← intervalIntegral.integral_div, intervalIntegral.integral_of_le ha₀.le]
  rw [rayCauchyIntegral_apply, intervalIntegral.integral_of_le ha₀.le, hr_eq, ← integral_sub h1 h2]
  exact setIntegral_congr_fun measurableSet_Ioc hpt

/-- **Ray-Cauchy rational kernel approximation**: root-exponential $O(e^{-C\sqrt{n}})$ uniform
approximation on `closedRightSector ρ Θ'` paired with geometric interior convergence on every
compact subset avoiding $0$. -/
theorem exists_rational_approx_rayCauchyIntegral {a ρ Θ' δ B₀ : ℝ}
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (_hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hΘ₀ : 0 < Θ') (hΘ₁ : Θ' < Real.pi / 2) (hδ : 0 < δ) (hB₀ : 0 ≤ B₀)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Ioc 0 a))
    (hg_bdd : ∀ t ∈ Ioc 0 a, ‖g t‖ ≤ B₀ * t ^ δ) :
    ∃ r : ℕ → (ℂ → ℂ),
      (∀ n ≥ 1, IsRationalOfDegOn n (closedRightSector ρ Θ') (r n)) ∧
      (∃ C > (0 : ℝ),
        (fun n : ℕ ↦ Complex.supNormOn (closedRightSector ρ Θ')
          (fun z ↦ rayCauchyIntegral a g z - r n z)) =O[atTop]
          (fun n : ℕ ↦ Real.exp (-C * Real.sqrt n))) ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ closedRightSector ρ Θ' → (0 : ℂ) ∉ E →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ rayCauchyIntegral a g z - r n z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  let r := newmanRayRationalApprox a g
  refine ⟨r, fun n hn ↦ isRationalOfDegOn_newmanRayRationalApprox a g hΘ₀ hΘ₁ hn, ?_, ?_⟩
  · set η : ℝ := min (δ / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
    have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hδη_pos : 0 < δ - η := by have := min_le_left (δ / 2) (1 / 2); linarith
    have hcos_pos : 0 < Real.cos Θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΘ₁⟩
    set C : ℝ := min (η / 6) (Real.cos Θ' / 96)
    have hC_pos : 0 < C := lt_min (by positivity) (by positivity)
    set M_const : ℝ := max (B₀ * (2 : ℝ) ^ η * a ^ (δ - η) / (δ - η)) (B₀ * a ^ δ / δ) + 1
    have hM_pos : 0 < M_const := by positivity
    refine ⟨C, hC_pos, Asymptotics.IsBigO.of_bound M_const
      (Filter.eventually_atTop.mpr ⟨256, fun n hn ↦ ?_⟩)⟩
    rw [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Complex.supNormOn_le (fun z hz ↦ ?_) (by positivity)
    set m : ℕ := n / 4; have hm64 : 64 ≤ m := by omega
    have hz_re : 0 ≤ z.re := re_nonneg_of_mem_closedRightSector hΘ₀.le hΘ₁.le hz
    have hz_sec1 : z ∈ closedRightSector 1 Θ' := mem_closedRightSector_iff.mpr
      ⟨(mem_closedRightSector_iff.mp hz).1.trans hρ₁, (mem_closedRightSector_iff.mp hz).2⟩
    obtain ⟨hrem_int, hdiff_eq⟩ :=
      rayCauchy_sub_and_integrableOn_newmanRem (n := n) ha₀ ha₁ hδ hB₀ hg_cont hg_bdd
        (by omega) hz_re
    have hsqrt_m_ge : Real.sqrt n / 3 ≤ Real.sqrt m := by
      have hsq : (Real.sqrt n / 3) ^ 2 ≤ m := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have : (n : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 9 * m)
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    set ε_m : ℝ := Real.exp (-((m : ℝ) - 1) / Real.sqrt m)
    have hε_pos : 0 < ε_m := Real.exp_pos _
    have hz_norm_le : ‖z‖ ≤ ρ := (mem_closedRightSector_iff.mp hz).1
    by_cases hz_small : ‖z‖ ≤ 2 * ε_m
    · have hpt : ∀ t ∈ Ioc 0 a,
          ‖newmanRemIntegrand m g z t‖ ≤ (B₀ * (2 * ε_m) ^ η) * t ^ ((δ - η) - 1) := fun t ht ↦ by
        dsimp [newmanRemIntegrand]; rw [norm_mul, norm_div, norm_mul, norm_mul, mul_div_assoc]
        have hsh_le := norm_eval_shirokovPoly_le_one two_pos m
          (neg_sub_neg_mem_shirokovSquare_two ha₁ hρ₁ ht hz_norm_le hz_re)
        set Q : ℝ := ‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ *
          ‖(shirokovPoly 2 m).eval (-(z - (-(t : ℂ))))‖ / ‖-(t : ℂ) - z‖
        have hQ_nn : 0 ≤ Q := by positivity
        have hden_ge := norm_neg_ofReal_sub_ge_of_re_nonneg ht.1.le hz_re
        have hA_le := norm_newmanRatio_le_norm m hz_re
        have hQ_le1 : Q ≤ 1 := div_le_one_of_le₀
          ((mul_le_of_le_one_right (norm_nonneg _) hsh_le).trans (hA_le.trans hden_ge.2))
          (norm_nonneg _)
        have hQ_le_div : Q ≤ 2 * ε_m / t := div_le_div₀ (by positivity)
          ((mul_le_of_le_one_right (norm_nonneg _) hsh_le).trans (hA_le.trans hz_small))
          ht.1 hden_ge.1
        have hQ_rpow : Q ≤ (2 * ε_m) ^ η * t ^ (-η) := by
          have h1 : Q ≤ Q ^ η := by
            rcases eq_or_lt_of_le hQ_nn with h0 | hpos
            · rw [← h0, Real.zero_rpow hη_pos.ne']
            · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hQ_le1 hη_le1
          exact h1.trans ((Real.rpow_le_rpow hQ_nn hQ_le_div hη_pos.le).trans_eq
            (by rw [Real.div_rpow (by positivity) ht.1.le, div_eq_mul_inv, Real.rpow_neg ht.1.le]))
        have hg_B : ‖g t‖ * ‖(newmanDenPoly m).eval (-(t : ℂ)) /
            (newmanNumPoly m).eval (-(t : ℂ))‖ ≤ B₀ * t ^ (δ - 1) :=
          (mul_le_mul (hg_bdd t ht) (norm_newmanDen_div_num_neg_le ht.1 (ht.2.trans ha₁))
            (norm_nonneg _) (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le δ))).trans_eq
            (by rw [mul_one_div, mul_div_assoc, ← Real.rpow_sub_one ht.1.ne'])
        have h_prod : ‖g t‖ * (‖(newmanDenPoly m).eval (-(t : ℂ)) /
            (newmanNumPoly m).eval (-(t : ℂ))‖ * ‖(newmanNumPoly m).eval z /
              (newmanDenPoly m).eval z‖ * (‖(shirokovPoly 2 m).eval (-(z - -(t : ℂ)))‖ /
                ‖-(t : ℂ) - z‖)) ≤ (B₀ * (2 * ε_m) ^ η) * t ^ ((δ - η) - 1) := calc
          _ = (‖g t‖ * ‖(newmanDenPoly m).eval (-(t : ℂ)) /
              (newmanNumPoly m).eval (-(t : ℂ))‖) * Q := by dsimp [Q]; ring
          _ ≤ (B₀ * t ^ (δ - 1)) * ((2 * ε_m) ^ η * t ^ (-η)) :=
              mul_le_mul hg_B hQ_rpow hQ_nn (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le _))
          _ = (B₀ * (2 * ε_m) ^ η) * (t ^ (δ - 1) * t ^ (-η)) := by ring
          _ = (B₀ * (2 * ε_m) ^ η) * t ^ ((δ - η) - 1) := by
              rw [← Real.rpow_add ht.1]; congr 2; ring
        exact h_prod
      have hint_dom : IntegrableOn (fun t : ℝ ↦ (B₀ * (2 * ε_m) ^ η) * t ^ ((δ - η) - 1))
          (Ioc 0 a) volume := integrableOn_const_mul_rpow_sub_one ha₀.le hδη_pos _
      have hint_le : ‖rayCauchyIntegral a g z - r n z‖ ≤
          (B₀ * (2 : ℝ) ^ η * a ^ (δ - η) / (δ - η)) * ε_m ^ η := by
        rw [hdiff_eq]; refine (norm_integral_le_integral_norm _).trans
          ((setIntegral_mono_on hrem_int.norm hint_dom measurableSet_Ioc hpt).trans_eq ?_)
        rw [integral_const_mul, integral_Ioc_rpow_sub_one ha₀.le hδη_pos,
          Real.mul_rpow two_pos.le hε_pos.le]; ring
      have hε_decay : ε_m ^ η ≤ Real.exp (-C * Real.sqrt n) := by
        dsimp [ε_m]; rw [← Real.exp_mul, Real.exp_le_exp]
        have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
        have h1 : Real.sqrt m / 2 ≤ ((m : ℝ) - 1) / Real.sqrt m := by
          rw [div_le_div_iff₀ two_pos hm_pos, mul_comm (Real.sqrt m),
            Real.mul_self_sqrt (Nat.cast_nonneg m)]
          have : (64 : ℝ) ≤ m := by exact_mod_cast hm64
          linarith
        have hc1 : C * Real.sqrt n ≤ (η / 2) * Real.sqrt m := by
          have : C ≤ η / 6 := min_le_left _ _; nlinarith [Real.sqrt_nonneg n]
        have hc2 : (η / 2) * Real.sqrt m ≤ η * (((m : ℝ) - 1) / Real.sqrt m) :=
          (by ring : (η / 2) * Real.sqrt m = η * (Real.sqrt m / 2)).trans_le
            (mul_le_mul_of_nonneg_left h1 hη_pos.le)
        have hneg_eq : (-((m : ℝ) - 1) / Real.sqrt m) * η =
            -(η * (((m : ℝ) - 1) / Real.sqrt m)) := by ring
        linarith
      have hM_ge : B₀ * (2 : ℝ) ^ η * a ^ (δ - η) / (δ - η) ≤ M_const := by
        have hle := le_max_left (B₀ * (2 : ℝ) ^ η * a ^ (δ - η) / (δ - η)) (B₀ * a ^ δ / δ)
        dsimp [M_const]; linarith
      exact hint_le.trans (mul_le_mul hM_ge hε_decay (Real.rpow_nonneg hε_pos.le η) hM_pos.le)
    · push Not at hz_small
      have hA_exp := norm_newmanRatio_le_exp_of_gt_two_eps hΘ₀ hΘ₁ hm64 hz_sec1 hz_small
      set E_fac : ℝ := Real.exp (-(Real.cos Θ' / 32) * Real.sqrt m)
      have hpt : ∀ t ∈ Ioc 0 a, ‖newmanRemIntegrand m g z t‖ ≤ (B₀ * E_fac) * t ^ (δ - 1) :=
        fun t ht ↦ by
          dsimp [newmanRemIntegrand]; rw [norm_mul, norm_div, norm_mul, norm_mul, mul_div_assoc]
          have hsh_le := norm_eval_shirokovPoly_le_one two_pos m
            (neg_sub_neg_mem_shirokovSquare_two ha₁ hρ₁ ht hz_norm_le hz_re)
          have hden_ge := norm_neg_ofReal_sub_ge_of_re_nonneg ht.1.le hz_re
          have hQ_le : ‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ *
              ‖(shirokovPoly 2 m).eval (-(z - (-(t : ℂ))))‖ / ‖-(t : ℂ) - z‖ ≤ E_fac := by
            rw [div_le_iff₀ (lt_of_lt_of_le ht.1 hden_ge.1)]
            exact ((mul_le_of_le_one_right (norm_nonneg _) hsh_le).trans hA_exp).trans
              ((mul_le_mul_of_nonneg_right hden_ge.2 (Real.exp_pos _).le).trans_eq (mul_comm _ _))
          have hg_B : ‖g t‖ * ‖(newmanDenPoly m).eval (-(t : ℂ)) /
              (newmanNumPoly m).eval (-(t : ℂ))‖ ≤ B₀ * t ^ (δ - 1) :=
            (mul_le_mul (hg_bdd t ht) (norm_newmanDen_div_num_neg_le ht.1 (ht.2.trans ha₁))
              (norm_nonneg _) (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le δ))).trans_eq
              (by rw [mul_one_div, mul_div_assoc, ← Real.rpow_sub_one ht.1.ne'])
          exact calc
            ‖g t‖ * (‖(newmanDenPoly m).eval (-(t : ℂ)) /
                (newmanNumPoly m).eval (-(t : ℂ))‖ * ‖(newmanNumPoly m).eval z /
                  (newmanDenPoly m).eval z‖ * (‖(shirokovPoly 2 m).eval (-(z - -(t : ℂ)))‖ /
                    ‖-(t : ℂ) - z‖))
              = (‖g t‖ * ‖(newmanDenPoly m).eval (-(t : ℂ)) /
                  (newmanNumPoly m).eval (-(t : ℂ))‖) * (‖(newmanNumPoly m).eval z /
                    (newmanDenPoly m).eval z‖ * ‖(shirokovPoly 2 m).eval (-(z - -(t : ℂ)))‖ /
                      ‖-(t : ℂ) - z‖) := by ring
            _ ≤ (B₀ * t ^ (δ - 1)) * E_fac :=
                mul_le_mul hg_B hQ_le (by positivity)
                  (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le _))
            _ = (B₀ * E_fac) * t ^ (δ - 1) := by ring
      have hint_dom : IntegrableOn (fun t : ℝ ↦ (B₀ * E_fac) * t ^ (δ - 1)) (Ioc 0 a) volume :=
        integrableOn_const_mul_rpow_sub_one ha₀.le hδ _
      have hint_le : ‖rayCauchyIntegral a g z - r n z‖ ≤ (B₀ * a ^ δ / δ) * E_fac := by
        rw [hdiff_eq]; refine (norm_integral_le_integral_norm _).trans
          ((setIntegral_mono_on hrem_int.norm hint_dom measurableSet_Ioc hpt).trans_eq ?_)
        rw [integral_const_mul, integral_Ioc_rpow_sub_one ha₀.le hδ]; ring
      have hE_le : E_fac ≤ Real.exp (-C * Real.sqrt n) := by
        dsimp [E_fac]; rw [Real.exp_le_exp]
        have : C ≤ Real.cos Θ' / 96 := min_le_right _ _
        nlinarith [Real.sqrt_nonneg n]
      have hM_ge : B₀ * a ^ δ / δ ≤ M_const := by
        have hle := le_max_right (B₀ * (2 : ℝ) ^ η * a ^ (δ - η) / (δ - η)) (B₀ * a ^ δ / δ)
        dsimp [M_const]; linarith
      exact hint_le.trans (mul_le_mul hM_ge hE_le (Real.exp_pos _).le hM_pos.le)
  · intro E hE_comp hE_sub h0_notMem
    rcases E.eq_empty_or_nonempty with rfl | hE_ne
    · refine ⟨1, zero_lt_one, ?_⟩; simp
    · obtain ⟨z₀, hz₀E, hz₀_min⟩ := hE_comp.exists_isMinOn hE_ne Complex.continuous_re.continuousOn
      have hz₀_pos : 0 < z₀.re := re_pos_of_mem_closedRightSector_of_ne_zero hΘ₀.le hΘ₁
        (hE_sub hz₀E) (fun h0 ↦ h0_notMem (h0 ▸ hz₀E))
      set ε' : ℝ := min (z₀.re / 4) (1 / 2)
      have hε'₀ : 0 < ε' := lt_min (by positivity) (by norm_num)
      have hε'₁ : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
      set c₀ : ℝ := ε' / 96
      refine ⟨c₀ / 2, by positivity, ereal_limsup_mul_exp_eq_zero_of_eventually_le
        (C := B₀ * a ^ δ / δ)
        (Filter.Eventually.of_forall fun _ ↦ Complex.supNormOn_nonneg _ _)
        (half_lt_self (by positivity))
        (Filter.eventually_atTop.mpr ⟨8, fun n hn ↦ ?_⟩)⟩
      set m : ℕ := n / 4
      have hm_ge : (n : ℝ) / 8 ≤ m := by
        have : (n : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * m)
        linarith
      refine Complex.supNormOn_le (fun z hzE ↦ ?_) (mul_nonneg (div_nonneg (mul_nonneg hB₀
        (Real.rpow_nonneg ha₀.le δ)) hδ.le) (Real.exp_pos _).le)
      have hz := hE_sub hzE; have hz_norm_le : ‖z‖ ≤ ρ := (mem_closedRightSector_iff.mp hz).1
      have hz_re_ge : z₀.re ≤ z.re := (hz₀_min hzE).out
      have hz_re : 0 ≤ z.re := hz₀_pos.le.trans hz_re_ge
      obtain ⟨hrem_int, hdiff_eq⟩ :=
        rayCauchy_sub_and_integrableOn_newmanRem (n := n) ha₀ ha₁ hδ hB₀ hg_cont hg_bdd
          (by omega) hz_re
      set S_fac : ℝ := Real.exp (-(ε' / 12) * m)
      have hpt : ∀ t ∈ Ioc 0 a, ‖newmanRemIntegrand m g z t‖ ≤ (B₀ * S_fac) * t ^ (δ - 1) :=
        fun t ht ↦ by
          dsimp [newmanRemIntegrand]; rw [norm_mul, norm_div, norm_mul, norm_mul, mul_div_assoc]
          have hsh_mem := neg_sub_neg_mem_shirokovSquare_two ha₁ hρ₁ ht hz_norm_le hz_re
          have hsh_re : (-(z - (-(t : ℂ)))).re ≤ -ε' * 2 := by
            have : ε' ≤ z₀.re / 4 := min_le_left _ _
            rw [show (-(z - (-(t : ℂ)))).re = -z.re - t by simp; ring]; linarith [ht.1]
          have hsh_exp := norm_eval_shirokovPoly_le_exp_of_re_le two_pos hε'₀ hε'₁ m hsh_mem hsh_re
          have hden_ge := norm_neg_ofReal_sub_ge_of_re_nonneg ht.1.le hz_re
          have hQ_le : ‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ *
              ‖(shirokovPoly 2 m).eval (-(z - (-(t : ℂ))))‖ / ‖-(t : ℂ) - z‖ ≤ S_fac := by
            rw [div_le_iff₀ (lt_of_lt_of_le ht.1 hden_ge.1)]
            exact (mul_le_mul (norm_newmanRatio_le_norm m hz_re) hsh_exp (norm_nonneg _)
              (norm_nonneg z)).trans
              ((mul_le_mul_of_nonneg_right hden_ge.2 (Real.exp_pos _).le).trans_eq (mul_comm _ _))
          have hg_B : ‖g t‖ * ‖(newmanDenPoly m).eval (-(t : ℂ)) /
              (newmanNumPoly m).eval (-(t : ℂ))‖ ≤ B₀ * t ^ (δ - 1) :=
            (mul_le_mul (hg_bdd t ht) (norm_newmanDen_div_num_neg_le ht.1 (ht.2.trans ha₁))
              (norm_nonneg _) (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le δ))).trans_eq
              (by rw [mul_one_div, mul_div_assoc, ← Real.rpow_sub_one ht.1.ne'])
          exact calc
            ‖g t‖ * (‖(newmanDenPoly m).eval (-(t : ℂ)) / (newmanNumPoly m).eval (-(t : ℂ))‖ *
                ‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ *
                (‖(shirokovPoly 2 m).eval (-(z - -(t : ℂ)))‖ / ‖-(t : ℂ) - z‖))
              = (‖g t‖ * ‖(newmanDenPoly m).eval (-(t : ℂ)) /
                  (newmanNumPoly m).eval (-(t : ℂ))‖) *
                (‖(newmanNumPoly m).eval z / (newmanDenPoly m).eval z‖ *
                  ‖(shirokovPoly 2 m).eval (-(z - (-(t : ℂ))))‖ / ‖-(t : ℂ) - z‖) := by ring
            _ ≤ (B₀ * t ^ (δ - 1)) * S_fac :=
                mul_le_mul hg_B hQ_le (by positivity)
                  (mul_nonneg hB₀ (Real.rpow_nonneg ht.1.le _))
            _ = (B₀ * S_fac) * t ^ (δ - 1) := by ring
      have hint_dom : IntegrableOn (fun t : ℝ ↦ (B₀ * S_fac) * t ^ (δ - 1)) (Ioc 0 a) volume :=
        integrableOn_const_mul_rpow_sub_one ha₀.le hδ _
      have hint_le : ‖rayCauchyIntegral a g z - r n z‖ ≤ (B₀ * a ^ δ / δ) * S_fac := by
        rw [hdiff_eq]; refine (norm_integral_le_integral_norm _).trans
          ((setIntegral_mono_on hrem_int.norm hint_dom measurableSet_Ioc hpt).trans_eq ?_)
        rw [integral_const_mul, integral_Ioc_rpow_sub_one ha₀.le hδ]; ring
      refine hint_le.trans (mul_le_mul_of_nonneg_left ?_
        (div_nonneg (mul_nonneg hB₀ (Real.rpow_nonneg ha₀.le δ)) hδ.le))
      dsimp [S_fac, c₀]; rw [Real.exp_le_exp]; nlinarith [hm_ge, hε'₀]

/-! ### 2. Slit-Disc Keyhole Cauchy Integral Decomposition -/

/-- Outer circular-arc Cauchy integral $\frac{1}{2\pi} \int_{-\psi}^\psi \frac{f(R_1 e^{iy}) R_1
e^{iy}}{R_1 e^{iy} - z}\,dy$ on $\|z\| < R_1$. -/
noncomputable def slitArcIntegral (R₁ ψ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ y in (-ψ)..ψ,
    f ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I)) * ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I)) /
      ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I) - z)

@[simp, grind =] theorem slitArcIntegral_apply (R₁ ψ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    slitArcIntegral R₁ ψ f z = (1 / (2 * Real.pi : ℂ)) * ∫ y in (-ψ)..ψ,
      f ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I)) * ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I)) /
        ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I) - z) := by rfl

private lemma exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi {u : ℂ} (hre : u.re < 0)
    (him : |u.im| < Real.pi) : Complex.exp u ∈ slitUnitDisc := by
  rw [slitUnitDisc_eq_ball_diff, Set.mem_sdiff, mem_ball_zero_iff, Complex.norm_exp]
  refine ⟨Real.exp_lt_one_iff.mpr hre, fun ⟨hre_le, him_eq⟩ ↦ ?_⟩
  rw [Complex.exp_re] at hre_le; rw [Complex.exp_im] at him_eq
  have hsin0 : Real.sin u.im = 0 := (mul_eq_zero.mp him_eq).resolve_left (Real.exp_pos u.re).ne'
  rcases lt_trichotomy u.im 0 with hlt | h0 | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [(abs_lt.mp him).1])
    rw [Real.sin_neg] at hpos; linarith
  · rw [h0, Real.cos_zero, mul_one] at hre_le; linarith [Real.exp_pos u.re]
  · linarith [Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp him).2]

/-- Holomorphicity of `slitArcIntegral R₁ ψ f` on `ball 0 R₁` ($0 < R_1 < 1$, $0 < \psi < \pi$). -/
theorem differentiableOn_slitArcIntegral {R₁ ψ : ℝ} (hR₁₀ : 0 < R₁) (hR₁₁ : R₁ < 1)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f slitUnitDisc) :
    DifferentiableOn ℂ (slitArcIntegral R₁ ψ f) (ball 0 R₁) := by
  let γ : ℝ → ℂ := fun y ↦ (R₁ : ℂ) * Complex.exp ((y : ℂ) * I)
  let h_aux : ℂ → ℂ := fun w ↦ (1 / (2 * (Real.pi : ℂ) * I)) * f w
  have hderiv_γ : ∀ y : ℝ, deriv γ y = γ y * I := fun y ↦ by
    have hd : HasDerivAt γ ((R₁ : ℂ) * (Complex.exp ((y : ℂ) * I) * (1 * I))) y :=
      (((hasDerivAt_id y).ofReal_comp.mul_const I).cexp).const_mul (R₁ : ℂ)
    simpa [γ, mul_assoc] using hd.deriv
  have heq : slitArcIntegral R₁ ψ f = TauCeti.Contour.dixonH2 h_aux γ (-ψ) ψ := by
    ext z; rw [slitArcIntegral_apply, TauCeti.Contour.dixonH2_def,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hderiv_γ y]; dsimp [h_aux, γ]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hI, hpi]
  rw [heq]; intro z hz
  have hγ_cont : ContinuousOn γ (uIcc (-ψ) ψ) := by fun_prop
  have hoff : ∀ y ∈ uIcc (-ψ) ψ, γ y ≠ z := fun y _ h0 ↦ by
    have hn : ‖γ y‖ = R₁ := by simp [γ, Complex.norm_real, Real.norm_of_nonneg hR₁₀.le]
    rw [h0] at hn; exact (mem_ball_zero_iff.mp hz).ne hn
  have hγ_slit : ∀ y ∈ uIcc (-ψ) ψ, γ y ∈ slitUnitDisc := fun y hy ↦ by
    rw [uIcc_of_le (by linarith)] at hy
    have heq_u : γ y = Complex.exp ((Real.log R₁ : ℂ) + (y : ℂ) * I) := by
      dsimp [γ]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR₁₀]
    rw [heq_u]; exact exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
      (by simp [Real.log_neg hR₁₀ hR₁₁]) (by simp [(abs_le.mpr hy).trans_lt hψ₁])
  have hint : IntervalIntegrable (fun y ↦ h_aux (γ y) / (γ y - z) * deriv γ y) volume (-ψ) ψ :=
    (((continuousOn_const.mul (hf_diff.continuousOn.comp hγ_cont hγ_slit)).div
      (hγ_cont.sub continuousOn_const) fun y hy ↦ sub_ne_zero.mpr (hoff y hy)).mul
      ((hγ_cont.mul continuousOn_const).congr fun y _ ↦ hderiv_γ y)).intervalIntegrable
  exact (TauCeti.Contour.hasDerivAt_dixonH2 hγ_cont hoff).differentiableAt
    |>.differentiableWithinAt

private lemma exists_global_rpow_bound_slitUnitDisc {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf_bdd : ∃ B : ℝ, ∀ z ∈ slitUnitDisc, ‖f z‖ ≤ B)
    (hf_zero : f =O[𝓝[insert (0 : ℂ) slitUnitDisc] (0 : ℂ)] (fun z : ℂ ↦ ‖z‖ ^ δ)) :
    f 0 = 0 ∧ ∃ B₁ ≥ (0 : ℝ), ∀ z ∈ slitUnitDisc, ‖f z‖ ≤ B₁ * ‖z‖ ^ δ := by
  obtain ⟨B, hB⟩ := hf_bdd; obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := hf_zero.exists_pos
  rw [Asymptotics.isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀_ev
  obtain ⟨r_z, hr_z, hnear⟩ := hC₀_ev
  have hf0 : f 0 = 0 := norm_le_zero_iff.mp <| by
    simpa [Real.zero_rpow hδ.ne'] using hnear (by simp [hr_z]) (mem_insert 0 slitUnitDisc)
  set B₁ : ℝ := max C₀ (max B 0 / r_z ^ δ)
  refine ⟨hf0, B₁, le_trans hC₀_pos.le (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hlt : ‖z‖ < r_z
  · have h1 := hnear (by simpa using hlt) (mem_insert_of_mem 0 hz)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) δ)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg z) δ))
  · push Not at hlt
    calc ‖f z‖ ≤ max B 0 := (hB z hz).trans (le_max_left _ _)
      _ = (max B 0 / r_z ^ δ) * r_z ^ δ := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_z δ).ne']
      _ ≤ B₁ * ‖z‖ ^ δ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hr_z.le hlt hδ.le)
          (Real.rpow_nonneg hr_z.le δ) (le_trans hC₀_pos.le (le_max_left _ _))

/-- **Keyhole Cauchy integral decomposition on `slitUnitDisc`**: on `closedRightSector ρ Θ`,
$f(z)$ decomposes into `slitArcIntegral R₁ (π - η) f z` plus two rotated `rayCauchyIntegral`s. -/
theorem slitUnitDisc_cauchy_eq {Θ ρ R₁ η δ : ℝ}
    (hΘ₀ : 0 ≤ Θ) (hΘ₁ : Θ < Real.pi / 2) (hρ₀ : 0 < ρ) (hρR : ρ < R₁) (hR₁ : R₁ < 1)
    (hη₀ : 0 < η) (hsum : Θ + η < Real.pi / 2) (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f slitUnitDisc)
    (hf_bdd : ∃ B : ℝ, ∀ z ∈ slitUnitDisc, ‖f z‖ ≤ B)
    (hf_zero : f =O[𝓝[insert (0 : ℂ) slitUnitDisc] (0 : ℂ)] (fun z : ℂ ↦ ‖z‖ ^ δ)) :
    let ψ : ℝ := Real.pi - η
    let g_pos : ℝ → ℂ := fun t ↦ f (-(t : ℂ) * Complex.exp (-(η : ℂ) * I))
    let g_neg : ℝ → ℂ := fun t ↦ -f (-(t : ℂ) * Complex.exp ((η : ℂ) * I))
    (∃ B₁ ≥ (0 : ℝ), ContinuousOn g_pos (Ioc 0 R₁) ∧ ContinuousOn g_neg (Ioc 0 R₁) ∧
      (∀ t ∈ Ioc 0 R₁, ‖g_pos t‖ ≤ B₁ * t ^ δ) ∧ (∀ t ∈ Ioc 0 R₁, ‖g_neg t‖ ≤ B₁ * t ^ δ)) ∧
    ∀ z ∈ closedRightSector ρ Θ,
      f z = slitArcIntegral R₁ ψ f z +
        (1 / (2 * (Real.pi : ℂ) * I)) *
          rayCauchyIntegral R₁ g_pos (Complex.exp ((η : ℂ) * I) * z) +
        (1 / (2 * (Real.pi : ℂ) * I)) *
          rayCauchyIntegral R₁ g_neg (Complex.exp (-(η : ℂ) * I) * z) := by
  intro ψ g_pos g_neg
  have hR₁_pos : 0 < R₁ := lt_trans hρ₀ hρR
  have hψ_gt : Real.pi / 2 < ψ := by linarith
  have hψ_lt : ψ < Real.pi := by linarith
  obtain ⟨hf0, B₁, hB₁, hf_rpow⟩ := exists_global_rpow_bound_slitUnitDisc hδ hf_bdd hf_zero
  have hexp_top : ∀ x : ℝ, Complex.exp ((x : ℂ) + (ψ : ℂ) * I) =
      -(Real.exp x : ℂ) * Complex.exp (-(η : ℂ) * I) := fun x ↦ by
    rw [Complex.exp_add, ← Complex.ofReal_exp, show (ψ : ℂ) * I =
        (Real.pi : ℂ) * I + (-(η : ℂ) * I) by dsimp [ψ]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hexp_bot : ∀ x : ℝ, Complex.exp ((x : ℂ) + ((-ψ : ℝ) : ℂ) * I) =
      -(Real.exp x : ℂ) * Complex.exp ((η : ℂ) * I) := fun x ↦ by
    rw [Complex.exp_add, ← Complex.ofReal_exp, show ((-ψ : ℝ) : ℂ) * I =
        -((Real.pi : ℂ) * I) + (η : ℂ) * I by dsimp [ψ]; push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hray_pos_mem : ∀ t ∈ Ioc 0 R₁, -(t : ℂ) * Complex.exp (-(η : ℂ) * I) ∈ slitUnitDisc :=
    fun t ht ↦ by
      have heq := (hexp_top (Real.log t)).trans (by rw [Real.exp_log ht.1])
      rw [← heq]; exact exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
        (by simp [Real.log_neg ht.1 (ht.2.trans_lt hR₁)])
        (by simp [abs_of_pos (lt_trans (by positivity) hψ_gt), hψ_lt])
  have hray_neg_mem : ∀ t ∈ Ioc 0 R₁, -(t : ℂ) * Complex.exp ((η : ℂ) * I) ∈ slitUnitDisc :=
    fun t ht ↦ by
      have heq := (hexp_bot (Real.log t)).trans (by rw [Real.exp_log ht.1])
      rw [← heq]; refine exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
        (by simp [Real.log_neg ht.1 (ht.2.trans_lt hR₁)]) ?_
      simp [abs_of_pos (lt_trans (by positivity) hψ_gt), hψ_lt]
  have hg_pos_cont : ContinuousOn g_pos (Ioc 0 R₁) :=
    hf_diff.continuousOn.comp (by fun_prop) hray_pos_mem
  have hg_neg_cont : ContinuousOn g_neg (Ioc 0 R₁) :=
    (hf_diff.continuousOn.comp (by fun_prop) hray_neg_mem).neg
  have hg_pos_bdd : ∀ t ∈ Ioc 0 R₁, ‖g_pos t‖ ≤ B₁ * t ^ δ := fun t ht ↦
    (hf_rpow _ (hray_pos_mem t ht)).trans_eq (by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        show -(η : ℂ) * I = ((-η : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  have hg_neg_bdd : ∀ t ∈ Ioc 0 R₁, ‖g_neg t‖ ≤ B₁ * t ^ δ := fun t ht ↦ by
    dsimp [g_neg]; rw [norm_neg]
    exact (hf_rpow _ (hray_neg_mem t ht)).trans_eq (by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one])
  refine ⟨⟨B₁, hB₁, hg_pos_cont, hg_neg_cont, hg_pos_bdd, hg_neg_bdd⟩, ?_⟩
  have hformula_ne : ∀ z₀ ∈ closedRightSector ρ Θ, z₀ ≠ 0 →
      f z₀ = slitArcIntegral R₁ ψ f z₀ +
        (1 / (2 * (Real.pi : ℂ) * I)) *
          rayCauchyIntegral R₁ g_pos (Complex.exp ((η : ℂ) * I) * z₀) +
        (1 / (2 * (Real.pi : ℂ) * I)) *
          rayCauchyIntegral R₁ g_neg (Complex.exp (-(η : ℂ) * I) * z₀) := by
    intro z₀ hz₀ hz₀_ne
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    have hz₀_norm_le : ‖z₀‖ ≤ ρ := (mem_closedRightSector_iff.mp hz₀).1
    have hz₀_re_pos : 0 < z₀.re := re_pos_of_mem_closedRightSector_of_ne_zero hΘ₀ hΘ₁ hz₀ hz₀_ne
    let Ω : Set ℂ := Iio (0 : ℝ) ×ℂ Ioo (-Real.pi) Real.pi
    have hΩ_open : IsOpen Ω := isOpen_Iio.reProdIm isOpen_Ioo
    have hΩ_conv : Convex ℝ Ω := fun u hu v hv a b ha hb hab ↦ by
      have hu' := Complex.mem_reProdIm.mp hu; have hv' := Complex.mem_reProdIm.mp hv
      refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
      · simpa [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] using
          convex_Iio (0 : ℝ) hu'.1 hv'.1 ha hb hab
      · simpa [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] using
          convex_Ioo (-Real.pi) Real.pi hu'.2 hv'.2 ha hb hab
    set u₀ : ℂ := Complex.log z₀
    have hexp_u₀ : Complex.exp u₀ = z₀ := Complex.exp_log hz₀_ne
    have hu₀_im_lt : |u₀.im| < Real.pi / 2 := by
      rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₀_re_pos)
    have hu₀_Ω : u₀ ∈ Ω := Complex.mem_reProdIm.mpr
      ⟨by rw [mem_Iio, Complex.log_re]
          exact Real.log_neg hz₀_pos (hz₀_norm_le.trans_lt (hρR.trans hR₁)),
       abs_lt.mp (hu₀_im_lt.trans (by linarith [Real.pi_pos]))⟩
    let H : ℂ → ℂ := fun u ↦
      if u = u₀ then f z₀ else f (Complex.exp u) * Complex.exp u * (u - u₀) / (Complex.exp u - z₀)
    have hexp_ne_z₀ : ∀ u ∈ Ω, u ≠ u₀ → Complex.exp u ≠ z₀ := fun u hu hne heq ↦ by
      rw [← hexp_u₀, Complex.exp_eq_exp_iff_exists_int] at heq
      obtain ⟨m_int, hm_eq⟩ := heq; have him := congrArg im hm_eq; simp at him
      have h1 := (Complex.mem_reProdIm.mp hu).2; have h2 := abs_lt.mp hu₀_im_lt
      have hm0 : m_int = 0 := by
        by_contra hm_ne; rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have : (m_int : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
        · have : (1 : ℝ) ≤ m_int := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
      apply hne; rw [hm0] at hm_eq; simpa using hm_eq
    have hH_diff : DifferentiableOn ℂ H Ω := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hΩ_open.mem_nhds hu₀_Ω)]
      refine ⟨DifferentiableOn.congr (f := fun u ↦
          f (Complex.exp u) * Complex.exp u * (u - u₀) / (Complex.exp u - z₀)) (fun u hu ↦ ?_)
        (fun u hu ↦ by dsimp [H]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu.2), ?_⟩
      · have hexp_slit := exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
          (Complex.mem_reProdIm.mp hu.1).1 (abs_lt.mpr (Complex.mem_reProdIm.mp hu.1).2)
        have hfu : DifferentiableAt ℂ (fun w ↦ f (Complex.exp w)) u :=
          (hf_diff.differentiableAt (isOpen_slitUnitDisc.mem_nhds hexp_slit)).comp u
            Complex.differentiable_exp.differentiableAt
        exact (((hfu.mul Complex.differentiable_exp.differentiableAt).mul
          (differentiableAt_id.sub (differentiableAt_const u₀))).div
          (Complex.differentiable_exp.differentiableAt.sub (differentiableAt_const z₀))
          (sub_ne_zero.mpr (hexp_ne_z₀ u hu.1 hu.2))).differentiableWithinAt
      · have hexp_slit : z₀ ∈ slitUnitDisc := hexp_u₀ ▸ exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
          (Complex.mem_reProdIm.mp hu₀_Ω).1 (abs_lt.mpr (Complex.mem_reProdIm.mp hu₀_Ω).2)
        have hf_cont_z₀ : ContinuousAt f (Complex.exp u₀) :=
          hexp_u₀ ▸ (hf_diff.differentiableAt (isOpen_slitUnitDisc.mem_nhds hexp_slit)).continuousAt
        have hf_cont : ContinuousAt (fun u ↦ f (Complex.exp u) * Complex.exp u) u₀ :=
          (hf_cont_z₀.comp Complex.continuous_exp.continuousAt).mul
            Complex.continuous_exp.continuousAt
        have hslope : Tendsto (fun u ↦ (Complex.exp u - z₀) / (u - u₀)) (𝓝[≠] u₀) (𝓝 z₀) := by
          have hd := hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp u₀)
          rw [hexp_u₀] at hd
          exact hd.congr fun u ↦ by simp only [slope_def_field, hexp_u₀]
        have hlim : Tendsto (fun u ↦
            f (Complex.exp u) * Complex.exp u * ((Complex.exp u - z₀) / (u - u₀))⁻¹)
            (𝓝[≠] u₀) (𝓝 (H u₀)) := by
          have h1 : Tendsto (fun u ↦ f (Complex.exp u) * Complex.exp u)
              (𝓝[≠] u₀) (𝓝 (f z₀ * z₀)) := by
            simpa [Function.comp_def, hexp_u₀] using hf_cont.tendsto.mono_left nhdsWithin_le_nhds
          simpa [H, mul_inv_cancel_right₀ hz₀_ne] using h1.mul (hslope.inv₀ hz₀_ne)
        have hlim_ne : Tendsto H (𝓝[≠] u₀) (𝓝 (H u₀)) :=
          hlim.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun u hu ↦ by
            have hne' : u ≠ u₀ := hu
            dsimp [H]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne', inv_div, mul_div_assoc]))
        refine Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ?_
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim_ne
        obtain ⟨δ₀, hδ₀, hball⟩ := hlim_ne ε hε
        refine ⟨δ₀, hδ₀, fun {u} hu ↦ ?_⟩
        by_cases heq : u = u₀
        · subst heq; simpa using hε
        · exact hball heq hu
    let Φ : ℂ → ℂ := fun u ↦ f (Complex.exp u) * Complex.exp u / (Complex.exp u - z₀)
    set Δ : ℂ := 2 * (Real.pi : ℂ) * I * f z₀ -
      (I • (∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log R₁ : ℂ) + (y : ℂ) * I)) +
        rayCauchyIntegral R₁ g_pos (Complex.exp ((η : ℂ) * I) * z₀) +
        rayCauchyIntegral R₁ g_neg (Complex.exp (-(η : ℂ) * I) * z₀))
    have hΔ_zero : Δ = 0 := by
      apply norm_le_zero_iff.mp
      set r_lim : ℝ := ‖z₀‖ / 2; have hr_lim : 0 < r_lim := half_pos hz₀_pos
      have h_bound : ∀ r₀ ∈ Ioo 0 r_lim,
          ‖Δ‖ ≤ (2 * B₁ / δ + 4 * Real.pi * B₁ * R₁ / ‖z₀‖) * r₀ ^ δ := by
        intro r₀ ⟨hr₀_pos, hr₀_lt⟩
        have hr₀_lt_norm : r₀ < ‖z₀‖ := hr₀_lt.trans (half_lt_self hz₀_pos)
        have hr₀_lt_R₁ : r₀ < R₁ := hr₀_lt_norm.trans (hz₀_norm_le.trans_lt hρR)
        set z_BL : ℂ := (Real.log r₀ : ℂ) + ((-ψ : ℝ) : ℂ) * I
        set w_TR : ℂ := (Real.log R₁ : ℂ) + (ψ : ℂ) * I
        have hBL_re : z_BL.re = Real.log r₀ := by simp [z_BL]
        have hBL_im : z_BL.im = -ψ := by simp [z_BL]
        have hTR_re : w_TR.re = Real.log R₁ := by simp [w_TR]
        have hTR_im : w_TR.im = ψ := by simp [w_TR]
        have hrect_sub : Rectangle z_BL w_TR ⊆ Ω := fun u hu ↦ by
          have hre_mem : u.re ∈ uIcc (Real.log r₀) (Real.log R₁) := hBL_re ▸ hTR_re ▸ hu.1
          have him_mem : u.im ∈ uIcc (-ψ) ψ := hBL_im ▸ hTR_im ▸ hu.2
          rw [uIcc_of_le (Real.log_le_log hr₀_pos hr₀_lt_R₁.le)] at hre_mem
          rw [uIcc_of_le (by linarith)] at him_mem
          exact Complex.mem_reProdIm.mpr ⟨lt_of_le_of_lt hre_mem.2 (Real.log_neg hR₁_pos hR₁),
            by linarith [him_mem.1], by linarith [him_mem.2]⟩
        have hu₀_int : u₀ ∈ Ioo z_BL.re w_TR.re ×ℂ Ioo z_BL.im w_TR.im := by
          rw [hBL_re, hTR_re, hBL_im, hTR_im]; exact Complex.mem_reProdIm.mpr
            ⟨⟨by rw [Complex.log_re]; exact Real.log_lt_log hr₀_pos hr₀_lt_norm,
              by rw [Complex.log_re]; exact Real.log_lt_log hz₀_pos (hz₀_norm_le.trans_lt hρR)⟩,
             by linarith [(abs_lt.mp hu₀_im_lt).1], by linarith [(abs_lt.mp hu₀_im_lt).2]⟩
        have hoff_rect : ∀ u ∈ frontier (Rectangle z_BL w_TR), u ≠ u₀ := fun u hu hEq ↦ by
          rw [hEq, Complex.frontier_rectangle] at hu
          have hint_mp := Complex.mem_reProdIm.mp hu₀_int
          rcases hu with hu1 | hu2
          · rcases (Complex.mem_reProdIm.mp hu1).2 with h1 | h2
            · linarith [hint_mp.2.1]
            · have : u₀.im = w_TR.im := h2; linarith [hint_mp.2.2]
          · rcases (Complex.mem_reProdIm.mp hu2).1 with h1 | h2
            · linarith [hint_mp.1.1]
            · have : u₀.re = w_TR.re := h2; linarith [hint_mp.1.2]
        have hcauchy := TauCeti.Contour.cauchyIntegralFormula_starConvex (x := u₀)
          (hΩ_conv.starConvex hu₀_Ω) hΩ_open hH_diff
          (Complex.isPiecewiseC1On_rectBoundary z_BL w_TR)
          (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
          (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
          (fun t _ ↦ hoff_rect _ (Complex.rectBoundary_mem_frontier t))
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hu₀_int, mul_one,
          show H u₀ = f z₀ by simp [H]] at hcauchy
        have hfr_Ω : ∀ w ∈ frontier (Rectangle z_BL w_TR), w ∈ Ω := fun w hw ↦
          hrect_sub ((Complex.isClosed_rectangle z_BL w_TR).closure_eq ▸ hw.1)
        have hΦ_cont : ContinuousOn Φ (frontier (Rectangle z_BL w_TR)) :=
          ((hf_diff.continuousOn.comp Complex.continuous_exp.continuousOn fun w hw ↦
            exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi (Complex.mem_reProdIm.mp (hfr_Ω w hw)).1
              (abs_lt.mpr (Complex.mem_reProdIm.mp (hfr_Ω w hw)).2)).mul
            Complex.continuous_exp.continuousOn).div
            (Complex.continuous_exp.continuousOn.sub continuousOn_const)
            fun w hw ↦ sub_ne_zero.mpr (hexp_ne_z₀ w (hfr_Ω w hw) (hoff_rect w hw))
        have hrect_int : (∫ t in (0 : ℝ)..4,
            deriv (rectBoundary z_BL w_TR) t • (H (rectBoundary z_BL w_TR t) /
              (rectBoundary z_BL w_TR t - u₀))) =
            ∫ t in (0 : ℝ)..4, deriv (rectBoundary z_BL w_TR) t • Φ (rectBoundary z_BL w_TR t) :=
          intervalIntegral.integral_congr fun t _ ↦ by
            have hne := hoff_rect _ (Complex.rectBoundary_mem_frontier t)
            have hsub_ne : rectBoundary z_BL w_TR t - u₀ ≠ 0 := sub_ne_zero.mpr hne
            congr 1; dsimp [H, Φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
            field_simp [hsub_ne]
        rw [hrect_int, Complex.integral_rectBoundary hΦ_cont, hBL_re, hTR_re, hBL_im, hTR_im]
          at hcauchy
        have hbot_eq : (∫ x : ℝ in Real.log r₀..Real.log R₁, Φ ((x : ℂ) + ((-ψ : ℝ) : ℂ) * I)) =
            ∫ t : ℝ in r₀..R₁, g_neg t / (-(t : ℂ) - Complex.exp (-(η : ℂ) * I) * z₀) := by
          have hsub_exp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
            (a := Real.log r₀) (b := Real.log R₁) (f := Real.exp) (f' := Real.exp)
            (g := fun t : ℝ ↦ g_neg t / (-(t : ℂ) - Complex.exp (-(η : ℂ) * I) * z₀))
            Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
            (fun x _ ↦ (Real.exp_pos x).le)
          rw [Real.exp_log hr₀_pos, Real.exp_log hR₁_pos] at hsub_exp
          rw [← hsub_exp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp only [Function.comp_apply, Φ, g_neg]; rw [hexp_bot x, Complex.real_smul]
          have hunit : Complex.exp ((η : ℂ) * I) * Complex.exp (-(η : ℂ) * I) = 1 := by
            rw [← Complex.exp_add]; simp
          have hden_eq : -(Real.exp x : ℂ) * Complex.exp ((η : ℂ) * I) - z₀ =
              Complex.exp ((η : ℂ) * I) *
                (-(Real.exp x : ℂ) - Complex.exp (-(η : ℂ) * I) * z₀) := by
            linear_combination z₀ * hunit
          rw [hden_eq]; have he0 : Complex.exp ((η : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
          field_simp [he0]
        have htop_eq : -(∫ x : ℝ in Real.log r₀..Real.log R₁, Φ ((x : ℂ) + (ψ : ℂ) * I)) =
            ∫ t : ℝ in r₀..R₁, g_pos t / (-(t : ℂ) - Complex.exp ((η : ℂ) * I) * z₀) := by
          have hsub_exp := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
            (a := Real.log r₀) (b := Real.log R₁) (f := Real.exp) (f' := Real.exp)
            (g := fun t : ℝ ↦ g_pos t / (-(t : ℂ) - Complex.exp ((η : ℂ) * I) * z₀))
            Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
            (fun x _ ↦ (Real.exp_pos x).le)
          rw [Real.exp_log hr₀_pos, Real.exp_log hR₁_pos] at hsub_exp
          rw [← hsub_exp, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp only [Function.comp_apply, Φ, g_pos]; rw [hexp_top x, Complex.real_smul]
          have hunit : Complex.exp (-(η : ℂ) * I) * Complex.exp ((η : ℂ) * I) = 1 := by
            rw [← Complex.exp_add]; simp
          have hden_eq : -(Real.exp x : ℂ) * Complex.exp (-(η : ℂ) * I) - z₀ =
              Complex.exp (-(η : ℂ) * I) *
                (-(Real.exp x : ℂ) - Complex.exp ((η : ℂ) * I) * z₀) := by
            linear_combination z₀ * hunit
          rw [hden_eq]; have he0 : Complex.exp (-(η : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
          field_simp [he0]
        have hz_pos_re : 0 ≤ (Complex.exp ((η : ℂ) * I) * z₀).re :=
          re_nonneg_of_mem_closedRightSector (by positivity) hsum.le
            (exp_mul_mem_closedRightSector hΘ₀ hη₀.le hsum.le hz₀)
        have hz_neg_re : 0 ≤ (Complex.exp (-(η : ℂ) * I) * z₀).re :=
          re_nonneg_of_mem_closedRightSector (by positivity) hsum.le
            (exp_neg_mul_mem_closedRightSector hΘ₀ hη₀.le hsum.le hz₀)
        have huIcc_sub : uIcc r₀ R₁ ⊆ uIcc 0 R₁ := by
          rw [uIcc_of_le hr₀_lt_R₁.le, uIcc_of_le hR₁_pos.le]; exact Icc_subset_Icc_left hr₀_pos.le
        have hsplit_pos := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_rayCauchy_of_re_nonneg hr₀_pos hδ hB₁
            (hg_pos_cont.mono (Ioc_subset_Ioc_right hr₀_lt_R₁.le))
            (fun t ht ↦ hg_pos_bdd t (Ioc_subset_Ioc_right hr₀_lt_R₁.le ht)) hz_pos_re)
          ((intervalIntegrable_rayCauchy_of_re_nonneg hR₁_pos hδ hB₁ hg_pos_cont hg_pos_bdd
            hz_pos_re).mono_set huIcc_sub)
        have hsplit_neg := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_rayCauchy_of_re_nonneg hr₀_pos hδ hB₁
            (hg_neg_cont.mono (Ioc_subset_Ioc_right hr₀_lt_R₁.le))
            (fun t ht ↦ hg_neg_bdd t (Ioc_subset_Ioc_right hr₀_lt_R₁.le ht)) hz_neg_re)
          ((intervalIntegrable_rayCauchy_of_re_nonneg hR₁_pos hδ hB₁ hg_neg_cont hg_neg_bdd
            hz_neg_re).mono_set huIcc_sub)
        have hΔ_eq : Δ = -rayCauchyIntegral r₀ g_pos (Complex.exp ((η : ℂ) * I) * z₀) -
            rayCauchyIntegral r₀ g_neg (Complex.exp (-(η : ℂ) * I) * z₀) -
            I • ∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log r₀ : ℂ) + (y : ℂ) * I) := by
          dsimp [Δ]; simp only [rayCauchyIntegral_apply]
          linear_combination -hcauchy + hbot_eq + htop_eq + hsplit_pos + hsplit_neg
        rw [hΔ_eq]
        have hb1 := norm_rayCauchyIntegral_le_of_re_nonneg hr₀_pos hδ hB₁
          (hg_pos_cont.mono (Ioc_subset_Ioc_right hr₀_lt_R₁.le))
          (fun t ht ↦ hg_pos_bdd t (Ioc_subset_Ioc_right hr₀_lt_R₁.le ht)) hz_pos_re
        have hb2 := norm_rayCauchyIntegral_le_of_re_nonneg hr₀_pos hδ hB₁
          (hg_neg_cont.mono (Ioc_subset_Ioc_right hr₀_lt_R₁.le))
          (fun t ht ↦ hg_neg_bdd t (Ioc_subset_Ioc_right hr₀_lt_R₁.le ht)) hz_neg_re
        have hb3 : ‖I • ∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log r₀ : ℂ) + (y : ℂ) * I)‖ ≤
            (4 * Real.pi * B₁ * R₁ / ‖z₀‖) * r₀ ^ δ := by
          rw [norm_smul, norm_I, one_mul]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := B₁ * R₁ * r₀ ^ δ / (‖z₀‖ / 2)) fun y hy ↦ ?_).trans ?_
          · rw [uIoc_of_le (by linarith)] at hy; dsimp [Φ]
            have hexp_r : Complex.exp ((Real.log r₀ : ℂ) + (y : ℂ) * I) =
                (r₀ : ℂ) * Complex.exp ((y : ℂ) * I) := by
              rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr₀_pos]
            have hslit_r := exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
              (u := (Real.log r₀ : ℂ) + (y : ℂ) * I)
              (by simp [Real.log_neg hr₀_pos (hr₀_lt_R₁.trans hR₁)])
              (by simp [(abs_le.mpr ⟨hy.1.le, hy.2⟩).trans_lt hψ_lt])
            have hnum_le : ‖f (Complex.exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) *
                Complex.exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)‖ ≤ B₁ * R₁ * r₀ ^ δ := by
              rw [norm_mul]; have hf_le := hf_rpow _ hslit_r
              rw [hexp_r, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one] at hf_le ⊢
              exact (mul_le_mul_of_nonneg_right hf_le hr₀_pos.le).trans
                ((mul_le_mul_of_nonneg_left hr₀_lt_R₁.le
                  (mul_nonneg hB₁ (Real.rpow_nonneg hr₀_pos.le δ))).trans_eq (by ring))
            have hden_ge : ‖z₀‖ / 2 ≤ ‖Complex.exp ((Real.log r₀ : ℂ) + (y : ℂ) * I) - z₀‖ := by
              have htri := norm_sub_norm_le z₀ (Complex.exp ((Real.log r₀ : ℂ) + (y : ℂ) * I))
              rw [norm_sub_rev, hexp_r, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr₀_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
              rw [hexp_r]; dsimp [r_lim] at hr₀_lt; linarith
            rw [norm_div]; exact div_le_div₀ (by positivity) hnum_le (half_pos hz₀_pos) hden_ge
          · rw [show |ψ - -ψ| = 2 * ψ from (abs_of_pos (by linarith)).trans (by ring)]
            exact (mul_le_mul_of_nonneg_left (by linarith : 2 * ψ ≤ 2 * Real.pi)
              (by positivity)).trans_eq (by field_simp [hz₀_pos.ne']; ring)
        have htri1 := norm_sub_le
          (-rayCauchyIntegral r₀ g_pos (Complex.exp ((η : ℂ) * I) * z₀) -
            rayCauchyIntegral r₀ g_neg (Complex.exp (-(η : ℂ) * I) * z₀))
          (I • ∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log r₀ : ℂ) + (y : ℂ) * I))
        have htri2 := norm_sub_le
          (-rayCauchyIntegral r₀ g_pos (Complex.exp ((η : ℂ) * I) * z₀))
          (rayCauchyIntegral r₀ g_neg (Complex.exp (-(η : ℂ) * I) * z₀))
        rw [norm_neg] at htri2
        exact (htri1.trans (add_le_add (htri2.trans (add_le_add hb1 hb2)) hb3)).trans_eq (by ring)
      have hne_bot : (𝓝[Ioo 0 r_lim] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo hr_lim.ne]; exact left_mem_Icc.mpr hr_lim.le)
      have htend0 : Tendsto (fun r₀ : ℝ ↦ (2 * B₁ / δ + 4 * Real.pi * B₁ * R₁ / ‖z₀‖) * r₀ ^ δ)
          (𝓝[Ioo 0 r_lim] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun r₀ : ℝ ↦ r₀ ^ δ) 0 := continuousAt_id.rpow_const (Or.inr hδ.le)
        simpa [Real.zero_rpow hδ.ne'] using
          (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul
            (2 * B₁ / δ + 4 * Real.pi * B₁ * R₁ / ‖z₀‖)
      exact ge_of_tendsto htend0
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall h_bound))
    have heq_mul : 2 * (Real.pi : ℂ) * I * f z₀ =
        I • (∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log R₁ : ℂ) + (y : ℂ) * I)) +
          rayCauchyIntegral R₁ g_pos (Complex.exp ((η : ℂ) * I) * z₀) +
          rayCauchyIntegral R₁ g_neg (Complex.exp (-(η : ℂ) * I) * z₀) := sub_eq_zero.mp hΔ_zero
    have h2piI : 2 * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have harc_rewrite : (1 / (2 * (Real.pi : ℂ) * I)) *
        (I • ∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log R₁ : ℂ) + (y : ℂ) * I)) =
        slitArcIntegral R₁ ψ f z₀ := by
      rw [slitArcIntegral_apply, smul_eq_mul]
      have hint_eq : (∫ y : ℝ in (-ψ)..ψ, Φ ((Real.log R₁ : ℂ) + (y : ℂ) * I)) =
          ∫ y : ℝ in (-ψ)..ψ, f ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I)) *
            ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I)) /
              ((R₁ : ℂ) * Complex.exp ((y : ℂ) * I) - z₀) :=
        intervalIntegral.integral_congr fun y _ ↦ by
          dsimp [Φ]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR₁_pos]
      rw [hint_eq]; have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hI, hpi]
    calc f z₀ = (1 / (2 * (Real.pi : ℂ) * I)) * (2 * (Real.pi : ℂ) * I * f z₀) := by
          field_simp [h2piI]
      _ = _ := by rw [heq_mul, mul_add, mul_add, harc_rewrite]
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    let RHS : ℂ → ℂ := fun w ↦ slitArcIntegral R₁ ψ f w +
      (1 / (2 * (Real.pi : ℂ) * I)) * rayCauchyIntegral R₁ g_pos (Complex.exp ((η : ℂ) * I) * w) +
      (1 / (2 * (Real.pi : ℂ) * I)) * rayCauchyIntegral R₁ g_neg (Complex.exp (-(η : ℂ) * I) * w)
    have hRHS_cont : ContinuousOn RHS (closedRightSector ρ Θ) := by
      have harc : ContinuousOn (slitArcIntegral R₁ ψ f) (closedRightSector ρ Θ) :=
        (differentiableOn_slitArcIntegral hR₁_pos hR₁ (lt_trans (by positivity) hψ_gt)
          hψ_lt hf_diff).continuousOn.mono fun w hw ↦
            mem_ball_zero_iff.mpr ((mem_closedRightSector_iff.mp hw).1.trans_lt hρR)
      have hc1 : ContinuousOn
          (fun w ↦ (1 / (2 * (Real.pi : ℂ) * I)) *
            rayCauchyIntegral R₁ g_pos (Complex.exp ((η : ℂ) * I) * w))
          (closedRightSector ρ Θ) :=
        continuousOn_const.mul ((continuousOn_rayCauchyIntegral_re_nonneg hR₁_pos hδ hB₁
          hg_pos_cont hg_pos_bdd).comp (s := closedRightSector ρ Θ)
            (continuous_const.mul continuous_id).continuousOn fun w hw ↦
            re_nonneg_of_mem_closedRightSector (by positivity) hsum.le
              (exp_mul_mem_closedRightSector hΘ₀ hη₀.le hsum.le hw))
      have hc2 : ContinuousOn
          (fun w ↦ (1 / (2 * (Real.pi : ℂ) * I)) *
            rayCauchyIntegral R₁ g_neg (Complex.exp (-(η : ℂ) * I) * w))
          (closedRightSector ρ Θ) :=
        continuousOn_const.mul ((continuousOn_rayCauchyIntegral_re_nonneg hR₁_pos hδ hB₁
          hg_neg_cont hg_neg_bdd).comp (s := closedRightSector ρ Θ)
            (continuous_const.mul continuous_id).continuousOn fun w hw ↦
            re_nonneg_of_mem_closedRightSector (by positivity) hsum.le
              (exp_neg_mul_mem_closedRightSector hΘ₀ hη₀.le hsum.le hw))
      exact (harc.add hc1).add hc2
    have hne_bot : (𝓝[Ioo 0 ρ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hρ₀.ne]; exact left_mem_Icc.mpr hρ₀.le)
    have hx_sec : ∀ x ∈ Ioo 0 ρ, (x : ℂ) ∈ closedRightSector ρ Θ := fun x hx ↦
      mem_closedRightSector_iff.mpr
        ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2.le,
         by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le, ofReal_re]
            exact mul_le_of_le_one_right hx.1.le (Real.cos_le_one Θ)⟩
    have h0_sec : (0 : ℂ) ∈ closedRightSector ρ Θ :=
      mem_closedRightSector_iff.mpr ⟨by simp [hρ₀.le], by simp⟩
    have hofReal_tend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[Ioo 0 ρ] 0) (𝓝 0) := by
      simpa using
        (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hx_tend_RHS : Tendsto (fun x : ℝ ↦ RHS (x : ℂ)) (𝓝[Ioo 0 ρ] 0) (𝓝 (RHS 0)) :=
      (hRHS_cont 0 h0_sec).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hofReal_tend,
          eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hx_sec)⟩)
    have hx_tend_f : Tendsto (fun x : ℝ ↦ f (x : ℂ)) (𝓝[Ioo 0 ρ] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ B₁ * x ^ δ)
        (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)) ?_
      · have hslit : (x : ℂ) ∈ slitUnitDisc := by
          rw [slitUnitDisc_eq_ball_diff, Set.mem_sdiff, mem_ball_zero_iff]
          exact ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
                    exact (hx.2.trans hρR).trans hR₁,
            fun ⟨hre, _⟩ ↦ by simp at hre; linarith [hx.1]⟩
        exact (hf_rpow _ hslit).trans_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le])
      · have hc : ContinuousAt (fun x : ℝ ↦ x ^ δ) 0 := continuousAt_id.rpow_const (Or.inr hδ.le)
        simpa [Real.zero_rpow hδ.ne'] using
          (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul B₁
    have hEq_Ioo : (fun x : ℝ ↦ f (x : ℂ)) =ᶠ[𝓝[Ioo 0 ρ] 0] (fun x : ℝ ↦ RHS (x : ℂ)) :=
      eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦
        hformula_ne (x : ℂ) (hx_sec x hx) (Complex.ofReal_ne_zero.mpr hx.1.ne'))
    rw [hf0]; exact tendsto_nhds_unique hx_tend_f (hx_tend_RHS.congr' hEq_Ioo.symm)
  · exact hformula_ne z hz hz0

/-! ### 3. Rational Approximation on Closed Subsectors and Non-Vacuity Witness -/

private lemma closure_smul_openSectorDisc_subset {Θ ρ : ℝ} (hΘ₀ : 0 < Θ) (hΘ₁ : Θ < Real.pi / 2)
    (hρ₀ : 0 < ρ) : closure ((ρ : ℂ) • openSectorDisc Θ) ⊆ closedRightSector ρ Θ := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_closedRightSector ρ Θ)
  rcases hz with ⟨w, hw, rfl⟩; dsimp only
  rw [mem_openSectorDisc_iff] at hw; rcases hw with ⟨hw0, hwn, ha1, ha2⟩
  have hcos_le : Real.cos Θ ≤ Real.cos w.arg := by
    rw [← Real.cos_abs w.arg]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, (abs_lt.mpr ⟨ha1, ha2⟩).le.trans (by linarith [Real.pi_pos])⟩
      ⟨hΘ₀.le, by linarith [Real.pi_pos]⟩ (abs_lt.mpr ⟨ha1, ha2⟩).le
  have hw_re : ‖w‖ * Real.cos Θ ≤ w.re :=
    (mul_le_mul_of_nonneg_left hcos_le (norm_nonneg w)).trans_eq
      (by rw [Complex.cos_arg hw0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw0)])
  rw [smul_eq_mul, mem_closedRightSector_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ₀.le, re_ofReal_mul]
  exact ⟨mul_le_of_le_one_right hρ₀.le hwn.le,
    (by ring : ρ * ‖w‖ * Real.cos Θ = ρ * (‖w‖ * Real.cos Θ)).trans_le
      (mul_le_mul_of_nonneg_left hw_re hρ₀.le)⟩

private lemma exists_poly_approx_slitArcIntegral {ρ R₁ ψ : ℝ} (hρ₀ : 0 < ρ) (hρR : ρ < R₁)
    (hR₁ : R₁ < 1) (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f slitUnitDisc) :
    ∃ (P : ℕ → ℂ[X]) (M_arc c_arc : ℝ), 0 < M_arc ∧ 0 < c_arc ∧
      (∀ d : ℕ, (P d).natDegree ≤ d) ∧
      ∀ d : ℕ, ∀ z ∈ closedBall (0 : ℂ) ρ,
        ‖slitArcIntegral R₁ ψ f z - (P d).eval z‖ ≤ M_arc * Real.exp (-c_arc * d) := by
  have hR₁_pos : 0 < R₁ := lt_trans hρ₀ hρR
  let ζ : ℝ → ℂ := fun y ↦ (R₁ : ℂ) * Complex.exp ((y : ℂ) * I)
  have hζ_norm : ∀ y : ℝ, ‖ζ y‖ = R₁ := fun y ↦ by
    simp [ζ, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
  have hζ_ne : ∀ y : ℝ, ζ y ≠ 0 := fun y h0 ↦ by
    have := hζ_norm y; rw [h0, norm_zero] at this; linarith
  have hζ_slit : ∀ y ∈ Icc (-ψ) ψ, ζ y ∈ slitUnitDisc := fun y hy ↦ by
    have heq : ζ y = Complex.exp ((Real.log R₁ : ℂ) + (y : ℂ) * I) := by
      dsimp [ζ]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR₁_pos]
    rw [heq]; exact exp_mem_slitUnitDisc_of_re_neg_abs_im_lt_pi
      (by simp [Real.log_neg hR₁_pos hR₁]) (by simp [(abs_le.mpr hy).trans_lt hψ₁])
  have hfζ_cont : ContinuousOn (fun y ↦ f (ζ y)) (Icc (-ψ) ψ) :=
    hf_diff.continuousOn.comp (by fun_prop) hζ_slit
  obtain ⟨B_arc, hB_arc⟩ := isCompact_Icc.exists_bound_of_continuousOn hfζ_cont
  set K₀ : ℝ := max B_arc 0 + 1
  let P (d : ℕ) : ℂ[X] := Polynomial.C (1 / (2 * (Real.pi : ℂ))) *
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (∫ y in (-ψ)..ψ, f (ζ y) / (ζ y) ^ k) * Polynomial.X ^ k
  set c_arc : ℝ := -Real.log (ρ / R₁)
  have hc_arc : 0 < c_arc := neg_pos.mpr (Real.log_neg (div_pos hρ₀ hR₁_pos)
    ((div_lt_one hR₁_pos).mpr hρR))
  set M_arc : ℝ := (1 / (2 * Real.pi)) * (K₀ * R₁ / (R₁ - ρ)) * (2 * ψ)
  refine ⟨P, M_arc, c_arc, by positivity, hc_arc, fun d ↦ ?_, fun d z hz ↦ ?_⟩
  · dsimp [P]; refine (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · have hz_norm : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz
    have hcont_k : ∀ k : ℕ, ContinuousOn (fun y ↦ f (ζ y) / (ζ y) ^ k) (uIcc (-ψ) ψ) := fun k ↦ by
      rw [uIcc_of_le (by linarith)]
      exact hfζ_cont.div ((by fun_prop : Continuous ζ).continuousOn.pow k)
        fun y _ ↦ pow_ne_zero k (hζ_ne y)
    have hcont_ker : ContinuousOn (fun y ↦ f (ζ y) * ζ y / (ζ y - z)) (uIcc (-ψ) ψ) := by
      rw [uIcc_of_le (by linarith)]
      refine (hfζ_cont.mul (by fun_prop : Continuous ζ).continuousOn).div
        ((by fun_prop : Continuous ζ).continuousOn.sub continuousOn_const) fun y _ h0 ↦ ?_
      have hn := hζ_norm y; rw [sub_eq_zero.mp h0] at hn; linarith
    have hint_sum : IntervalIntegrable
        (fun y ↦ ∑ k ∈ Finset.range (d + 1), (f (ζ y) / (ζ y) ^ k) * z ^ k) volume (-ψ) ψ :=
      (IntervalIntegrable.sum (Finset.range (d + 1)) fun k _ ↦
        (hcont_k k).intervalIntegrable.mul_const (z ^ k)).congr fun y _ ↦ by rw [Finset.sum_apply]
    have hev_P : (P d).eval z = (1 / (2 * (Real.pi : ℂ))) *
        ∫ y in (-ψ)..ψ, ∑ k ∈ Finset.range (d + 1), (f (ζ y) / (ζ y) ^ k) * z ^ k := by
      dsimp [P]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]; congr 1
      have hterm : ∀ k ∈ Finset.range (d + 1),
          (Polynomial.C (∫ y in (-ψ)..ψ, f (ζ y) / (ζ y) ^ k) * Polynomial.X ^ k).eval z =
            ∫ y in (-ψ)..ψ, (f (ζ y) / (ζ y) ^ k) * z ^ k := fun k _ ↦ by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact (intervalIntegral.integral_mul_const (z ^ k) _).symm
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
      exact fun k _ ↦ (hcont_k k).intervalIntegrable.mul_const (z ^ k)
    have harc_ζ : slitArcIntegral R₁ ψ f z =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y in (-ψ)..ψ, f (ζ y) * ζ y / (ζ y - z) := by
      rw [slitArcIntegral_apply]
    rw [harc_ζ, hev_P, ← mul_sub, ← intervalIntegral.integral_sub hcont_ker.intervalIntegrable
      hint_sum, norm_mul, show ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) by
        simp [Real.norm_of_nonneg Real.pi_pos.le]]
    have hgeom : ∀ y ∈ uIoc (-ψ) ψ,
        ‖f (ζ y) * ζ y / (ζ y - z) -
          ∑ k ∈ Finset.range (d + 1), (f (ζ y) / (ζ y) ^ k) * z ^ k‖ ≤
          (K₀ * R₁ / (R₁ - ρ)) * (ρ / R₁) ^ d := fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      have hsub_ne : ζ y - z ≠ 0 := fun h0 ↦ by
        have hn := hζ_norm y; rw [sub_eq_zero.mp h0] at hn; linarith
      have hsum_eq : ∑ k ∈ Finset.range (d + 1), (f (ζ y) / (ζ y) ^ k) * z ^ k =
          f (ζ y) * ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [div_pow]; ring
      have h1 : (1 - z / ζ y) * ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k =
          1 - (z / ζ y) ^ (d + 1) := by
        linear_combination -mul_geom_sum (z / ζ y) (d + 1)
      have hrem_id : f (ζ y) * ζ y / (ζ y - z) -
          ∑ k ∈ Finset.range (d + 1), (f (ζ y) / (ζ y) ^ k) * z ^ k =
          (f (ζ y) * ζ y / (ζ y - z)) * (z / ζ y) ^ (d + 1) := by
        rw [hsum_eq]; apply mul_left_cancel₀ (mul_ne_zero (hζ_ne y) hsub_ne)
        have h1' : (ζ y - z) * ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k =
            ζ y * (1 - (z / ζ y) ^ (d + 1)) := by
          have := congrArg ((ζ y) * ·) h1
          rw [show (ζ y) * ((1 - z / ζ y) * ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k) =
            ((ζ y) * (1 - z / ζ y)) * ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k by ring,
            mul_sub, mul_one, mul_div_cancel₀ _ (hζ_ne y)] at this
          exact this
        calc (ζ y * (ζ y - z)) *
              (f (ζ y) * ζ y / (ζ y - z) - f (ζ y) * ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k)
            = f (ζ y) * (ζ y) ^ 2 - f (ζ y) * ζ y * ((ζ y - z) *
                ∑ k ∈ Finset.range (d + 1), (z / ζ y) ^ k) := by field_simp [hsub_ne]
          _ = f (ζ y) * (ζ y) ^ 2 * (z / ζ y) ^ (d + 1) := by rw [h1']; ring
          _ = (ζ y * (ζ y - z)) * ((f (ζ y) * ζ y / (ζ y - z)) * (z / ζ y) ^ (d + 1)) := by
              field_simp [hsub_ne]
      rw [hrem_id, norm_mul, norm_div, norm_mul, hζ_norm y, norm_pow, norm_div, hζ_norm y]
      have hden_ge : R₁ - ρ ≤ ‖ζ y - z‖ := by
        have := norm_sub_norm_le (ζ y) z; rw [hζ_norm y] at this; linarith
      have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
      have hf_le : ‖f (ζ y)‖ ≤ K₀ :=
        (hB_arc y ⟨hy.1.le, hy.2⟩).trans ((le_max_left _ _).trans (by dsimp [K₀]; linarith))
      have hpow_le : (‖z‖ / R₁) ^ (d + 1) ≤ (ρ / R₁) ^ d := by
        have hq : ‖z‖ / R₁ ≤ ρ / R₁ := div_le_div_of_nonneg_right hz_norm hR₁_pos.le
        have hq1 : ρ / R₁ ≤ 1 := (div_le_one hR₁_pos).mpr hρR.le
        refine (pow_le_pow_left₀ (by positivity) hq (d + 1)).trans ?_
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) hq1
      exact mul_le_mul (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hf_le hR₁_pos.le) (by linarith) hden_ge) hpow_le
        (by positivity) (by positivity)
    have hint_norm := (intervalIntegral.norm_integral_le_of_norm_le_const hgeom).trans_eq
      (by rw [show |ψ - -ψ| = 2 * ψ from (abs_of_pos (by linarith : 0 < ψ - -ψ)).trans (by ring)])
    have hpow_exp : (ρ / R₁) ^ d = Real.exp (-c_arc * d) := by
      rw [← Real.exp_log (div_pos hρ₀ hR₁_pos), ← Real.exp_nat_mul]; dsimp [c_arc]; ring_nf
    exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq
      (by rw [hpow_exp]; dsimp [M_arc]; ring)

/-- **Rational approximation on closed subsectors of the slit unit disc**: for any bounded
holomorphic $f$ on `slitUnitDisc` with $f(z) = O(\|z\|^\delta)$ at $0$, there exist rational
approximants of degree at most $n$ achieving root-exponential convergence $O(e^{-C\sqrt{n}})$ on
$\overline{\rho A_\Theta}$ and geometric convergence on every compact $E \subseteq \rho A_\Theta$.
-/
theorem exists_rational_approx_sectorDisc {Θ ρ δ : ℝ}
    (hΘ₀ : 0 < Θ) (hΘ₁ : Θ < Real.pi / 2) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f slitUnitDisc)
    (hf_bdd : ∃ B : ℝ, ∀ z ∈ slitUnitDisc, ‖f z‖ ≤ B)
    (hf_zero : f =O[𝓝[insert (0 : ℂ) slitUnitDisc] (0 : ℂ)] (fun z : ℂ ↦ ‖z‖ ^ δ)) :
    let M : Set ℂ := (ρ : ℂ) • openSectorDisc Θ
    ∃ r : ℕ → (ℂ → ℂ),
      (∀ n ≥ 1, IsRationalOfDegOn n (closure M) (r n)) ∧
      (∃ C > (0 : ℝ),
        (fun n : ℕ ↦ Complex.supNormOn (closure M) (fun z ↦ f z - r n z)) =O[atTop]
          (fun n : ℕ ↦ Real.exp (-C * Real.sqrt n))) ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ M →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - r n z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  intro M
  set R₁ : ℝ := (1 + ρ) / 2
  have hρR : ρ < R₁ := by dsimp [R₁]; linarith
  have hR₁ : R₁ < 1 := by dsimp [R₁]; linarith
  set η : ℝ := (Real.pi / 2 - Θ) / 2
  have hη₀ : 0 < η := by dsimp [η]; linarith
  have hsum : Θ + η < Real.pi / 2 := by dsimp [η]; linarith
  set ψ : ℝ := Real.pi - η
  obtain ⟨⟨B₁, hB₁, hg_pos_cont, hg_neg_cont, hg_pos_bdd, hg_neg_bdd⟩, hf_eq⟩ :=
    slitUnitDisc_cauchy_eq hΘ₀.le hΘ₁ hρ₀ hρR hR₁ hη₀ hsum hδ hf_diff hf_bdd hf_zero
  obtain ⟨P_arc, M_arc, c_arc, hM_arc, hc_arc, hP_deg, hP_err⟩ :=
    exists_poly_approx_slitArcIntegral hρ₀ hρR hR₁ (by linarith : 0 < ψ)
      (by linarith : ψ < Real.pi) hf_diff
  obtain ⟨r_pos, hr_pos_deg, ⟨C₁, hC₁, hr_pos_O⟩, hr_pos_int⟩ :=
    exists_rational_approx_rayCauchyIntegral (lt_trans hρ₀ hρR) hR₁.le hρ₀ hρ₁.le
      (by positivity) hsum hδ hB₁ hg_pos_cont hg_pos_bdd
  obtain ⟨r_neg, hr_neg_deg, ⟨C₂, hC₂, hr_neg_O⟩, hr_neg_int⟩ :=
    exists_rational_approx_rayCauchyIntegral (lt_trans hρ₀ hρR) hR₁.le hρ₀ hρ₁.le
      (by positivity) hsum hδ hB₁ hg_neg_cont hg_neg_bdd
  let κ : ℂ := 1 / (2 * (Real.pi : ℂ) * I)
  let g_p : ℝ → ℂ := fun t ↦ f (-(t : ℂ) * Complex.exp (-(η : ℂ) * I))
  let g_m : ℝ → ℂ := fun t ↦ -f (-(t : ℂ) * Complex.exp ((η : ℂ) * I))
  let r (n : ℕ) (z : ℂ) : ℂ :=
    if 3 ≤ n then
      (P_arc (n / 3)).eval z + κ * r_pos (n / 3) (Complex.exp ((η : ℂ) * I) * z) +
        κ * r_neg (n / 3) (Complex.exp (-(η : ℂ) * I) * z)
    else 0
  have hcl_sub : closure M ⊆ closedRightSector ρ Θ :=
    closure_smul_openSectorDisc_subset hΘ₀ hΘ₁ hρ₀
  have hr_sec_deg : ∀ n ≥ 1, IsRationalOfDegOn n (closedRightSector ρ Θ) (r n) := fun n hn ↦ by
    by_cases hn3 : 3 ≤ n
    · have hm1 : 1 ≤ n / 3 := by omega
      have hp := isRationalOfDegOn_of_polynomial (closedRightSector ρ Θ) (hP_deg (n / 3))
      have h1 := ((hr_pos_deg (n / 3) hm1).comp_affine (Complex.exp ((η : ℂ) * I)) 0 fun z hz ↦ by
        simpa using exp_mul_mem_closedRightSector hΘ₀.le hη₀.le hsum.le hz).const_mul κ
      have h2 := ((hr_neg_deg (n / 3) hm1).comp_affine (Complex.exp (-(η : ℂ) * I)) 0
        fun z hz ↦ by
          simpa using exp_neg_mul_mem_closedRightSector hΘ₀.le hη₀.le hsum.le hz).const_mul κ
      have hsum_r := (hp.add h1).add h2
      rw [isRationalOfDegOn_iff] at hsum_r; obtain ⟨p, q, hp_d, hq_d, hq0, heq⟩ := hsum_r
      exact (isRationalOfDegOn_iff.mpr ⟨p, q, hp_d, hq_d, hq0, fun z hz ↦ by
        simpa [r, hn3] using heq z hz⟩).mono_deg (by omega)
    · have heq : r n = fun z ↦ (0 : ℂ[X]).eval z := by ext z; simp [r, hn3]
      rw [heq]; exact isRationalOfDegOn_of_polynomial (P := 0) _ (Nat.zero_le n)
  have hpt_err : ∀ {n : ℕ}, 3 ≤ n → ∀ z ∈ closedRightSector ρ Θ,
      ‖f z - r n z‖ ≤ M_arc * Real.exp (-c_arc * (n / 3 : ℕ)) +
        ‖κ‖ * ‖rayCauchyIntegral R₁ g_p (Complex.exp ((η : ℂ) * I) * z) -
          r_pos (n / 3) (Complex.exp ((η : ℂ) * I) * z)‖ +
        ‖κ‖ * ‖rayCauchyIntegral R₁ g_m (Complex.exp (-(η : ℂ) * I) * z) -
          r_neg (n / 3) (Complex.exp (-(η : ℂ) * I) * z)‖ := fun {n} hn3 z hz ↦ by
    have herr_eq : f z - r n z = (slitArcIntegral R₁ ψ f z - (P_arc (n / 3)).eval z) +
        κ * (rayCauchyIntegral R₁ g_p (Complex.exp ((η : ℂ) * I) * z) -
          r_pos (n / 3) (Complex.exp ((η : ℂ) * I) * z)) +
        κ * (rayCauchyIntegral R₁ g_m (Complex.exp (-(η : ℂ) * I) * z) -
          r_neg (n / 3) (Complex.exp (-(η : ℂ) * I) * z)) := by
      simp only [r, hn3, ↓reduceIte, hf_eq z hz, κ, g_p, g_m]; ring
    rw [herr_eq]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by rw [norm_mul, norm_mul]; exact add_le_add (add_le_add
        (hP_err (n / 3) z (mem_closedBall_zero_iff.mpr (mem_closedRightSector_iff.mp hz).1))
        le_rfl) le_rfl)
  have hcont_p : ∀ m ≥ 1, ContinuousOn (fun w ↦ rayCauchyIntegral R₁ g_p w - r_pos m w)
      (closedRightSector ρ (Θ + η)) := fun m hm ↦
    ((continuousOn_rayCauchyIntegral_re_nonneg (lt_trans hρ₀ hρR) hδ hB₁ hg_pos_cont
      hg_pos_bdd).mono fun w hw ↦ re_nonneg_of_mem_closedRightSector (by positivity) hsum.le hw).sub
      (hr_pos_deg m hm).continuousOn
  have hcont_m : ∀ m ≥ 1, ContinuousOn (fun w ↦ rayCauchyIntegral R₁ g_m w - r_neg m w)
      (closedRightSector ρ (Θ + η)) := fun m hm ↦
    ((continuousOn_rayCauchyIntegral_re_nonneg (lt_trans hρ₀ hρR) hδ hB₁ hg_neg_cont
      hg_neg_bdd).mono fun w hw ↦ re_nonneg_of_mem_closedRightSector (by positivity) hsum.le hw).sub
      (hr_neg_deg m hm).continuousOn
  refine ⟨r, fun n hn ↦ (hr_sec_deg n hn).mono_set hcl_sub, ?_, ?_⟩
  · obtain ⟨K₁, hK₁_pos, hK₁_ev⟩ := hr_pos_O.exists_pos
    obtain ⟨K₂, hK₂_pos, hK₂_ev⟩ := hr_neg_O.exists_pos
    rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hK₁_ev hK₂_ev
    obtain ⟨N₁, hN₁⟩ := hK₁_ev; obtain ⟨N₂, hN₂⟩ := hK₂_ev
    set C : ℝ := min (c_arc / 6) (min (C₁ / 3) (C₂ / 3))
    have hC_pos : 0 < C := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    refine ⟨C, hC_pos, Asymptotics.IsBigO.of_bound (M_arc + ‖κ‖ * K₁ + ‖κ‖ * K₂)
      (Filter.eventually_atTop.mpr ⟨max 9 (3 * max N₁ N₂ + 3), fun n hn ↦ ?_⟩)⟩
    have hn9 : 9 ≤ n := (le_max_left _ _).trans hn
    have hm_N₁ : N₁ ≤ n / 3 := by
      have := (le_max_right _ _).trans hn; have := le_max_left N₁ N₂; omega
    have hm_N₂ : N₂ ≤ n / 3 := by
      have := (le_max_right _ _).trans hn; have := le_max_right N₁ N₂; omega
    rw [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Complex.supNormOn_le (fun z hz_cl ↦ ?_) (by positivity)
    have hz := hcl_sub hz_cl
    have hsqrt_rel : Real.sqrt n / 3 ≤ Real.sqrt ((n / 3 : ℕ) : ℝ) := by
      have hsq : (Real.sqrt n / 3) ^ 2 ≤ ((n / 3 : ℕ) : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have : (n : ℝ) ≤ 9 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 9 * (n / 3))
        linarith
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hm_ge_sqrt : Real.sqrt n / 3 ≤ ((n / 3 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n / 3 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n / 3))
      have hle := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((n / 3 : ℕ) : ℝ))
      rw [one_mul, Real.mul_self_sqrt (Nat.cast_nonneg (n / 3))] at hle
      exact hsqrt_rel.trans hle
    have hsup₁ := hN₁ (n / 3) hm_N₁; have hsup₂ := hN₂ (n / 3) hm_N₂
    rw [Real.norm_of_nonneg (Complex.supNormOn_nonneg _ _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hsup₁ hsup₂
    have hb0 : M_arc * Real.exp (-c_arc * (n / 3 : ℕ)) ≤ M_arc * Real.exp (-C * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by have : C ≤ c_arc / 6 := min_le_left _ _; nlinarith [Real.sqrt_nonneg n])) hM_arc.le
    have hexp₁ : Real.exp (-C₁ * Real.sqrt ((n / 3 : ℕ) : ℝ)) ≤ Real.exp (-C * Real.sqrt n) :=
      Real.exp_le_exp.mpr (by
        have : C ≤ C₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
        nlinarith [Real.sqrt_nonneg n])
    have hexp₂ : Real.exp (-C₂ * Real.sqrt ((n / 3 : ℕ) : ℝ)) ≤ Real.exp (-C * Real.sqrt n) :=
      Real.exp_le_exp.mpr (by
        have : C ≤ C₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [Real.sqrt_nonneg n])
    have hb1 : ‖κ‖ * ‖rayCauchyIntegral R₁ g_p (Complex.exp ((η : ℂ) * I) * z) -
        r_pos (n / 3) (Complex.exp ((η : ℂ) * I) * z)‖ ≤ ‖κ‖ * K₁ * Real.exp (-C * Real.sqrt n) :=
      (mul_le_mul_of_nonneg_left (((Complex.norm_le_supNormOn
        (isCompact_closedRightSector ρ (Θ + η)) (hcont_p (n / 3) (by omega))
        (exp_mul_mem_closedRightSector hΘ₀.le hη₀.le hsum.le hz)).trans hsup₁).trans
        (mul_le_mul_of_nonneg_left hexp₁ hK₁_pos.le)) (norm_nonneg κ)).trans_eq (by ring)
    have hb2 : ‖κ‖ * ‖rayCauchyIntegral R₁ g_m (Complex.exp (-(η : ℂ) * I) * z) -
        r_neg (n / 3) (Complex.exp (-(η : ℂ) * I) * z)‖ ≤ ‖κ‖ * K₂ * Real.exp (-C * Real.sqrt n) :=
      (mul_le_mul_of_nonneg_left (((Complex.norm_le_supNormOn
        (isCompact_closedRightSector ρ (Θ + η)) (hcont_m (n / 3) (by omega))
        (exp_neg_mul_mem_closedRightSector hΘ₀.le hη₀.le hsum.le hz)).trans hsup₂).trans
        (mul_le_mul_of_nonneg_left hexp₂ hK₂_pos.le)) (norm_nonneg κ)).trans_eq (by ring)
    exact (hpt_err (by omega) z hz).trans ((add_le_add (add_le_add hb0 hb1) hb2).trans_eq (by ring))
  · intro E hE_comp hE_sub
    have hE_sec : E ⊆ closedRightSector ρ Θ := fun z hz ↦ hcl_sub (subset_closure (hE_sub hz))
    have h0_notMem_M : (0 : ℂ) ∉ M := by
      rintro ⟨w, hw, h0⟩; dsimp only at h0; rw [smul_eq_mul, mul_eq_zero] at h0
      exact h0.elim (fun h ↦ hρ₀.ne' (Complex.ofReal_eq_zero.mp h))
        (fun h ↦ (mem_openSectorDisc_iff.mp hw).1 h)
    let E_pos : Set ℂ := (fun z ↦ Complex.exp ((η : ℂ) * I) * z) '' E
    let E_neg : Set ℂ := (fun z ↦ Complex.exp (-(η : ℂ) * I) * z) '' E
    have hEp_sub : E_pos ⊆ closedRightSector ρ (Θ + η) := by
      rintro _ ⟨z, hz, rfl⟩; exact exp_mul_mem_closedRightSector hΘ₀.le hη₀.le hsum.le (hE_sec hz)
    have hEm_sub : E_neg ⊆ closedRightSector ρ (Θ + η) := by
      rintro _ ⟨z, hz, rfl⟩
      exact exp_neg_mul_mem_closedRightSector hΘ₀.le hη₀.le hsum.le (hE_sec hz)
    have h0_pos : (0 : ℂ) ∉ E_pos := by
      rintro ⟨z, hz, h0⟩
      exact h0_notMem_M (((mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)) ▸ hE_sub hz)
    have h0_neg : (0 : ℂ) ∉ E_neg := by
      rintro ⟨z, hz, h0⟩
      exact h0_notMem_M (((mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)) ▸ hE_sub hz)
    obtain ⟨c₁, hc₁, hlim₁⟩ := hr_pos_int E_pos (hE_comp.image (continuous_const.mul continuous_id))
      hEp_sub h0_pos
    obtain ⟨c₂, hc₂, hlim₂⟩ := hr_neg_int E_neg (hE_comp.image (continuous_const.mul continuous_id))
      hEm_sub h0_neg
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ((ereal_limsup_eq_zero_iff_tendsto_zero
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Complex.supNormOn_nonneg _ _)
        (Real.exp_pos _).le)).mp hlim₁) 1 zero_lt_one
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ((ereal_limsup_eq_zero_iff_tendsto_zero
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Complex.supNormOn_nonneg _ _)
        (Real.exp_pos _).le)).mp hlim₂) 1 zero_lt_one
    set c₀ : ℝ := min (c_arc / 6) (min (c₁ / 6) (c₂ / 6))
    have hc₀ : 0 < c₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    refine ⟨c₀ / 2, half_pos hc₀, ereal_limsup_mul_exp_eq_zero_of_eventually_le
      (C := M_arc + 2 * ‖κ‖)
      (Filter.Eventually.of_forall fun _ ↦ Complex.supNormOn_nonneg _ _) (half_lt_self hc₀)
      (Filter.eventually_atTop.mpr ⟨max 6 (3 * max N₁ N₂ + 3), fun n hn ↦ ?_⟩)⟩
    have hm_N₁ : N₁ ≤ n / 3 := by
      have := (le_max_right _ _).trans hn; have := le_max_left N₁ N₂; omega
    have hm_N₂ : N₂ ≤ n / 3 := by
      have := (le_max_right _ _).trans hn; have := le_max_right N₁ N₂; omega
    have hm_ge : (n : ℝ) / 6 ≤ ((n / 3 : ℕ) : ℝ) := by
      have : n ≤ 6 * (n / 3) := by have := (le_max_left _ _).trans hn; omega
      have hcast : (n : ℝ) ≤ 6 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hsup₁ : Complex.supNormOn E_pos (fun w ↦ rayCauchyIntegral R₁ g_p w - r_pos (n / 3) w) ≤
        Real.exp (-c₁ * (n / 3 : ℕ)) := by
      have hd := (hN₁ (n / 3) hm_N₁).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Complex.supNormOn_nonneg _ _)
        (Real.exp_pos _).le)] at hd
      refine ((le_div_iff₀ (Real.exp_pos (c₁ * ((n / 3 : ℕ) : ℝ)))).mpr hd).trans_eq ?_
      rw [one_div, ← Real.exp_neg, neg_mul]
    have hsup₂ : Complex.supNormOn E_neg (fun w ↦ rayCauchyIntegral R₁ g_m w - r_neg (n / 3) w) ≤
        Real.exp (-c₂ * (n / 3 : ℕ)) := by
      have hd := (hN₂ (n / 3) hm_N₂).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Complex.supNormOn_nonneg _ _)
        (Real.exp_pos _).le)] at hd
      refine ((le_div_iff₀ (Real.exp_pos (c₂ * ((n / 3 : ℕ) : ℝ)))).mpr hd).trans_eq ?_
      rw [one_div, ← Real.exp_neg, neg_mul]
    refine Complex.supNormOn_le (fun z hzE ↦ ?_) (mul_nonneg (by positivity) (Real.exp_pos _).le)
    have hz := hE_sec hzE
    have hb0 : M_arc * Real.exp (-c_arc * (n / 3 : ℕ)) ≤ M_arc * Real.exp (-c₀ * n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by have : c₀ ≤ c_arc / 6 := min_le_left _ _; nlinarith)) hM_arc.le
    have hb1 : ‖κ‖ * ‖rayCauchyIntegral R₁ g_p (Complex.exp ((η : ℂ) * I) * z) -
        r_pos (n / 3) (Complex.exp ((η : ℂ) * I) * z)‖ ≤ ‖κ‖ * Real.exp (-c₀ * n) :=
      mul_le_mul_of_nonneg_left (((Complex.norm_le_supNormOn
        (hE_comp.image (continuous_const.mul continuous_id))
        ((hcont_p (n / 3) (by have := (le_max_left _ _).trans hn; omega)).mono hEp_sub)
        ⟨z, hzE, rfl⟩).trans hsup₁).trans (Real.exp_le_exp.mpr
          (by have : c₀ ≤ c₁ / 6 := (min_le_right _ _).trans (min_le_left _ _); nlinarith)))
        (norm_nonneg κ)
    have hb2 : ‖κ‖ * ‖rayCauchyIntegral R₁ g_m (Complex.exp (-(η : ℂ) * I) * z) -
        r_neg (n / 3) (Complex.exp (-(η : ℂ) * I) * z)‖ ≤ ‖κ‖ * Real.exp (-c₀ * n) :=
      mul_le_mul_of_nonneg_left (((Complex.norm_le_supNormOn
        (hE_comp.image (continuous_const.mul continuous_id))
        ((hcont_m (n / 3) (by have := (le_max_left _ _).trans hn; omega)).mono hEm_sub)
        ⟨z, hzE, rfl⟩).trans hsup₂).trans (Real.exp_le_exp.mpr
          (by have : c₀ ≤ c₂ / 6 := (min_le_right _ _).trans (min_le_right _ _); nlinarith)))
        (norm_nonneg κ)
    refine (hpt_err (by have := (le_max_left _ _).trans hn; omega) z hz).trans
      ((add_le_add (add_le_add hb0 hb1) hb2).trans_eq ?_)
    ring

/-- Non-vacuity witness instantiating `exists_rational_approx_sectorDisc` on $z \mapsto z^{1/2}$
(extended by $0$ at $0$) with $\Theta = \pi / 4$, $\rho = 1 / 2$, and $\delta = 1 / 2$. -/
theorem exists_rational_approx_sectorDisc_sqrt_witness :
    let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else z ^ ((1 / 2 : ℝ) : ℂ)
    let M : Set ℂ := ((1 / 2 : ℝ) : ℂ) • openSectorDisc (Real.pi / 4)
    ∃ r : ℕ → (ℂ → ℂ),
      (∀ n ≥ 1, IsRationalOfDegOn n (closure M) (r n)) ∧
      (∃ C > (0 : ℝ),
        (fun n : ℕ ↦ Complex.supNormOn (closure M) (fun z ↦ f z - r n z)) =O[atTop]
          (fun n : ℕ ↦ Real.exp (-C * Real.sqrt n))) ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ M →
        ∃ c > (0 : ℝ),
          limsup (fun n : ℕ ↦ ((Complex.supNormOn E (fun z ↦ f z - r n z) *
            Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else z ^ ((1 / 2 : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f slitUnitDisc := by
    refine DifferentiableOn.congr (f := fun z : ℂ ↦ z ^ ((1 / 2 : ℝ) : ℂ)) (fun z hz ↦ ?_)
      fun z hz ↦ by
        dsimp [f]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (mem_slitUnitDisc_iff.mp hz).1
    have hslit : z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; by_contra! hcon
      rw [slitUnitDisc_eq_ball_diff] at hz; exact hz.2 hcon
    exact (differentiableAt_id.cpow_const hslit).differentiableWithinAt
  have hf_norm : ∀ z : ℂ, ‖f z‖ = ‖z‖ ^ (1 / 2 : ℝ) := fun z ↦ by
    dsimp [f]; by_cases hz0 : z = 0
    · subst hz0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0), Complex.norm_cpow_real]
  have hf_bdd : ∃ B : ℝ, ∀ z ∈ slitUnitDisc, ‖f z‖ ≤ B := ⟨1, fun z hz ↦ by
    rw [hf_norm z]
    exact (Real.rpow_le_rpow (norm_nonneg z) (mem_slitUnitDisc_iff.mp hz).2.1.le
      (by norm_num)).trans_eq (by simp)⟩
  have hf_zero : f =O[𝓝[insert (0 : ℂ) slitUnitDisc] (0 : ℂ)]
      (fun z : ℂ ↦ ‖z‖ ^ (1 / 2 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [hf_norm z, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul])
  exact exists_rational_approx_sectorDisc (by positivity) (by linarith [Real.pi_pos])
    (by norm_num) (by norm_num) (by norm_num) hf_diff hf_bdd hf_zero

end Papers.arxiv_2210_09567
