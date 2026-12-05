module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Reshma Sanjhira, "On the
   matrix function $_pR_q(A, B; z)$ and its fractional calculus properties", arXiv:2210.12354,
   https://arxiv.org/abs/2210.12354, DOI: https://doi.org/10.46298/cm.10205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12354.Defs

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Convergence Theory for ${}_pR_q(A, B; z)$ (Theorem 3.1(1) and Domain Bounds)

This module proves asymptotic operator-norm estimates for $\Gamma^{-1}(n A + B)$, $(C)_n$, and
$(D)_n^{-1}$ under positive stability, and establishes Theorem 3.1(1) of Dwivedi–Sanjhira
(`arXiv:2210.12354`): when $p \le q + 1$, the matrix series ${}_pR_q(A, B; z)$ converges
absolutely for every finite $z \in \mathbb{C}$ and defines an entire matrix-valued function.
We also establish convergence on the open unit disk $\lvert z \rvert < 1$ for $A = I$ and
$p \le q + 2$, needed in Section 5.

## Main declarations

* `Papers.arxiv_2210_12354.l2_opNorm_invGamma_add_nsmul_le`: super-exponential decay
  $\|\Gamma^{-1}(n A + B)\|_{2 \to 2} \le C R^n / \lfloor n / K \rfloor!$ for positive-stable $A$.
* `Papers.arxiv_2210_12354.l2_opNorm_pochhammer_le`,
  `Papers.arxiv_2210_12354.l2_opNorm_pochhammer_inv_le`: polynomial-factorial bounds for $(C)_n$
  and $(D)_n^{-1}$.
* `Papers.arxiv_2210_12354.summable_norm_pRqTerm_of_le`,
  `Papers.arxiv_2210_12354.summable_pRqTerm_of_le`,
  `Papers.arxiv_2210_12354.differentiable_pRq_of_le`: Theorem 3.1(1) entire convergence for
  $p \le q + 1$.
* `Papers.arxiv_2210_12354.theorem_3_1_1`: faithful bundled Theorem 3.1(1) statement under the
  paper's positive-stability hypotheses.
* `Papers.arxiv_2210_12354.summable_norm_pRqTerm_one_of_le`: convergence on $\lvert z \rvert < 1$
  when $A = I$ and $p \le q + 2$.

## Source correspondence

* `CiM-573-Dwivedi_Sanjhira.tex` (Section 3, Theorem 3.1(1),
  L134–L137).

## Formalization Notes

Theorem 3.1 parts (2), (3), and (4) are refuted in `Papers/arxiv_2210_12354/ConvergenceErrata.lean`.
See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2210_12354

/-! ### 1. Scalar Vertical-Strip Reciprocal Gamma Estimates -/

section ScalarBounds

private lemma prod_le_prod_nonneg {κ : Type*} (s : Finset κ) {f g : κ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma norm_inv_gamma_strip_le :
    ∃ C₀ > 0, ∀ w : ℂ, (1 / 4 : ℝ) ≤ w.re → w.re ≤ 5 / 4 →
      ‖(Complex.Gamma w)⁻¹‖ ≤ C₀ * Real.exp (Real.pi * |w.im|) := by
  let K₁ : Set ℂ := Metric.closedBall (1 : ℂ) (1 / 2)
  have hcont₁ : ContinuousOn (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) K₁ :=
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn hcont₁
  let C₁ : ℝ := max M₁ 1
  have hcont₂ : ContinuousOn Real.Gamma (Set.Icc (3 / 4 : ℝ) (7 / 4)) := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hcx : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := by
      refine Complex.differentiableAt_Gamma (x : ℂ) fun m hm ↦ ?_
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc_re : ContinuousAt (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re) x :=
      (Complex.continuous_re.continuousAt).comp
        (hcx.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have heq : (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re) = Real.Gamma := by
      ext t; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [heq] at hc_re
    exact hc_re.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 7 / 4)).exists_bound_of_continuousOn hcont₂
  let C₂ : ℝ := (2 * max M₂ 1) / Real.pi
  let C₀ : ℝ := max C₁ C₂
  refine ⟨C₀, lt_of_lt_of_le (by positivity : (0 : ℝ) < C₁) (le_max_left _ _), ?_⟩
  intro w hw_lo hw_hi
  by_cases hball : ‖w - 1‖ ≤ 1 / 2
  · have hwK₁ : w ∈ K₁ := by simpa [K₁, Metric.mem_closedBall, Complex.dist_eq] using hball
    have hle1 : ‖(Complex.Gamma w)⁻¹‖ ≤ C₀ := (hM₁ w hwK₁).trans ((le_max_left M₁ 1).trans
      (le_max_left C₁ C₂))
    have hexp : 1 ≤ Real.exp (Real.pi * |w.im|) :=
      Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hexp (lt_of_lt_of_le (by positivity : (0 : ℝ) < C₁)
      (le_max_left C₁ C₂)).le]
  · push Not at hball
    have hw_not_int : ∀ m : ℤ, w ≠ m := fun m hm ↦ by
      have hmre : (m : ℝ) = w.re := by simpa using (congrArg Complex.re hm).symm
      have hm_lo : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      have hm_hi : m < (2 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 2)
      have hm1 : m = 1 := by omega
      rw [hm1, Int.cast_one] at hm
      rw [hm, sub_self, norm_zero] at hball
      norm_num at hball
    have hw1_ne : 1 - w ≠ 0 := fun h ↦ by
      have : w = (1 : ℤ) := by simpa using (sub_eq_zero.mp h).symm
      exact hw_not_int 1 this
    have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := by
      intro h
      rw [Complex.sin_eq_zero_iff] at h
      obtain ⟨k, hk⟩ := h
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hwk : w = k := mul_left_cancel₀ hpi_ne (by rw [hk, mul_comm])
      exact hw_not_int k hwk
    have hrefl : (Complex.Gamma w)⁻¹ =
        (Complex.sin (Real.pi * w) / Real.pi) * Complex.Gamma (1 - w) := by
      have hgm := Complex.Gamma_mul_Gamma_one_sub w
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      refine inv_eq_of_mul_eq_one_right ?_
      calc Complex.Gamma w * ((Complex.sin (Real.pi * w) / Real.pi) * Complex.Gamma (1 - w))
          = (Complex.Gamma w * Complex.Gamma (1 - w)) *
              (Complex.sin (Real.pi * w) / Real.pi) := by ring
        _ = (Real.pi / Complex.sin (Real.pi * w)) * (Complex.sin (Real.pi * w) / Real.pi) := by
            rw [hgm]
        _ = 1 := by field_simp [hsin_ne, hpi_ne]
    have hsin_bd : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
      rw [Complex.sin]
      have h1 : ‖Complex.exp (-((Real.pi : ℂ) * w) * I)‖ ≤ Real.exp (Real.pi * |w.im|) := by
        rw [Complex.norm_exp]
        have hre : (-((Real.pi : ℂ) * w) * I).re = Real.pi * w.im := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self w.im) Real.pi_pos.le)
      have h2 : ‖Complex.exp (((Real.pi : ℂ) * w) * I)‖ ≤ Real.exp (Real.pi * |w.im|) := by
        rw [Complex.norm_exp]
        have hre : (((Real.pi : ℂ) * w) * I).re = -(Real.pi * w.im) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, ← mul_neg]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs w.im) Real.pi_pos.le)
      calc ‖(Complex.exp (-((Real.pi : ℂ) * w) * I) - Complex.exp (((Real.pi : ℂ) * w) * I)) *
              I / 2‖
          = ‖Complex.exp (-((Real.pi : ℂ) * w) * I) - Complex.exp (((Real.pi : ℂ) * w) * I)‖ *
              ‖I‖ / ‖(2 : ℂ)‖ := by rw [norm_div, norm_mul]
        _ ≤ (‖Complex.exp (-((Real.pi : ℂ) * w) * I)‖ +
              ‖Complex.exp (((Real.pi : ℂ) * w) * I)‖) * 1 / 2 := by
            simp only [Complex.norm_I, Complex.norm_ofNat]
            gcongr
            exact norm_sub_le _ _
        _ ≤ (Real.exp (Real.pi * |w.im|) + Real.exp (Real.pi * |w.im|)) * 1 / 2 := by gcongr
        _ = Real.exp (Real.pi * |w.im|) := by ring
    have hgam1 : ‖Complex.Gamma (1 - w)‖ ≤ 2 * max M₂ 1 := by
      have hadd : Complex.Gamma (2 - w) = (1 - w) * Complex.Gamma (1 - w) := by
        have h := Complex.Gamma_add_one (1 - w) hw1_ne
        simpa [show (1 - w) + 1 = 2 - w by ring] using h
      have hdiv : Complex.Gamma (1 - w) = Complex.Gamma (2 - w) / (1 - w) := by
        rw [hadd, mul_div_cancel_left₀ _ hw1_ne]
      have hre2 : (3 / 4 : ℝ) ≤ (2 - w).re ∧ (2 - w).re ≤ 7 / 4 := by
        have h2re : ((2 : ℂ) - w).re = 2 - w.re := by simp
        rw [h2re]
        constructor <;> linarith
      have h2_le : ‖Complex.Gamma (2 - w)‖ ≤ max M₂ 1 := by
        have hle := Complex.norm_Gamma_le_Gamma_re (by linarith [hre2.1] : 0 < (2 - w).re)
        have hbd : ‖Real.Gamma (2 - w).re‖ ≤ M₂ := hM₂ (2 - w).re hre2
        rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith [hre2.1])).le] at hbd
        exact hle.trans (hbd.trans (le_max_left M₂ 1))
      have h1w_gt : (1 / 2 : ℝ) < ‖1 - w‖ := by rwa [norm_sub_rev]
      rw [hdiv, norm_div]
      rw [div_le_iff₀ (by linarith)]
      have hmax_nonneg : 0 ≤ 2 * max M₂ 1 := by positivity
      calc ‖Complex.Gamma (2 - w)‖ ≤ max M₂ 1 := h2_le
        _ = (2 * max M₂ 1) * (1 / 2) := by ring
        _ ≤ (2 * max M₂ 1) * ‖1 - w‖ := by gcongr
    rw [hrefl, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc (‖Complex.sin (Real.pi * w)‖ / Real.pi) * ‖Complex.Gamma (1 - w)‖
        ≤ (Real.exp (Real.pi * |w.im|) / Real.pi) * (2 * max M₂ 1) := by
          gcongr
      _ = C₂ * Real.exp (Real.pi * |w.im|) := by dsimp only [C₂]; ring
      _ ≤ C₀ * Real.exp (Real.pi * |w.im|) := by
          gcongr
          exact le_max_right C₁ C₂

private lemma gamma_add_nat_eq_prod {w₀ : ℂ} (hw₀ : ∀ k : ℕ, w₀ + (k : ℂ) ≠ 0) (m : ℕ) :
    Complex.Gamma (w₀ + (m : ℂ)) = (∏ k ∈ Finset.range m, (w₀ + (k : ℂ))) * Complex.Gamma w₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ (hw₀ m),
      ih, Finset.prod_range_succ]
    ring

private lemma norm_inv_gamma_re_ge_quarter :
    ∃ C₀ > 0, ∀ w : ℂ, (1 / 4 : ℝ) ≤ w.re →
      ‖(Complex.Gamma w)⁻¹‖ ≤ C₀ * Real.exp (Real.pi * |w.im|) *
        ((4 : ℝ) ^ Nat.floor (w.re - 1 / 4) / ((Nat.floor (w.re - 1 / 4)).factorial : ℝ)) := by
  obtain ⟨C₀, hC₀, hstrip⟩ := norm_inv_gamma_strip_le
  refine ⟨C₀, hC₀, fun w hw ↦ ?_⟩
  let m : ℕ := Nat.floor (w.re - 1 / 4)
  let w₀ : ℂ := w - (m : ℂ)
  have hm_nonneg : 0 ≤ w.re - 1 / 4 := sub_nonneg.mpr hw
  have hm_le : (m : ℝ) ≤ w.re - 1 / 4 := Nat.floor_le hm_nonneg
  have hlt_m : w.re - 1 / 4 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw₀_re_lo : (1 / 4 : ℝ) ≤ w₀.re := by
    simp only [w₀, Complex.sub_re, Complex.natCast_re]; linarith
  have hw₀_re_hi : w₀.re ≤ 5 / 4 := by
    simp only [w₀, Complex.sub_re, Complex.natCast_re]; linarith
  have hw₀_im : w₀.im = w.im := by simp [w₀]
  have hw₀_ne : ∀ k : ℕ, w₀ + (k : ℂ) ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgam : Complex.Gamma w = (∏ k ∈ Finset.range m, (w₀ + (k : ℂ))) * Complex.Gamma w₀ := by
    simpa [w₀] using gamma_add_nat_eq_prod hw₀_ne m
  have hgam_inv : (Complex.Gamma w)⁻¹ =
      (∏ k ∈ Finset.range m, (w₀ + (k : ℂ))⁻¹) * (Complex.Gamma w₀)⁻¹ := by
    rw [hgam, mul_inv_rev, Finset.prod_inv_distrib, mul_comm]
  have hprod_le : ‖∏ k ∈ Finset.range m, (w₀ + (k : ℂ))⁻¹‖ ≤
      (4 : ℝ) ^ m / (m.factorial : ℝ) := by
    rw [norm_prod]
    calc ∏ k ∈ Finset.range m, ‖(w₀ + (k : ℂ))⁻¹‖
        ≤ ∏ k ∈ Finset.range m, (4 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          refine prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
          rw [norm_inv]
          have hre_ge : ((k + 1 : ℕ) : ℝ) / 4 ≤ ‖w₀ + (k : ℂ)‖ := by
            have hk_re : ((k + 1 : ℕ) : ℝ) / 4 ≤ (w₀ + (k : ℂ)).re := by
              simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
              linarith
            exact hk_re.trans (Complex.re_le_norm _)
          have hpos_den : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 4 := by positivity
          calc ‖w₀ + (k : ℂ)‖⁻¹ ≤ (((k + 1 : ℕ) : ℝ) / 4)⁻¹ := inv_anti₀ hpos_den hre_ge
            _ = 4 / ((k + 1 : ℕ) : ℝ) := by rw [inv_div]
      _ = (4 : ℝ) ^ m / (m.factorial : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
            ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [hgam_inv, norm_mul]
  calc ‖∏ k ∈ Finset.range m, (w₀ + (k : ℂ))⁻¹‖ * ‖(Complex.Gamma w₀)⁻¹‖
      ≤ ((4 : ℝ) ^ m / (m.factorial : ℝ)) * (C₀ * Real.exp (Real.pi * |w₀.im|)) := by
        gcongr
        exact hstrip w₀ hw₀_re_lo hw₀_re_hi
    _ = C₀ * Real.exp (Real.pi * |w.im|) * ((4 : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [hw₀_im]; ring

private lemma four_pow_div_factorial_anti {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (4 : ℝ) ^ b / (b.factorial : ℝ) ≤ (4 : ℝ) ^ a / (a.factorial : ℝ) := by
  induction hab with
  | refl => rfl
  | @step m hm ih =>
    have hm3 : 3 ≤ m := ha.trans hm
    have hstep : (4 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ (4 : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have h4 : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 1)
      calc (4 : ℝ) ^ m * 4 / ((m + 1 : ℕ) * (m.factorial : ℝ))
          = (4 / ((m + 1 : ℕ) : ℝ)) * ((4 : ℝ) ^ m / (m.factorial : ℝ)) := by ring
        _ ≤ 1 * ((4 : ℝ) ^ m / (m.factorial : ℝ)) := by
            gcongr
            exact (div_le_one (by positivity)).mpr h4
        _ = (4 : ℝ) ^ m / (m.factorial : ℝ) := one_mul _
    exact hstep.trans ih

private lemma summable_pow_div_floor_div_factorial {K : ℕ} (hK : 1 ≤ K) (R : ℝ) :
    Summable fun n : ℕ ↦ R ^ n / ((n / K).factorial : ℝ) := by
  let R₀ : ℝ := max |R| 1
  have hR₀ : 1 ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀
  let g : ℕ → ℝ := fun n ↦ R₀ ^ n / ((n / K).factorial : ℝ)
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by positivity
  have hcol : ∀ r : Fin K, Summable fun t : ℕ ↦ g (K * t + r) := fun r ↦ by
    have heq : (fun t : ℕ ↦ g (K * t + r)) =
        fun t : ℕ ↦ R₀ ^ (r : ℕ) * ((R₀ ^ K) ^ t / (t.factorial : ℝ)) := by
      ext t
      have hdiv : (K * t + (r : ℕ)) / K = t := by
        rw [Nat.mul_add_div hK, Nat.div_eq_of_lt r.isLt, add_zero]
      dsimp only [g]
      rw [hdiv, pow_add, pow_mul]; ring
    rw [heq]
    exact (Real.summable_pow_div_factorial (R₀ ^ K)).mul_left _
  let B : ℝ := ∑ r : Fin K, ∑' t : ℕ, g (K * t + r)
  have hsum_g : Summable g := by
    refine summable_of_sum_range_le (c := B) hg_nonneg fun M ↦ ?_
    let f : ℕ ↪ Fin K × ℕ :=
      { toFun := fun n ↦ (⟨n % K, Nat.mod_lt n hK⟩, n / K)
        inj' := fun n₁ n₂ h ↦ by
          have h1 := congrArg (fun p : Fin K × ℕ ↦ (p.1 : ℕ)) h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          have hn1 := Nat.div_add_mod n₁ K
          have hn2 := Nat.div_add_mod n₂ K
          rw [← hn1, ← hn2, h1, h2] }
    have hsub : Finset.map f (Finset.range M) ⊆
        (Finset.univ : Finset (Fin K)) ×ˢ Finset.range M := by
      intro p hp
      rw [Finset.mem_map] at hp
      obtain ⟨n, hn, rfl⟩ := hp
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨Finset.mem_univ _, (Nat.div_le_self n K).trans_lt (Finset.mem_range.mp hn)⟩
    have hsum_map : ∑ n ∈ Finset.range M, g n =
        ∑ p ∈ Finset.map f (Finset.range M), g (K * p.2 + p.1) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change g n = g (K * (n / K) + n % K)
      rw [Nat.div_add_mod n K]
    calc ∑ n ∈ Finset.range M, g n
        = ∑ p ∈ Finset.map f (Finset.range M), g (K * p.2 + p.1) := hsum_map
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin K)) ×ˢ Finset.range M, g (K * p.2 + p.1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg_nonneg _
      _ = ∑ r : Fin K, ∑ t ∈ Finset.range M, g (K * t + r) :=
          Finset.sum_product' (Finset.univ : Finset (Fin K)) (Finset.range M)
            fun r t ↦ g (K * t + r)
      _ ≤ ∑ r : Fin K, ∑' t : ℕ, g (K * t + r) :=
          Finset.sum_le_sum fun r _ ↦ (hcol r).sum_le_tsum (Finset.range M)
            fun _ _ ↦ hg_nonneg _
  refine hsum_g.of_norm_bounded (fun n ↦ ?_)
  have hfac_pos : (0 : ℝ) < ((n / K).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n / K))
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos]
  dsimp only [g]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg R) (le_max_left _ _) n)
    hfac_pos.le

end ScalarBounds

/-! ### 2. Matrix `invGamma` Super-Exponential Decay and Pochhammer Norm Bounds -/

section MatrixNormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma invGamma_nsmul_add_eq_holoCalc {A B : Matrix ι ι ℂ} {U : Set ℂ} (hU : IsOpen U)
    {n : ℕ} (hn : 1 ≤ n) (hspec : spectrum ℂ (A + (n : ℂ)⁻¹ • B) ⊆ U) :
    Matrix.invGamma (n • A + B) =
      PaperLib.Matrix.holoCalc U (fun z : ℂ ↦ (Complex.Gamma ((n : ℂ) * z))⁻¹)
        (A + (n : ℂ)⁻¹ • B) := by
  let S : Matrix ι ι ℂ := A + (n : ℂ)⁻¹ • B
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_eq : (n : ℂ) • S = n • A + B := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, ← Nat.cast_smul_eq_nsmul ℂ]
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma ((n : ℂ) * z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp
      ((differentiable_const (n : ℂ)).mul differentiable_id)
  have hcomp :
      PaperLib.Matrix.analyticCalc ((fun w ↦ (Complex.Gamma w)⁻¹) ∘ (fun z : ℂ ↦ (n : ℂ) * z))
        S =
      PaperLib.Matrix.analyticCalc (fun w ↦ (Complex.Gamma w)⁻¹)
        (PaperLib.Matrix.analyticCalc (fun z ↦ (n : ℂ) * z) S) :=
    PaperLib.Matrix.analyticCalc_comp (fun _ _ ↦ (differentiable_const (n : ℂ) |>.mul
      differentiable_id).analyticAt _)
      fun _ _ ↦ Complex.differentiable_one_div_Gamma.analyticAt _
  have hlin : PaperLib.Matrix.analyticCalc (fun z : ℂ ↦ (n : ℂ) * z) S = (n : ℂ) • S := by
    change PaperLib.Matrix.analyticCalc (fun z ↦ (n : ℂ) * id z) S = (n : ℂ) • S
    rw [PaperLib.Matrix.analyticCalc_smul (n : ℂ) (fun _ _ ↦ differentiable_id.analyticAt _),
      PaperLib.Matrix.analyticCalc_id]
  rw [← hS_eq, Matrix.invGamma_eq_analyticCalc, ← hlin, ← hcomp]
  exact PaperLib.Matrix.analyticCalc_eq_holoCalc hU hspec hdiff.differentiableOn

/-- Super-exponential operator-norm decay of $\Gamma^{-1}(n A + B)$ for positive-stable `A`:
there exist `C > 0`, `R > 0`, and `K ≥ 1` such that
$\|\Gamma^{-1}(n A + B)\|_{2 \to 2} \le C R^n / \lfloor n / K \rfloor!$ for all `n : ℕ`. -/
theorem l2_opNorm_invGamma_add_nsmul_le {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (B : Matrix ι ι ℂ) :
    ∃ C > 0, ∃ R > 0, ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ,
      ‖Matrix.invGamma (n • A + B)‖ ≤ C * R ^ n / ((n / K).factorial : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : Subsingleton (Matrix ι ι ℂ) := inferInstance
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, fun n ↦ ?_⟩
    rw [Subsingleton.elim (Matrix.invGamma (n • A + B)) 0, norm_zero]
    positivity
  · let δ : ℝ := A.spectralLowerRe
    have hδ : 0 < δ := (Matrix.isPositiveStable_iff_spectralLowerRe_pos A).mp hA
    let U : Set ℂ := {z : ℂ | δ / 2 < z.re}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hAU : spectrum ℂ A ⊆ U := fun z hz ↦ by
      change δ / 2 < z.re
      linarith [Matrix.spectralLowerRe_le_re hz]
    let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
    let TB : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B
    have hspecT : spectrum ℂ T = spectrum ℂ A :=
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv A
    have hTU : spectrum ℂ T ⊆ U := hspecT ▸ hAU
    obtain ⟨Ccyc, hC, hCU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hTU
    let W : Set ℂ := U ∩ Subtype.val ''
      {z : {z : ℂ // z ∉ Ccyc.trace} | TauCeti.Contour.Cycle.windingNumber z Ccyc = 1}
    have hW_open : IsOpen W := by
      refine hU.inter ?_
      exact (TauCeti.Contour.Cycle.isCompact_trace Ccyc).isClosed.isOpen_compl.isOpenMap_subtype_val
        _ ((TauCeti.Contour.Cycle.isLocallyConstant_windingNumber Ccyc).isOpen_fiber 1)
    have hTW : spectrum ℂ T ⊆ W := fun z hz ↦
      ⟨hTU hz, ⟨⟨z, fun htr ↦ _root_.spectrum.mem_iff.mp hz
        ((T.mem_resolventSet_toPMap_top_iff z).mp
          (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet htr))⟩,
        hC.windingNumber_eq_one z hz, rfl⟩⟩
    have hres_cont : ContinuousOn (fun s ↦ _root_.resolvent T s) Ccyc.trace :=
      ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
        (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet)).congr fun s hs ↦
          (T.resolvent_toPMap_top ((T.mem_resolventSet_toPMap_top_iff s).mp
            (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet hs))).symm
    obtain ⟨MR, hMR⟩ :=
      (TauCeti.Contour.Cycle.isCompact_trace Ccyc).exists_bound_of_continuousOn hres_cont
    let MR' : ℝ := max MR 1
    have hMR'_pos : 0 < MR' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htend_inv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv, Complex.norm_natCast]
      exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have htend_T : Tendsto (fun n : ℕ ↦ T + (n : ℂ)⁻¹ • TB) atTop (𝓝 T) := by
      have htend_smul : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • TB) atTop (𝓝 ((0 : ℂ) • TB)) :=
        htend_inv.smul (tendsto_const_nhds (x := TB))
      rw [zero_smul] at htend_smul
      simpa only [add_zero] using (tendsto_const_nhds (x := T)).add htend_smul
    have hev_spec : ∀ᶠ n : ℕ in atTop, spectrum ℂ (T + (n : ℂ)⁻¹ • TB) ⊆ W := by
      have hu := _root_.upperHemicontinuous_spectrum ℂ
        (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) T W (hW_open.mem_nhdsSet.mpr hTW)
      exact (htend_T.eventually hu).mono fun _ hS ↦ subset_of_mem_nhdsSet hS
    have hev_ball : ∀ᶠ n : ℕ in atTop, ‖(T + (n : ℂ)⁻¹ • TB) - T‖ < (2 * MR')⁻¹ := by
      have hcont : Continuous (fun S : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ ‖S - T‖) :=
        (continuous_id.sub continuous_const).norm
      have ht : Tendsto (fun n : ℕ ↦ ‖(T + (n : ℂ)⁻¹ • TB) - T‖) atTop (𝓝 ‖T - T‖) :=
        hcont.continuousAt.tendsto.comp htend_T
      rw [sub_self, norm_zero] at ht
      exact ht.eventually_lt_const (inv_pos.mpr (by positivity : 0 < 2 * MR'))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_spec.and hev_ball)
    obtain ⟨RC, hRC⟩ := (TauCeti.Contour.Cycle.isCompact_trace Ccyc).isBounded.subset_closedBall 0
    let R_C : ℝ := max RC 1
    have hR_C_pos : 0 < R_C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hs_im_le : ∀ s ∈ Ccyc.trace, |s.im| ≤ R_C := fun s hs ↦ by
      have hmem := hRC hs
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact (Complex.abs_im_le_norm s).trans (hmem.trans (le_max_left _ _))
    have hs_re_gt : ∀ s ∈ Ccyc.trace, δ / 2 < s.re := fun s hs ↦
      TauCeti.Contour.Cycle.isIn_iff.mp hCU hs
    obtain ⟨C₀, hC₀_pos, hstrip⟩ := norm_inv_gamma_re_ge_quarter
    let K : ℕ := Nat.ceil (4 / δ) + 1
    have hK_pos : 1 ≤ K := by omega
    have hK_delta : (2 : ℝ) ≤ (K : ℝ) * (δ / 2) := by
      have hceil : 4 / δ ≤ (K : ℝ) :=
        (Nat.le_ceil (4 / δ)).trans (by exact_mod_cast Nat.le_succ _)
      calc (2 : ℝ) = (4 / δ) * (δ / 2) := by field_simp [hδ.ne']; norm_num
        _ ≤ (K : ℝ) * (δ / 2) := by gcongr
    let Lcyc : ℝ := (2 * Real.pi)⁻¹ * ∑ γ ∈ FreeAbelianGroup.support Ccyc,
      |(FreeAbelianGroup.coeff γ Ccyc : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖
    have hLcyc0 : 0 ≤ Lcyc := mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
        (setIntegral_nonneg measurableSet_uIoc fun _ _ ↦ norm_nonneg _))
    let R : ℝ := max (Real.exp (Real.pi * R_C) * 4) 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let C_tail : ℝ := max (Lcyc * (2 * MR' * C₀)) 1
    have hC_tail : 0 < C_tail := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let N₂ : ℕ := max N₁ (4 * K)
    let C : ℝ := max C_tail (Finset.sup' (Finset.range (N₂ + 1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      fun n ↦ ‖Matrix.invGamma (n • A + B)‖ * ((n / K).factorial : ℝ) / R ^ n)
    refine ⟨C, lt_of_lt_of_le hC_tail (le_max_left _ _), R, hR_pos, K, hK_pos, fun n ↦ ?_⟩
    by_cases hn : n < N₂ + 1
    · have hmem : n ∈ Finset.range (N₂ + 1) := Finset.mem_range.mpr hn
      have hsup : ‖Matrix.invGamma (n • A + B)‖ * ((n / K).factorial : ℝ) / R ^ n ≤ C :=
        (Finset.le_sup' (f := fun m ↦ ‖Matrix.invGamma (m • A + B)‖ *
          ((m / K).factorial : ℝ) / R ^ m) hmem).trans (le_max_right _ _)
      rw [div_le_iff₀ (pow_pos hR_pos n)] at hsup
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
      linarith [mul_comm C (R ^ n)]
    · have hn_ge : N₂ + 1 ≤ n := not_lt.mp hn
      have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans (hn_ge.trans' (Nat.le_succ _))
      have hnK4 : 4 * K ≤ n := (le_max_right _ _).trans (hn_ge.trans' (Nat.le_succ _))
      have hn1 : 1 ≤ n := by omega
      obtain ⟨hSW, hSball⟩ := hN₁ n hnN₁
      let S_mat : Matrix ι ι ℂ := A + (n : ℂ)⁻¹ • B
      let T_n : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) S_mat
      have hTn_eq : T_n = T + (n : ℂ)⁻¹ • TB := by
        simp [T_n, S_mat, T, TB, map_add, map_smul]
      have hspecS : spectrum ℂ S_mat ⊆ U := by
        have heq : spectrum ℂ T_n = spectrum ℂ S_mat :=
          AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv S_mat
        rw [← heq, hTn_eq]
        exact fun z hz ↦ (hSW hz).1
      have hCS : (T_n.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T_n) Ccyc := {
        isIn_resolventSet := TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦ by
          rw [T_n.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
            ← _root_.spectrum.notMem_iff, hTn_eq]
          intro hmem
          obtain ⟨_, w, _, hw_eq⟩ := hSW hmem
          exact w.property (hw_eq.symm ▸ hz)
        subset_spectrum := by rw [T_n.spectrum_toPMap_top]
        isCompact := _root_.spectrum.isCompact T_n
        isClosed_sdiff := by rw [T_n.spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
        windingNumber_eq_one := fun z hz ↦ by
          rw [hTn_eq] at hz
          obtain ⟨_, w, hw, hw_eq⟩ := hSW hz
          exact hw_eq ▸ hw
        windingNumber_eq_zero := fun s hs ↦ by
          rw [T_n.spectrum_toPMap_top, Set.sdiff_self] at hs
          exact hs.elim }
      have hres_n : ∀ s ∈ Ccyc.trace, ‖_root_.resolvent T_n s‖ ≤ 2 * MR' := fun s hs ↦ by
        have hsRS := (T_n.mem_resolventSet_toPMap_top_iff s).mp
          (TauCeti.Contour.Cycle.isIn_iff.mp hCS.isIn_resolventSet hs)
        have hsRT := (T.mem_resolventSet_toPMap_top_iff s).mp
          (TauCeti.Contour.Cycle.isIn_iff.mp hC.isIn_resolventSet hs)
        have hdiff := _root_.spectrum.resolvent_sub_resolvent hsRS hsRT
        have hRT_le : ‖_root_.resolvent T s‖ ≤ MR' := (hMR s hs).trans (le_max_left _ _)
        have hprod_le : ‖_root_.resolvent T_n s * (T_n - T) * _root_.resolvent T s‖ ≤
            ‖_root_.resolvent T_n s‖ * ‖T_n - T‖ * ‖_root_.resolvent T s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        have h1 : ‖_root_.resolvent T_n s‖ - ‖_root_.resolvent T s‖ ≤
            ‖_root_.resolvent T_n s‖ * ‖T_n - T‖ * ‖_root_.resolvent T s‖ :=
          (norm_sub_norm_le _ _).trans (hdiff ▸ hprod_le)
        have hball' : ‖T_n - T‖ < (2 * MR')⁻¹ := by simpa only [hTn_eq] using hSball
        have hst : ‖T_n - T‖ * ‖_root_.resolvent T s‖ ≤ 1 / 2 :=
          (mul_le_mul hball'.le hRT_le (norm_nonneg _) (by positivity)).trans_eq
            (by field_simp [hMR'_pos.ne'])
        have h2 : ‖_root_.resolvent T_n s‖ * ‖T_n - T‖ * ‖_root_.resolvent T s‖ ≤
            (1 / 2) * ‖_root_.resolvent T_n s‖ := by
          rw [mul_assoc, mul_comm (1 / 2)]
          exact mul_le_mul_of_nonneg_left hst (norm_nonneg _)
        linarith
      let φ_n : ℂ → ℂ := fun z ↦ (Complex.Gamma ((n : ℂ) * z))⁻¹
      have hφ_diff : DifferentiableOn ℂ φ_n U :=
        (Complex.differentiable_one_div_Gamma.comp
          (differentiable_const (n : ℂ) |>.mul differentiable_id)).differentiableOn
      have hpt : ∀ s ∈ Ccyc.trace,
          ‖φ_n s‖ * ‖_root_.resolvent T_n s‖ ≤
            (2 * MR' * C₀) * R ^ n / ((n / K).factorial : ℝ) := fun s hs ↦ by
        have hsre := hs_re_gt s hs
        have hsim := hs_im_le s hs
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hw_re_ge : (n : ℝ) * (δ / 2) ≤ ((n : ℂ) * s).re := by
          simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left hsre.le hn_pos.le
        have hdivK_le : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
          have hmul : ((n / K : ℕ) : ℝ) * (K : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self n K
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < K)).mpr hmul
        have hn_divK4 : 4 ≤ n / K := by
          exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by simpa [mul_comm] using hnK4)
        have hfloor_ge : (n / K : ℕ) ≤ Nat.floor (((n : ℂ) * s).re - 1 / 4) := by
          refine Nat.le_floor ?_
          have h1 : (1 : ℝ) ≤ ((n / K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / K)
          have h2 : ((n / K : ℕ) : ℝ) * 2 ≤ (n : ℝ) * (δ / 2) := by
            calc ((n / K : ℕ) : ℝ) * 2 ≤ ((n : ℝ) / (K : ℝ)) * ((K : ℝ) * (δ / 2)) := by
                  gcongr
              _ = (n : ℝ) * (δ / 2) := by
                  have hKne : (K : ℝ) ≠ 0 := by positivity
                  field_simp [hKne]
          linarith
        have hqtr : (1 / 4 : ℝ) ≤ ((n : ℂ) * s).re := by
          have h1 : (1 : ℝ) ≤ ((n / K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / K)
          have h2 : ((n / K : ℕ) : ℝ) * 2 ≤ (n : ℝ) * (δ / 2) := by
            calc ((n / K : ℕ) : ℝ) * 2 ≤ ((n : ℝ) / (K : ℝ)) * ((K : ℝ) * (δ / 2)) := by
                  gcongr
              _ = (n : ℝ) * (δ / 2) := by
                  have hKne : (K : ℝ) ≠ 0 := by positivity
                  field_simp [hKne]
          linarith
        have hanti : (4 : ℝ) ^ Nat.floor (((n : ℂ) * s).re - 1 / 4) /
              ((Nat.floor (((n : ℂ) * s).re - 1 / 4)).factorial : ℝ) ≤
            (4 : ℝ) ^ (n / K) / ((n / K).factorial : ℝ) :=
          four_pow_div_factorial_anti (by omega) hfloor_ge
        have hpow4 : (4 : ℝ) ^ (n / K) ≤ (4 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n K)
        have him_eq : |((n : ℂ) * s).im| = (n : ℝ) * |s.im| := by
          simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
            abs_mul, abs_of_pos hn_pos]
        have hexp_le : Real.exp (Real.pi * |((n : ℂ) * s).im|) ≤
            (Real.exp (Real.pi * R_C)) ^ n := by
          rw [him_eq, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          calc Real.pi * ((n : ℝ) * |s.im|) = (n : ℝ) * (Real.pi * |s.im|) := by ring
            _ ≤ (n : ℝ) * (Real.pi * R_C) := by gcongr
        have hphi_le : ‖φ_n s‖ ≤ C₀ * R ^ n / ((n / K).factorial : ℝ) := by
          dsimp only [φ_n]
          calc ‖(Complex.Gamma ((n : ℂ) * s))⁻¹‖
              ≤ C₀ * Real.exp (Real.pi * |((n : ℂ) * s).im|) *
                  ((4 : ℝ) ^ Nat.floor (((n : ℂ) * s).re - 1 / 4) /
                    ((Nat.floor (((n : ℂ) * s).re - 1 / 4)).factorial : ℝ)) :=
                hstrip _ hqtr
            _ ≤ C₀ * (Real.exp (Real.pi * R_C)) ^ n *
                  ((4 : ℝ) ^ (n / K) / ((n / K).factorial : ℝ)) := by
                gcongr
            _ ≤ C₀ * (Real.exp (Real.pi * R_C)) ^ n * ((4 : ℝ) ^ n / ((n / K).factorial : ℝ)) := by
                gcongr
            _ = C₀ * ((Real.exp (Real.pi * R_C) * 4) ^ n) / ((n / K).factorial : ℝ) := by
                rw [mul_pow]; ring
            _ ≤ C₀ * R ^ n / ((n / K).factorial : ℝ) := by
                gcongr
                exact le_max_left _ _
        calc ‖φ_n s‖ * ‖_root_.resolvent T_n s‖
            ≤ (C₀ * R ^ n / ((n / K).factorial : ℝ)) * (2 * MR') :=
              mul_le_mul hphi_le (hres_n s hs) (norm_nonneg _) (by positivity)
          _ = (2 * MR' * C₀) * R ^ n / ((n / K).factorial : ℝ) := by ring
      have hholo_bd := ContinuousLinearMap.norm_holoCalc_le_of_isSpectralCycle hU hφ_diff hCS hCU
        hnull hpt
      have hholo_bd' : ‖ContinuousLinearMap.holoCalc U φ_n T_n‖ ≤
          Lcyc * ((2 * MR' * C₀) * R ^ n / ((n / K).factorial : ℝ)) := hholo_bd
      rw [invGamma_nsmul_add_eq_holoCalc hU hn1 hspecS, ← Matrix.l2_opNorm_toEuclideanCLM,
        PaperLib.Matrix.toEuclideanCLM_holoCalc]
      change ‖ContinuousLinearMap.holoCalc U φ_n T_n‖ ≤ C * R ^ n / ((n / K).factorial : ℝ)
      have hle_tail : Lcyc * ((2 * MR' * C₀) * R ^ n / ((n / K).factorial : ℝ)) ≤
          C * R ^ n / ((n / K).factorial : ℝ) := by
        calc Lcyc * ((2 * MR' * C₀) * R ^ n / ((n / K).factorial : ℝ))
            = (Lcyc * (2 * MR' * C₀)) * R ^ n / ((n / K).factorial : ℝ) := by ring
          _ ≤ C_tail * R ^ n / ((n / K).factorial : ℝ) := by
              gcongr
              exact le_max_left _ _
          _ ≤ C * R ^ n / ((n / K).factorial : ℝ) := by
              gcongr
              exact le_max_left _ _
      exact hholo_bd'.trans hle_tail

private lemma l2_opNorm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp

/-- Polynomial-factorial upper bound for ascending matrix Pochhammer symbols:
$\|(C)_n\|_{2 \to 2} \le n! (n + K)^K$ for a natural constant $K$ depending only on $C$. -/
theorem l2_opNorm_pochhammer_le (C : Matrix ι ι ℂ) :
    ∃ K : ℕ, ∀ n : ℕ, ‖Matrix.pochhammer C n‖ ≤ (n.factorial : ℝ) * ((n + K : ℝ) ^ K) := by
  let K : ℕ := Nat.ceil ‖C‖
  have hCK : ‖C‖ ≤ (K : ℝ) := Nat.le_ceil _
  have hprod : ∀ n : ℕ, ‖Matrix.pochhammer C n‖ ≤ ∏ k ∈ Finset.range n, ((K : ℝ) + k) := fun n ↦ by
    induction n with
    | zero =>
      rw [Matrix.pochhammer_zero, Finset.range_zero, Finset.prod_empty]
      exact l2_opNorm_one_le
    | succ n ih =>
      rw [Matrix.pochhammer_succ_right, Finset.prod_range_succ]
      have hmul : ‖Matrix.pochhammer C n * (C + (n : ℂ) • (1 : Matrix ι ι ℂ))‖ ≤
          ‖Matrix.pochhammer C n‖ * ‖C + (n : ℂ) • (1 : Matrix ι ι ℂ)‖ :=
        Matrix.l2_opNorm_mul _ _
      have hnorm : ‖C + (n : ℂ) • (1 : Matrix ι ι ℂ)‖ ≤ (K : ℝ) + n := by
        calc ‖C + (n : ℂ) • (1 : Matrix ι ι ℂ)‖
            ≤ ‖C‖ + ‖(n : ℂ) • (1 : Matrix ι ι ℂ)‖ := norm_add_le _ _
          _ = ‖C‖ + (n : ℝ) * ‖(1 : Matrix ι ι ℂ)‖ := by rw [norm_smul, Complex.norm_natCast]
          _ ≤ (K : ℝ) + (n : ℝ) * 1 := by
              gcongr
              exact l2_opNorm_one_le
          _ = (K : ℝ) + n := by ring
      exact hmul.trans (mul_le_mul ih hnorm (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hfac_split : ∀ n : ℕ, (n + K).factorial =
      n.factorial * ∏ j ∈ Finset.range K, (n + j + 1) := fun n ↦ by
    clear hprod hCK
    induction K with
    | zero => simp
    | succ K' ih' =>
      rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih']
      ring
  refine ⟨K, fun n ↦ ?_⟩
  have h1 : ∏ k ∈ Finset.range n, ((K : ℝ) + k) ≤ ((n + K).factorial : ℝ) := by
    have hle : ∏ k ∈ Finset.range n, ((K : ℝ) + k) ≤
        ∏ k ∈ Finset.range n, ((K + k + 1 : ℕ) : ℝ) :=
      prod_le_prod_nonneg _ (fun _ _ ↦ by positivity) fun k _ ↦ by push_cast; linarith
    have hnat : ∏ k ∈ Finset.range n, (K + k + 1) ≤ (n + K).factorial := by
      have hfac_K : (K + n).factorial = K.factorial * ∏ k ∈ Finset.range n, (K + k + 1) := by
        clear hprod hCK hfac_split hle
        induction n with
        | zero => simp
        | succ n' ih' =>
          rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih']
          ring
      calc ∏ k ∈ Finset.range n, (K + k + 1)
          ≤ K.factorial * ∏ k ∈ Finset.range n, (K + k + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos K)
        _ = (n + K).factorial := by rw [← hfac_K, add_comm]
    exact hle.trans (by exact_mod_cast hnat)
  have h2 : ((n + K).factorial : ℝ) ≤ (n.factorial : ℝ) * ((n + K : ℝ) ^ K) := by
    rw [hfac_split n, Nat.cast_mul, Nat.cast_prod]
    gcongr
    calc ∏ j ∈ Finset.range K, ((n + j + 1 : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range K, ((n + K : ℕ) : ℝ) := by
          refine prod_le_prod_nonneg _ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hjK : j < K := Finset.mem_range.mp hj
          exact_mod_cast (by omega : n + j + 1 ≤ n + K)
      _ = (n + K : ℝ) ^ K := by
          rw [Finset.prod_const, Finset.card_range, Nat.cast_add]
  exact (hprod n).trans (h1.trans h2)

/-- Polynomial-over-factorial upper bound for inverse matrix Pochhammer symbols of a
positive-stable matrix `D`:
$\|(D)_n^{-1}\|_{2 \to 2} \le C (n + 1)^{|\iota| + 1} / n!$ for all `n : ℕ`. -/
theorem l2_opNorm_pochhammer_inv_le {D : Matrix ι ι ℂ} (hD : D.IsPositiveStable) :
    ∃ C > 0, ∀ n : ℕ, ‖(Matrix.pochhammer D n)⁻¹‖ ≤
      C * ((n + 1 : ℝ) ^ (Fintype.card ι + 1)) / (n.factorial : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : Subsingleton (Matrix ι ι ℂ) := inferInstance
    refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    rw [Subsingleton.elim (Matrix.pochhammer D n)⁻¹ 0, norm_zero]
    positivity
  · let L : ℕ → Matrix ι ι ℂ :=
      fun n ↦ ((n - 1).factorial : ℂ) • (Matrix.pochhammer D n)⁻¹ * Matrix.cpow n D
    have hlim : Tendsto L atTop (𝓝 (Matrix.gamma D)) := Matrix.tendsto_gamma_limit hD
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
    let B₀ : ℝ := max (‖Matrix.gamma D‖ + 1)
      (Finset.sup' (Finset.range (N + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        fun n ↦ ‖L n‖)
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hL_bd : ∀ n : ℕ, ‖L n‖ ≤ B₀ := fun n ↦ by
      by_cases hn : n < N + 1
      · exact (Finset.le_sup' (f := fun m ↦ ‖L m‖) (Finset.mem_range.mpr hn)).trans
          (le_max_right _ _)
      · have hdist := hN n (by omega)
        rw [dist_eq_norm] at hdist
        calc ‖L n‖ = ‖(L n - Matrix.gamma D) + Matrix.gamma D‖ := by rw [sub_add_cancel]
          _ ≤ ‖L n - Matrix.gamma D‖ + ‖Matrix.gamma D‖ := norm_add_le _ _
          _ ≤ ‖Matrix.gamma D‖ + 1 := by linarith
          _ ≤ B₀ := le_max_left _ _
    let r : ℕ := Fintype.card ι
    let cD : ℝ := ‖-D‖ * Real.sqrt r
    let M_D : ℝ := ∑ k ∈ Finset.range r, cD ^ k / (k.factorial : ℝ)
    have hM_D_nonneg : 0 ≤ M_D := Finset.sum_nonneg fun _ _ ↦ by positivity
    let C : ℝ := max (B₀ * M_D) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C, hC_pos, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Matrix.pochhammer_zero, inv_one, Nat.cast_zero, zero_add, one_pow, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      exact l2_opNorm_one_le.trans (le_max_right _ _)
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hcpow_eq : Matrix.cpow (n : ℝ) D * Matrix.cpow (n : ℝ) (-D) = 1 := by
        rw [← Matrix.cpow_add_of_commute hn_pos (Commute.neg_right (Commute.refl D)),
          add_neg_cancel, Matrix.cpow_zero_mat hn_pos]
      have hfact_ne : ((n - 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hinv_eq : (Matrix.pochhammer D n)⁻¹ =
          ((((n - 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) • (L n * Matrix.cpow (n : ℝ) (-D)) := by
        dsimp only [L]
        rw [Matrix.mul_assoc, hcpow_eq, Matrix.mul_one, smul_smul]
        have hcoe : ((((n - 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((n - 1).factorial : ℂ) = 1 := by
          rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hfact_ne]
        rw [hcoe, one_smul]
      have hcp_le : ‖Matrix.cpow (n : ℝ) (-D)‖ ≤ M_D * (n : ℝ) ^ r := by
        have hcp := Matrix.l2_opNorm_cpow_le_of_one_le (-D) hn1_real
        have hupp : (-D).spectralUpperRe ≤ 0 := by
          rw [Matrix.spectralUpperRe_neg, neg_nonpos]
          exact ((Matrix.isPositiveStable_iff_spectralLowerRe_pos D).mp hD).le
        have hrpow : (n : ℝ) ^ (-D).spectralUpperRe ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn1_real hupp
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
          (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
        have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1_real
        have hsum_le : ∑ k ∈ Finset.range r, (cD * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ) ≤
            M_D * (n : ℝ) ^ r := by
          calc ∑ k ∈ Finset.range r, (cD * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ)
              ≤ ∑ k ∈ Finset.range r, (cD * (n : ℝ)) ^ k / (k.factorial : ℝ) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                gcongr
            _ = ∑ k ∈ Finset.range r, (cD ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ k := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [mul_pow]; ring
            _ ≤ ∑ k ∈ Finset.range r, (cD ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ r :=
                Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hn1_real (Finset.mem_range.mp hk).le) (by positivity)
            _ = M_D * (n : ℝ) ^ r := (Finset.sum_mul _ _ _).symm
        calc ‖Matrix.cpow (n : ℝ) (-D)‖
            ≤ (n : ℝ) ^ (-D).spectralUpperRe *
                ∑ k ∈ Finset.range r, (cD * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ) := hcp
          _ ≤ 1 * (M_D * (n : ℝ) ^ r) :=
              mul_le_mul hrpow hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one
          _ = M_D * (n : ℝ) ^ r := one_mul _
      have hfac_n : (((n - 1).factorial : ℝ))⁻¹ = (n : ℝ) / (n.factorial : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
        have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm0, hm1]
      calc ‖(Matrix.pochhammer D n)⁻¹‖
          = ((n - 1).factorial : ℝ)⁻¹ * ‖L n * Matrix.cpow (n : ℝ) (-D)‖ := by
            rw [hinv_eq, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        _ ≤ ((n - 1).factorial : ℝ)⁻¹ * (‖L n‖ * ‖Matrix.cpow (n : ℝ) (-D)‖) := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
        _ ≤ ((n : ℝ) / (n.factorial : ℝ)) * (B₀ * (M_D * (n : ℝ) ^ r)) := by
            rw [hfac_n]
            gcongr
            exact hL_bd n
        _ = (B₀ * M_D) * ((n : ℝ) ^ (r + 1)) / (n.factorial : ℝ) := by
            rw [pow_succ]; ring
        _ ≤ C * ((n + 1 : ℝ) ^ (r + 1)) / (n.factorial : ℝ) := by
            gcongr
            · exact le_max_left _ _
            · linarith

end MatrixNormBounds

/-! ### 3. Theorem 3.1(1): Absolute Convergence and Entire Analyticity for `p ≤ q + 1` -/

section ConvergenceMain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ']
    linarith

private lemma nat_add_const_le_const_mul_two_pow (K n : ℕ) :
    ((n + K : ℕ) : ℝ) ≤ ((K + 1 : ℝ)) * (2 : ℝ) ^ n := by
  have h1 : (n : ℝ) + (K : ℝ) ≤ ((K : ℝ) + 1) * ((n : ℝ) + 1) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  push_cast
  calc (n : ℝ) + (K : ℝ) ≤ ((K : ℝ) + 1) * ((n : ℝ) + 1) := h1
    _ ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ n := by
        gcongr
        exact nat_add_one_le_two_pow n

private lemma pow_factorial_le_of_le {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    ((n.factorial : ℝ) ^ a) / ((n.factorial : ℝ) ^ b) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (div_le_one (pow_pos (by positivity) b)).mpr (pow_le_pow_right₀ h1 hab)

/-- **Theorem 3.1(1) (absolute convergence)**: if `A` and each `D j` are positive stable and
`p ≤ q + 1`, then the series defining ${}_pR_q(A, B; z)$ is absolutely norm-summable for every
`z : ℂ`. -/
theorem summable_norm_pRqTerm_of_le {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 1) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ := by
  obtain ⟨C_G, hC_G, R_G, hR_G, K_G, hK_G, hgam⟩ := l2_opNorm_invGamma_add_nsmul_le hA B
  choose K_C hKC using fun i : Fin p ↦ l2_opNorm_pochhammer_le (C i)
  choose C_D hC_D_pos hCD using fun j : Fin q ↦ l2_opNorm_pochhammer_inv_le (hD j)
  let M_C : ℝ := ∏ i : Fin p, ((K_C i : ℝ) + 1) ^ K_C i
  let R_C : ℝ := ∏ i : Fin p, (2 : ℝ) ^ K_C i
  let M_D : ℝ := ∏ j : Fin q, C_D j
  let R_D : ℝ := ((2 : ℝ) ^ (Fintype.card ι + 1)) ^ q
  let C_tot : ℝ := C_G * M_C * M_D
  let R_tot : ℝ := ‖z‖ * R_G * R_C * R_D
  have hmaj : Summable fun n : ℕ ↦ C_tot * R_tot ^ n / ((n / K_G).factorial : ℝ) := by
    have heq : (fun n : ℕ ↦ C_tot * R_tot ^ n / ((n / K_G).factorial : ℝ)) =
        fun n : ℕ ↦ C_tot * (R_tot ^ n / ((n / K_G).factorial : ℝ)) := by
      ext n; ring
    rw [heq]
    exact (summable_pow_div_floor_div_factorial hK_G R_tot).mul_left C_tot
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hnum : ‖orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n)‖ ≤
      M_C * R_C ^ n * (n.factorial : ℝ) ^ p := by
    have h1 := l2_opNorm_orderedMatProd_le (fun i : Fin p ↦ Matrix.pochhammer (C i) n)
    have h2 : ∏ i : Fin p, ‖Matrix.pochhammer (C i) n‖ ≤
        ∏ i : Fin p, (n.factorial : ℝ) * (((K_C i : ℝ) + 1) ^ K_C i * ((2 : ℝ) ^ K_C i) ^ n) := by
      refine prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have hi1 := hKC i n
      have hi2 : ((n + K_C i : ℝ) ^ K_C i) ≤
          ((K_C i : ℝ) + 1) ^ K_C i * ((2 : ℝ) ^ K_C i) ^ n := by
        have hbase : (n + K_C i : ℝ) ≤ (K_C i + 1 : ℝ) * (2 : ℝ) ^ n := by
          simpa [Nat.cast_add] using nat_add_const_le_const_mul_two_pow (K_C i) n
        calc (n + K_C i : ℝ) ^ K_C i
            ≤ ((K_C i + 1 : ℝ) * (2 : ℝ) ^ n) ^ K_C i :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = ((K_C i : ℝ) + 1) ^ K_C i * ((2 : ℝ) ^ K_C i) ^ n := by
              rw [mul_pow, ← pow_mul, mul_comm n (K_C i), pow_mul]
      exact hi1.trans (mul_le_mul_of_nonneg_left hi2 (Nat.cast_nonneg _))
    have h3 : (∏ i : Fin p, (n.factorial : ℝ) *
          (((K_C i : ℝ) + 1) ^ K_C i * ((2 : ℝ) ^ K_C i) ^ n)) =
        M_C * R_C ^ n * (n.factorial : ℝ) ^ p := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow, M_C, R_C]
      ring
    exact h1.trans (h2.trans_eq h3)
  have hden : ‖orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)‖ ≤
      M_D * R_D ^ n / (n.factorial : ℝ) ^ q := by
    have h1 := l2_opNorm_orderedMatProd_le (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)
    have h2 : ∏ j : Fin q, ‖(Matrix.pochhammer (D j) n)⁻¹‖ ≤
        ∏ j : Fin q, (C_D j * ((2 : ℝ) ^ (Fintype.card ι + 1)) ^ n / (n.factorial : ℝ)) := by
      refine prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      have hj1 := hCD j n
      have hj2 : (n + 1 : ℝ) ^ (Fintype.card ι + 1) ≤
          ((2 : ℝ) ^ (Fintype.card ι + 1)) ^ n := by
        have hbase := nat_add_one_le_two_pow n
        calc (n + 1 : ℝ) ^ (Fintype.card ι + 1)
            ≤ ((2 : ℝ) ^ n) ^ (Fintype.card ι + 1) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = ((2 : ℝ) ^ (Fintype.card ι + 1)) ^ n := by
              rw [← pow_mul, mul_comm n, pow_mul]
      exact hj1.trans (by gcongr; exact (hC_D_pos j).le)
    have h3 : (∏ j : Fin q, (C_D j * ((2 : ℝ) ^ (Fintype.card ι + 1)) ^ n / (n.factorial : ℝ))) =
        M_D * R_D ^ n / (n.factorial : ℝ) ^ q := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [M_D, R_D]
      rw [← pow_mul, mul_comm n q, pow_mul]
    exact h1.trans (h2.trans_eq h3)
  have hcoeff : ‖pRqCoeff A B C D n‖ ≤
      (C_G * R_G ^ n / ((n / K_G).factorial : ℝ)) *
        (M_C * R_C ^ n * (n.factorial : ℝ) ^ p) *
        (M_D * R_D ^ n / (n.factorial : ℝ) ^ q) := by
    rw [pRqCoeff_def]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hgam n) hnum (norm_nonneg _) (by positivity))) hden (norm_nonneg _)
      (by positivity)
  have hterm : ‖pRqTerm A B C D z n‖ = (‖z‖ ^ n / (n.factorial : ℝ)) * ‖pRqCoeff A B C D n‖ := by
    rw [pRqTerm_def, norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  have hfac_cancel : (n.factorial : ℝ) ^ p / ((n.factorial : ℝ) * (n.factorial : ℝ) ^ q) ≤ 1 := by
    rw [← pow_succ']
    exact pow_factorial_le_of_le hpq n
  rw [hterm]
  calc (‖z‖ ^ n / (n.factorial : ℝ)) * ‖pRqCoeff A B C D n‖
      ≤ (‖z‖ ^ n / (n.factorial : ℝ)) * ((C_G * R_G ^ n / ((n / K_G).factorial : ℝ)) *
          (M_C * R_C ^ n * (n.factorial : ℝ) ^ p) *
          (M_D * R_D ^ n / (n.factorial : ℝ) ^ q)) := by
        gcongr
    _ = (C_tot * R_tot ^ n / ((n / K_G).factorial : ℝ)) *
          ((n.factorial : ℝ) ^ p / ((n.factorial : ℝ) * (n.factorial : ℝ) ^ q)) := by
        dsimp only [C_tot, R_tot]
        rw [mul_pow, mul_pow, mul_pow]
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfn]
    _ ≤ (C_tot * R_tot ^ n / ((n / K_G).factorial : ℝ)) * 1 := by
        have hM_C : 0 ≤ M_C := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hR_C : 0 ≤ R_C := Finset.prod_nonneg fun _ _ ↦ by positivity
        have hM_D : 0 ≤ M_D := Finset.prod_nonneg fun _ _ ↦ (hC_D_pos _).le
        have hR_D : 0 ≤ R_D := by positivity
        have hC_tot : 0 ≤ C_tot := by positivity
        have hR_tot : 0 ≤ R_tot := by positivity
        gcongr
    _ = C_tot * R_tot ^ n / ((n / K_G).factorial : ℝ) := mul_one _

/-- Unconditional summability of `pRqTerm A B C D z` when `A` and each `D j` are positive stable
and `p ≤ q + 1`. -/
theorem summable_pRqTerm_of_le {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 1) (z : ℂ) :
    Summable (pRqTerm A B C D z) :=
  (summable_norm_pRqTerm_of_le hA hD hpq z).of_norm

/-- Unconditional `HasSum` for `pRq A B C D z` when `A` and each `D j` are positive stable and
`p ≤ q + 1`. -/
theorem hasSum_pRq_of_le {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 1) (z : ℂ) :
    HasSum (pRqTerm A B C D z) (pRq A B C D z) := by
  rw [pRq_def]
  exact (summable_pRqTerm_of_le hA hD hpq z).hasSum

/-- **Entire analyticity** of $z \mapsto {}_pR_q(A, B; z)$ when $p \le q + 1$ and $A, D_j$ are
positive stable. -/
theorem differentiable_pRq_of_le {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 1) :
    Differentiable ℂ (pRq A B C D) := fun z ↦ by
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  exact (hasDerivAt_pRq_of_summable (fun w _ ↦ summable_norm_pRqTerm_of_le hA hD hpq w)
    hz).differentiableAt

/-- **Theorem 3.1(1)** (`arXiv:2210.12354`, Section 3, L134–L137): under the paper's positive
stability hypotheses on `A, B, C_i, D_j` and $p \le q + 1$, ${}_pR_q(A, B; z)$ converges
absolutely for every finite $z \in \mathbb{C}$. -/
theorem theorem_3_1_1 {p q : ℕ} {A B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hA : A.IsPositiveStable) (_hB : B.IsPositiveStable)
    (_hC : ∀ i, (C i).IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 1) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖pRqTerm A B C D z n‖ :=
  summable_norm_pRqTerm_of_le hA hD hpq z

/-- Convergence on the open unit disk `‖z‖ < 1` when `A = 1`, `B` and each `D j` are positive
stable, and `p ≤ q + 2` (covers classical hypergeometric convergence on the unit disk used in
Theorem 5.1). -/
theorem summable_norm_pRqTerm_one_of_le {p q : ℕ} {B : Matrix ι ι ℂ} {C : Fin p → Matrix ι ι ℂ}
    {D : Fin q → Matrix ι ι ℂ} (hB : B.IsPositiveStable) (hD : ∀ j, (D j).IsPositiveStable)
    (hpq : p ≤ q + 2) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖pRqTerm 1 B C D z n‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
    cases n with
    | zero => simp at hn
    | succ m => simp [pRqTerm_zero_z_succ]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    choose K_C hKC using fun i : Fin p ↦ l2_opNorm_pochhammer_le (C i)
    choose C_D hC_D_pos hCD using fun j : Fin q ↦ l2_opNorm_pochhammer_inv_le (hD j)
    obtain ⟨C_B, hC_B_pos, hCB⟩ := l2_opNorm_pochhammer_inv_le hB
    let r : ℝ := (‖z‖ + 1) / 2
    have hzr : ‖z‖ < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr0 : 0 < r := hz_pos.trans hzr
    let q₀ : ℝ := ‖z‖ / r
    have hq₀0 : 0 ≤ q₀ := div_nonneg (norm_nonneg _) hr0.le
    have hq₀1 : q₀ < 1 := (div_lt_one hr0).mpr hzr
    let M_C : ℝ := ∏ i : Fin p, ((K_C i : ℝ) + 1) ^ K_C i
    let K_sum : ℕ := (∑ i : Fin p, K_C i) + q * (Fintype.card ι + 1) + (Fintype.card ι + 1)
    let M_tot : ℝ := ‖Matrix.invGamma B‖ * C_B * M_C * ∏ j : Fin q, C_D j
    have hpoly : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ K_sum) * q₀ ^ n) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K_sum * q₀ ^ n) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one K_sum hq₀0 hq₀1
      have hshift : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ K_sum * q₀ ^ (n + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          hgeom.comp (tendsto_add_atTop_nat 1)
      have hdiv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ K_sum * q₀ ^ (n + 1)) / q₀)
          atTop (𝓝 (0 / q₀)) := hshift.div_const q₀
      rw [zero_div] at hdiv
      refine hdiv.congr fun n ↦ ?_
      have hq₀_ne : q₀ ≠ 0 := div_ne_zero hz_pos.ne' hr0.ne'
      rw [pow_succ]
      field_simp [hq₀_ne]
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hpoly).2 1 zero_lt_one)
    let C₀ : ℝ := max 1 (Finset.sup' (Finset.range (N + 1))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      fun n ↦ (n + 1 : ℝ) ^ K_sum * q₀ ^ n)
    have hpoly_bd : ∀ n : ℕ, (n + 1 : ℝ) ^ K_sum * q₀ ^ n ≤ C₀ := fun n ↦ by
      by_cases hn : n < N + 1
      · exact (Finset.le_sup' (s := Finset.range (N + 1))
          (f := fun m : ℕ ↦ ((m : ℝ) + 1) ^ K_sum * q₀ ^ m)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · exact (hN n (by omega)).le.trans (le_max_left _ _)
    have hgeom_sum : Summable fun n : ℕ ↦ (M_tot * C₀) * r ^ n :=
      (summable_geometric_of_lt_one hr0.le hr1).mul_left (M_tot * C₀)
    refine hgeom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hgam1 : Matrix.invGamma (n • (1 : Matrix ι ι ℂ) + B) =
        Matrix.invGamma B * (Matrix.pochhammer B n)⁻¹ := by
      have hid := Matrix.invGamma_eq_mul_pochhammer B n
      have hunit : IsUnit (Matrix.pochhammer B n).det := hB.pochhammer_isUnit_det n
      have hadd : n • (1 : Matrix ι ι ℂ) + B = B + (n : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, add_comm]
      rw [hadd]
      calc Matrix.invGamma (B + (n : ℂ) • 1)
          = (Matrix.invGamma (B + (n : ℂ) • 1) * Matrix.pochhammer B n) *
              (Matrix.pochhammer B n)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
        _ = Matrix.invGamma B * (Matrix.pochhammer B n)⁻¹ := by rw [← hid]
    have hgam_bd : ‖Matrix.invGamma (n • (1 : Matrix ι ι ℂ) + B)‖ ≤
        ‖Matrix.invGamma B‖ * C_B * (n + 1 : ℝ) ^ (Fintype.card ι + 1) / (n.factorial : ℝ) := by
      rw [hgam1]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      calc ‖Matrix.invGamma B‖ * ‖(Matrix.pochhammer B n)⁻¹‖
          ≤ ‖Matrix.invGamma B‖ *
              (C_B * (n + 1 : ℝ) ^ (Fintype.card ι + 1) / (n.factorial : ℝ)) := by
            gcongr
            exact hCB n
        _ = ‖Matrix.invGamma B‖ * C_B * (n + 1 : ℝ) ^ (Fintype.card ι + 1) / (n.factorial : ℝ) := by
            ring
    have hnum : ‖orderedMatProd (fun i : Fin p ↦ Matrix.pochhammer (C i) n)‖ ≤
        M_C * (n + 1 : ℝ) ^ (∑ i : Fin p, K_C i) * (n.factorial : ℝ) ^ p := by
      have h1 := l2_opNorm_orderedMatProd_le (fun i : Fin p ↦ Matrix.pochhammer (C i) n)
      have h2 : ∏ i : Fin p, ‖Matrix.pochhammer (C i) n‖ ≤
          ∏ i : Fin p, (n.factorial : ℝ) * (((K_C i : ℝ) + 1) ^ K_C i * (n + 1 : ℝ) ^ K_C i) := by
        refine prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        have hi := hKC i n
        have hi2 : (n + K_C i : ℝ) ^ K_C i ≤
            ((K_C i : ℝ) + 1) ^ K_C i * (n + 1 : ℝ) ^ K_C i := by
          have hb : (n + K_C i : ℝ) ≤ ((K_C i : ℝ) + 1) * (n + 1 : ℝ) := by
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have hk0 : (0 : ℝ) ≤ K_C i := Nat.cast_nonneg _
            nlinarith
          calc (n + K_C i : ℝ) ^ K_C i
              ≤ (((K_C i : ℝ) + 1) * (n + 1 : ℝ)) ^ K_C i :=
                pow_le_pow_left₀ (by positivity) hb _
            _ = ((K_C i : ℝ) + 1) ^ K_C i * (n + 1 : ℝ) ^ K_C i := mul_pow _ _ _
        exact hi.trans (mul_le_mul_of_nonneg_left hi2 (Nat.cast_nonneg _))
      have h3 : (∏ i : Fin p, (n.factorial : ℝ) *
            (((K_C i : ℝ) + 1) ^ K_C i * (n + 1 : ℝ) ^ K_C i)) =
          M_C * (n + 1 : ℝ) ^ (∑ i : Fin p, K_C i) * (n.factorial : ℝ) ^ p := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, M_C]
        ring
      exact h1.trans (h2.trans_eq h3)
    have hden : ‖orderedMatProd (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)‖ ≤
        (∏ j : Fin q, C_D j) * (n + 1 : ℝ) ^ (q * (Fintype.card ι + 1)) /
          (n.factorial : ℝ) ^ q := by
      have h1 := l2_opNorm_orderedMatProd_le (fun j : Fin q ↦ (Matrix.pochhammer (D j) n)⁻¹)
      have h2 : ∏ j : Fin q, ‖(Matrix.pochhammer (D j) n)⁻¹‖ ≤
          ∏ j : Fin q, (C_D j * (n + 1 : ℝ) ^ (Fintype.card ι + 1) / (n.factorial : ℝ)) :=
        prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hCD j n
      have h3 : (∏ j : Fin q, (C_D j * (n + 1 : ℝ) ^ (Fintype.card ι + 1) / (n.factorial : ℝ))) =
          (∏ j : Fin q, C_D j) * (n + 1 : ℝ) ^ (q * (Fintype.card ι + 1)) /
            (n.factorial : ℝ) ^ q := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
          mul_comm (Fintype.card ι + 1) q]
      exact h1.trans (h2.trans_eq h3)
    have hcoeff : ‖pRqCoeff (1 : Matrix ι ι ℂ) B C D n‖ ≤
        (‖Matrix.invGamma B‖ * C_B * (n + 1 : ℝ) ^ (Fintype.card ι + 1) / (n.factorial : ℝ)) *
          (M_C * (n + 1 : ℝ) ^ (∑ i : Fin p, K_C i) * (n.factorial : ℝ) ^ p) *
          ((∏ j : Fin q, C_D j) * (n + 1 : ℝ) ^ (q * (Fintype.card ι + 1)) /
            (n.factorial : ℝ) ^ q) := by
      rw [pRqCoeff_def]
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hgam_bd hnum (norm_nonneg _) (by positivity))) hden (norm_nonneg _)
        (by positivity)
    have hfac_cancel : (n.factorial : ℝ) ^ p / ((n.factorial : ℝ) ^ (q + 2)) ≤ 1 :=
      pow_factorial_le_of_le hpq n
    have hterm : ‖pRqTerm 1 B C D z n‖ = (‖z‖ ^ n / (n.factorial : ℝ)) *
        ‖pRqCoeff (1 : Matrix ι ι ℂ) B C D n‖ := by
      rw [pRqTerm_def, norm_smul, norm_div, norm_pow, Complex.norm_natCast]
    have hz_split : ‖z‖ ^ n = q₀ ^ n * r ^ n := by
      dsimp only [q₀]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr0.ne')]
    rw [hterm]
    calc (‖z‖ ^ n / (n.factorial : ℝ)) * ‖pRqCoeff (1 : Matrix ι ι ℂ) B C D n‖
        ≤ (‖z‖ ^ n / (n.factorial : ℝ)) *
            ((‖Matrix.invGamma B‖ * C_B * (n + 1 : ℝ) ^ (Fintype.card ι + 1) /
                (n.factorial : ℝ)) *
              (M_C * (n + 1 : ℝ) ^ (∑ i : Fin p, K_C i) * (n.factorial : ℝ) ^ p) *
              ((∏ j : Fin q, C_D j) * (n + 1 : ℝ) ^ (q * (Fintype.card ι + 1)) /
                (n.factorial : ℝ) ^ q)) := by
          gcongr
      _ = M_tot * ((n + 1 : ℝ) ^ K_sum * q₀ ^ n) * r ^ n *
            ((n.factorial : ℝ) ^ p / (n.factorial : ℝ) ^ (q + 2)) := by
          rw [hz_split]
          dsimp only [M_tot, K_sum]
          rw [pow_add, pow_add, show q + 2 = 1 + 1 + q by omega, pow_add, pow_add, pow_one]
          have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [hfn]
          ring
      _ ≤ M_tot * C₀ * r ^ n * 1 := by
          have hM_tot : 0 ≤ M_tot := by
            dsimp only [M_tot]
            exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hC_B_pos.le)
              (Finset.prod_nonneg fun _ _ ↦ by positivity))
              (Finset.prod_nonneg fun j _ ↦ (hC_D_pos j).le)
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpoly_bd n) hM_tot) (by positivity))
            hfac_cancel (by positivity) (by positivity)
      _ = (M_tot * C₀) * r ^ n := by ring

end ConvergenceMain

end Papers.arxiv_2210_12354
