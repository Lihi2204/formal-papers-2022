module

public import Papers.arxiv_2205_12200.HkAlphaCutoffs

import PaperLib.Analysis.Interpolation.Reiteration
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Dual Moment Trace Bounds and Hardy Bounds for `H^k_α(I)` Interpolation

Dual biorthogonal moment polynomials on `[0, 1]`, Taylor and integration-by-parts boundary trace
estimates for Peetre `K`-method decompositions, and multiplicative Haar Hardy bounds on `(0, 1)`
supporting `(L²(I), H^5_α(I))_{k/5, 2} ≃L[ℝ] H^k_α(I)`.

## Main declarations

* `dualPolyBound`: uniform upper bound for the dual biorthogonal moment polynomials and their
  vanishing-endpoint antiderivatives.
* `abs_trace_from_decomp`, `abs_trace_from_decomp_one`, `abs_coupled_trace_two_from_decomp`:
  `h^(j + 1/2)` weighted boundary trace bounds on `u = r₀ + g` at scale `h ∈ (0, 1/3]`.
* `rpow_neg_half_mul_setIntegral_l2Space_le`: Cauchy–Schwarz bound for `h^(-1/2) ∫_s |f|`.
* `eLpNorm_hardy_Ioo_le`, `eLpNorm_hardy_Ioo_reflect_le`: multiplicative Haar `L²` Hardy
  estimates at `h = (1/3) t^(1/5)`.

Every declaration in this module uses only standard Lean axioms.

## Source correspondence

* Section 2.2 (`main.tex` L364–370): boundary trace and Hardy
  estimates supporting real interpolation between `L²(I)` and `H^5_α(I)`.

## Formalization Notes

None in this module.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff

namespace Papers.arxiv_2205_12200

/-! ### 1. Biorthogonal Dual Moment Polynomials and Antiderivatives -/

private def dualPoly (j : Fin 3) (y : ℝ) : ℝ :=
  if j = 0 then 25 - 300 * y + 1050 * y ^ 2 - 1400 * y ^ 3 + 630 * y ^ 4
  else if j = 1 then -300 + 4800 * y - 18900 * y ^ 2 + 26880 * y ^ 3 - 12600 * y ^ 4
  else 2100 - 37800 * y + 158760 * y ^ 2 - 235200 * y ^ 3 + 113400 * y ^ 4

private def dualAntideriv11 (y : ℝ) : ℝ :=
  -300 * y + 2400 * y ^ 2 - 6300 * y ^ 3 + 6720 * y ^ 4 - 2520 * y ^ 5
private def dualAntideriv21 (y : ℝ) : ℝ :=
  2100 * y - 18900 * y ^ 2 + 52920 * y ^ 3 - 58800 * y ^ 4 + 22680 * y ^ 5
private def dualAntideriv22 (y : ℝ) : ℝ :=
  1050 * y ^ 2 - 6300 * y ^ 3 + 13230 * y ^ 4 - 11760 * y ^ 5 + 3780 * y ^ 6

private lemma dualPoly_zero_eq :
    dualPoly 0 = fun y ↦ 25 - 300 * y + 1050 * y ^ 2 - 1400 * y ^ 3 + 630 * y ^ 4 := by
  ext y; simp [dualPoly]
private lemma dualPoly_one_eq :
    dualPoly 1 = fun y ↦ -300 + 4800 * y - 18900 * y ^ 2 + 26880 * y ^ 3 - 12600 * y ^ 4 := by
  ext y; simp [dualPoly]
private lemma dualPoly_two_eq :
    dualPoly 2 = fun y ↦ 2100 - 37800 * y + 158760 * y ^ 2 - 235200 * y ^ 3 + 113400 * y ^ 4 := by
  ext y; simp [dualPoly]

private lemma contDiff_dualPoly (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (dualPoly j) := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [dualPoly_zero_eq]; fun_prop
  · rw [dualPoly_one_eq]; fun_prop
  · rw [dualPoly_two_eq]; fun_prop
private lemma contDiff_dualAntideriv11 : ContDiff ℝ (⊤ : ℕ∞) dualAntideriv11 := by
  unfold dualAntideriv11; fun_prop
private lemma contDiff_dualAntideriv21 : ContDiff ℝ (⊤ : ℕ∞) dualAntideriv21 := by
  unfold dualAntideriv21; fun_prop
private lemma contDiff_dualAntideriv22 : ContDiff ℝ (⊤ : ℕ∞) dualAntideriv22 := by
  unfold dualAntideriv22; fun_prop

private lemma hasDerivAt_poly5 (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (p₁ p₂ p₃ p₄ p₅ : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c₁ * z ^ p₁ + c₂ * z ^ p₂ + c₃ * z ^ p₃ + c₄ * z ^ p₄ +
        c₅ * z ^ p₅ + c₆ * z ^ 6)
      (c₁ * ((p₁ : ℝ) * y ^ (p₁ - 1)) + c₂ * ((p₂ : ℝ) * y ^ (p₂ - 1)) +
        c₃ * ((p₃ : ℝ) * y ^ (p₃ - 1)) + c₄ * ((p₄ : ℝ) * y ^ (p₄ - 1)) +
        c₅ * ((p₅ : ℝ) * y ^ (p₅ - 1)) + c₆ * (6 * y ^ 5)) y :=
  (((((hasDerivAt_pow p₁ y).const_mul c₁).add ((hasDerivAt_pow p₂ y).const_mul c₂)).add
    ((hasDerivAt_pow p₃ y).const_mul c₃)).add ((hasDerivAt_pow p₄ y).const_mul c₄)).add
    ((hasDerivAt_pow p₅ y).const_mul c₅) |>.add ((hasDerivAt_pow 6 y).const_mul c₆)

private lemma deriv_dualAntideriv11 : deriv dualAntideriv11 = dualPoly 1 := funext fun y ↦ by
  have hd := hasDerivAt_poly5 (-300) 2400 (-6300) 6720 (-2520) 0 1 2 3 4 5 y
  rw [show (fun z : ℝ ↦ (-300) * z ^ 1 + 2400 * z ^ 2 + (-6300) * z ^ 3 + 6720 * z ^ 4 +
    (-2520) * z ^ 5 + 0 * z ^ 6) = dualAntideriv11 from funext fun z ↦ by
      unfold dualAntideriv11; ring] at hd
  exact hd.deriv.trans (by rw [dualPoly_one_eq]; ring)

private lemma deriv_dualAntideriv22 : deriv dualAntideriv22 = dualAntideriv21 := funext fun y ↦ by
  have hd := hasDerivAt_poly5 1050 (-6300) 13230 (-11760) 0 3780 2 3 4 5 1 y
  rw [show (fun z : ℝ ↦ 1050 * z ^ 2 + (-6300) * z ^ 3 + 13230 * z ^ 4 + (-11760) * z ^ 5 +
    0 * z ^ 1 + 3780 * z ^ 6) = dualAntideriv22 from funext fun z ↦ by
      unfold dualAntideriv22; ring] at hd
  exact hd.deriv.trans (by unfold dualAntideriv21; ring)

private lemma deriv_dualAntideriv21 : deriv dualAntideriv21 = dualPoly 2 := funext fun y ↦ by
  have hd := hasDerivAt_poly5 2100 (-18900) 52920 (-58800) 22680 0 1 2 3 4 5 y
  rw [show (fun z : ℝ ↦ 2100 * z ^ 1 + (-18900) * z ^ 2 + 52920 * z ^ 3 + (-58800) * z ^ 4 +
    22680 * z ^ 5 + 0 * z ^ 6) = dualAntideriv21 from funext fun z ↦ by
      unfold dualAntideriv21; ring] at hd
  exact hd.deriv.trans (by rw [dualPoly_two_eq]; ring)

private lemma dualAntideriv_endpoints :
    dualAntideriv11 0 = 0 ∧ dualAntideriv11 1 = 0 ∧ dualAntideriv21 0 = 0 ∧
      dualAntideriv21 1 = 0 ∧ dualAntideriv22 0 = 0 ∧ dualAntideriv22 1 = 0 := by
  unfold dualAntideriv11 dualAntideriv21 dualAntideriv22; norm_num

private lemma intervalIntegral_finset_sum_and_integrable {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨intervalIntegrable_const, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int, (intervalIntegral.integral_add hi_int hs_int).trans
      (congrArg _ hs_eq)⟩

private lemma integral_pow_mul_dualPoly (j : Fin 3) {m : ℕ} (hm : m ≤ 4) :
    ∫ y in (0 : ℝ)..1, (y ^ m / (m.factorial : ℝ)) * dualPoly j y =
      if m = j.1 then 1 else 0 := by
  have hint : ∀ (a : ℝ) (n : ℕ), ∫ y in (0 : ℝ)..1, a * y ^ n = a / (n + 1 : ℝ) := fun a n ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have hsum5 : ∀ (c₀ c₁ c₂ c₃ c₄ : ℝ),
      ∫ y in (0 : ℝ)..1, (y ^ m / (m.factorial : ℝ)) *
        (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4) =
      (c₀ / (m + 1 : ℝ) + c₁ / (m + 2 : ℝ) + c₂ / (m + 3 : ℝ) +
        c₃ / (m + 4 : ℝ) + c₄ / (m + 5 : ℝ)) / (m.factorial : ℝ) := fun c₀ c₁ c₂ c₃ c₄ ↦ by
    let p : Fin 5 → ℝ := ![c₀, c₁, c₂, c₃, c₄]
    have heq : (fun y : ℝ ↦ (y ^ m / (m.factorial : ℝ)) *
        (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4)) =
        fun y ↦ ∑ i : Fin 5, (p i / (m.factorial : ℝ)) * y ^ (m + i.1) := funext fun y ↦ by
      simp [Fin.sum_univ_five, p, pow_add]; ring
    rw [heq, (intervalIntegral_finset_sum_and_integrable Finset.univ
      (fun (i : Fin 5) y ↦ (p i / (m.factorial : ℝ)) * y ^ (m + i.1))
      fun i _ ↦ (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 1).2]
    simp_rw [hint]; simp [Fin.sum_univ_five, p]; ring
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [dualPoly_zero_eq, show (fun y : ℝ ↦ 25 - 300 * y + 1050 * y ^ 2 - 1400 * y ^ 3 +
      630 * y ^ 4) = fun y ↦ 25 + (-300) * y + 1050 * y ^ 2 + (-1400) * y ^ 3 + 630 * y ^ 4 by
      ext y; ring]
    interval_cases m <;>
      exact (hsum5 25 (-300) 1050 (-1400) 630).trans (by norm_num [Nat.factorial])
  · rw [dualPoly_one_eq, show (fun y : ℝ ↦ -300 + 4800 * y - 18900 * y ^ 2 + 26880 * y ^ 3 -
      12600 * y ^ 4) = fun y ↦ (-300) + 4800 * y + (-18900) * y ^ 2 + 26880 * y ^ 3 +
      (-12600) * y ^ 4 by ext y; ring]
    interval_cases m <;>
      exact (hsum5 (-300) 4800 (-18900) 26880 (-12600)).trans (by norm_num [Nat.factorial])
  · rw [dualPoly_two_eq, show (fun y : ℝ ↦ 2100 - 37800 * y + 158760 * y ^ 2 - 235200 * y ^ 3 +
      113400 * y ^ 4) = fun y ↦ 2100 + (-37800) * y + 158760 * y ^ 2 + (-235200) * y ^ 3 +
      113400 * y ^ 4 by ext y; ring]
    interval_cases m <;>
      exact (hsum5 2100 (-37800) 158760 (-235200) 113400).trans (by norm_num [Nat.factorial])

/-- Uniform upper bound on `|dualPoly j y|` and `|dualAntideriv* y|` for `y ∈ [0, 1]`. -/
def dualPolyBound : ℝ := 547260

theorem dualPolyBound_nonneg : 0 ≤ dualPolyBound := by norm_num [dualPolyBound]

private lemma abs_poly5_le_of_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (c₁ c₂ c₃ c₄ c₅ : ℝ)
    (p₁ p₂ p₃ p₄ p₅ : ℕ) :
    |c₁ * y ^ p₁ + c₂ * y ^ p₂ + c₃ * y ^ p₃ + c₄ * y ^ p₄ + c₅ * y ^ p₅| ≤
      |c₁| + |c₂| + |c₃| + |c₄| + |c₅| := by
  have hpow : ∀ n : ℕ, |y ^ n| ≤ 1 := fun n ↦
    (abs_pow y n).symm ▸ pow_le_one₀ (abs_nonneg y) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  have hterm : ∀ (a : ℝ) (n : ℕ), |a * y ^ n| ≤ |a| := fun a n ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (hpow n)
  calc |c₁ * y ^ p₁ + c₂ * y ^ p₂ + c₃ * y ^ p₃ + c₄ * y ^ p₄ + c₅ * y ^ p₅|
      ≤ |c₁ * y ^ p₁ + c₂ * y ^ p₂ + c₃ * y ^ p₃ + c₄ * y ^ p₄| + |c₅ * y ^ p₅| := abs_add_le _ _
    _ ≤ |c₁ * y ^ p₁ + c₂ * y ^ p₂ + c₃ * y ^ p₃| + |c₄ * y ^ p₄| + |c₅ * y ^ p₅| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |c₁ * y ^ p₁ + c₂ * y ^ p₂| + |c₃ * y ^ p₃| + |c₄ * y ^ p₄| + |c₅ * y ^ p₅| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ |c₁ * y ^ p₁| + |c₂ * y ^ p₂| + |c₃ * y ^ p₃| + |c₄ * y ^ p₄| + |c₅ * y ^ p₅| := by
        linarith [abs_add_le (c₁ * y ^ p₁) (c₂ * y ^ p₂)]
    _ ≤ _ := by linarith [hterm c₁ p₁, hterm c₂ p₂, hterm c₃ p₃, hterm c₄ p₄, hterm c₅ p₅]

private lemma abs_dualPoly_le {j : Fin 3} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |dualPoly j y| ≤ dualPolyBound := by
  fin_cases j
  · exact (show |dualPoly 0 y| = |25 * y ^ 0 + (-300) * y ^ 1 + 1050 * y ^ 2 + (-1400) * y ^ 3 +
      630 * y ^ 4| by rw [dualPoly_zero_eq]; ring_nf) ▸
      (abs_poly5_le_of_Icc hy 25 (-300) 1050 (-1400) 630 0 1 2 3 4).trans
        (by norm_num [dualPolyBound])
  · exact (show |dualPoly 1 y| = |(-300) * y ^ 0 + 4800 * y ^ 1 + (-18900) * y ^ 2 +
      26880 * y ^ 3 + (-12600) * y ^ 4| by rw [dualPoly_one_eq]; ring_nf) ▸
      (abs_poly5_le_of_Icc hy (-300) 4800 (-18900) 26880 (-12600) 0 1 2 3 4).trans
        (by norm_num [dualPolyBound])
  · exact (show |dualPoly 2 y| = |2100 * y ^ 0 + (-37800) * y ^ 1 + 158760 * y ^ 2 +
      (-235200) * y ^ 3 + 113400 * y ^ 4| by rw [dualPoly_two_eq]; ring_nf) ▸
      (abs_poly5_le_of_Icc hy 2100 (-37800) 158760 (-235200) 113400 0 1 2 3 4).trans
        (by norm_num [dualPolyBound])

private lemma abs_dualAntideriv_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |dualAntideriv11 y| ≤ dualPolyBound ∧
      |dualAntideriv21 y| ≤ dualPolyBound ∧ |dualAntideriv22 y| ≤ dualPolyBound :=
  ⟨(show |dualAntideriv11 y| = |(-300) * y ^ 1 + 2400 * y ^ 2 + (-6300) * y ^ 3 + 6720 * y ^ 4 +
      (-2520) * y ^ 5| by unfold dualAntideriv11; ring_nf) ▸ (abs_poly5_le_of_Icc hy (-300) 2400
        (-6300) 6720 (-2520) 1 2 3 4 5).trans (by norm_num [dualPolyBound]),
   (show |dualAntideriv21 y| = |2100 * y ^ 1 + (-18900) * y ^ 2 + 52920 * y ^ 3 +
      (-58800) * y ^ 4 + 22680 * y ^ 5| by unfold dualAntideriv21; ring_nf) ▸
      (abs_poly5_le_of_Icc hy 2100 (-18900) 52920 (-58800) 22680 1 2 3 4 5).trans
        (by norm_num [dualPolyBound]),
   (show |dualAntideriv22 y| = |1050 * y ^ 2 + (-6300) * y ^ 3 + 13230 * y ^ 4 +
      (-11760) * y ^ 5 + 3780 * y ^ 6| by unfold dualAntideriv22; ring_nf) ▸
      (abs_poly5_le_of_Icc hy 1050 (-6300) 13230 (-11760) 3780 2 3 4 5 6).trans
        (by norm_num [dualPolyBound])⟩

/-! ### 2. Taylor and Integration-by-Parts Trace Estimates -/

private lemma taylor_rem_eq {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) (x : ℝ) :
    g x = (∑ m ∈ Finset.range (n + 1), (iteratedDeriv m g 0 / (m.factorial : ℝ)) * x ^ m) +
      ∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s := by
  by_cases hx0 : x = 0
  · subst hx0; rw [intervalIntegral.integral_same, add_zero, Finset.sum_range_succ']
    have hsum0 : ∑ m ∈ Finset.range n,
        (iteratedDeriv (m + 1) g 0 / ((m + 1).factorial : ℝ)) * (0 : ℝ) ^ (m + 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hsum0, zero_add]; simp [iteratedDeriv_zero]
  · have hrem := taylor_integral_remainder (f := g) (x := x) (x₀ := 0) (n := n)
      ((hg.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn)
    have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) :=
      uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm hx0))
    have htay : taylorWithinEval g n (uIcc 0 x) 0 x =
        ∑ m ∈ Finset.range (n + 1), (iteratedDeriv m g 0 / (m.factorial : ℝ)) * x ^ m := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_eq_mul, sub_zero, iteratedDerivWithin_eq_iteratedDeriv hu
        ((hg.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt) left_mem_uIcc]; ring
    have hint_rem : ∫ t in (0 : ℝ)..x,
        ((x - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) g (uIcc 0 x) t =
        ∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hu
          ((hg.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).contDiffAt) hs]
    linarith [hrem, htay, hint_rem]

private lemma taylor_dualPoly_identity {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {n : ℕ} (hn : n ≤ 4) (j : Fin 3) {h : ℝ} (hh0 : 0 < h) :
    h ^ (-(j.1 : ℝ) - 1) * ∫ x in (0 : ℝ)..h, g x * dualPoly j (x / h) =
      (if j.1 ≤ n then iteratedDeriv j.1 g 0 else 0) +
        h ^ (-(j.1 : ℝ) - 1) * ∫ x in (0 : ℝ)..h,
          (∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) *
            iteratedDeriv (n + 1) g s) * dualPoly j (x / h) := by
  have hr_eq : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x,
      ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s) =
      fun x ↦ g x - ∑ m ∈ Finset.range (n + 1),
        (iteratedDeriv m g 0 / (m.factorial : ℝ)) * x ^ m :=
    funext fun x ↦ by linarith [taylor_rem_eq hg n x]
  have hr_cont : Continuous fun x : ℝ ↦
      ∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s := by
    rw [hr_eq]; exact hg.continuous.sub
      (continuous_sum_finset _ fun m _ ↦ continuous_const.mul (continuous_pow m))
  have hzeta_cont : Continuous fun x : ℝ ↦ dualPoly j (x / h) :=
    (contDiff_dualPoly j).continuous.comp (continuous_id.div_const h)
  let f₁ : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range (n + 1),
    ((iteratedDeriv m g 0 / (m.factorial : ℝ)) * x ^ m) * dualPoly j (x / h)
  let f₂ : ℝ → ℝ := fun x ↦ (∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) *
    iteratedDeriv (n + 1) g s) * dualPoly j (x / h)
  have hf₁_cont : Continuous f₁ := continuous_sum_finset _ fun m _ ↦
    (continuous_const.mul (continuous_pow m)).mul hzeta_cont
  have hsplit : ∫ x in (0 : ℝ)..h, g x * dualPoly j (x / h) =
      (∑ m ∈ Finset.range (n + 1), iteratedDeriv m g 0 *
        ∫ x in (0 : ℝ)..h, (x ^ m / (m.factorial : ℝ)) * dualPoly j (x / h)) +
      ∫ x in (0 : ℝ)..h, f₂ x := by
    have hadd := intervalIntegral.integral_add (hf₁_cont.intervalIntegrable (μ := volume) 0 h)
      ((hr_cont.mul hzeta_cont).intervalIntegrable (μ := volume) 0 h)
    dsimp only [Pi.mul_apply] at hadd
    have hcongr : ∫ x in (0 : ℝ)..h, g x * dualPoly j (x / h) =
        ∫ x in (0 : ℝ)..h, f₁ x +
          (∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) *
            iteratedDeriv (n + 1) g s) * dualPoly j (x / h) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [f₁]; rw [taylor_rem_eq hg n x, add_mul, Finset.sum_mul]
    change _ = _ + ∫ x in (0 : ℝ)..h, (∫ s in (0 : ℝ)..x, _) * dualPoly j (x / h)
    rw [hcongr, hadd]
    congr 1; dsimp only [f₁]
    rw [(intervalIntegral_finset_sum_and_integrable (Finset.range (n + 1))
      (fun m x ↦ ((iteratedDeriv m g 0 / (m.factorial : ℝ)) * x ^ m) * dualPoly j (x / h))
      fun m _ ↦ ((continuous_const.mul (continuous_pow m)).mul hzeta_cont).intervalIntegrable
        0 h).2]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hmom : ∀ m ∈ Finset.range (n + 1),
      ∫ x in (0 : ℝ)..h, (x ^ m / (m.factorial : ℝ)) * dualPoly j (x / h) =
        h ^ (m + 1) * (if m = j.1 then 1 else 0) := fun m hm ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ ↦ ((h * y) ^ m / (m.factorial : ℝ)) * dualPoly j y)
      (a := 0) (b := h) (c := h⁻¹) (inv_ne_zero hh0.ne')
    simp only [smul_eq_mul, mul_zero, inv_mul_cancel₀ hh0.ne', inv_inv] at hcomp
    rw [show (fun x : ℝ ↦ (x ^ m / (m.factorial : ℝ)) * dualPoly j (x / h)) =
        fun x : ℝ ↦ ((h * (h⁻¹ * x)) ^ m / (m.factorial : ℝ)) * dualPoly j (h⁻¹ * x) from by
        ext x; rw [← mul_assoc, mul_inv_cancel₀ hh0.ne', one_mul, div_eq_inv_mul x h], hcomp,
      show ∫ y in (0 : ℝ)..1, ((h * y) ^ m / (m.factorial : ℝ)) * dualPoly j y =
        h ^ m * ∫ y in (0 : ℝ)..1, (y ^ m / (m.factorial : ℝ)) * dualPoly j y from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [mul_pow]; ring,
      integral_pow_mul_dualPoly j (by have := Finset.mem_range.mp hm; omega)]; ring
  rw [hsplit, mul_add]; congr 1
  rw [Finset.sum_congr rfl fun m hm ↦ by rw [hmom m hm]]
  have hsum_ite : ∑ m ∈ Finset.range (n + 1),
      iteratedDeriv m g 0 * (h ^ (m + 1) * if m = j.1 then (1 : ℝ) else 0) =
      if j.1 ∈ Finset.range (n + 1) then iteratedDeriv j.1 g 0 * h ^ (j.1 + 1) else 0 := by
    simp_rw [show ∀ m : ℕ, iteratedDeriv m g 0 * (h ^ (m + 1) * if m = j.1 then (1 : ℝ) else 0) =
      if m = j.1 then iteratedDeriv m g 0 * h ^ (m + 1) else 0 from fun m ↦ by split_ifs <;> ring,
      Finset.sum_ite_eq']
  rw [hsum_ite]; by_cases hjn : j.1 ≤ n
  · have hmem : j.1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), ite_eq_left_iff.mpr (fun h ↦ absurd hjn h),
      ← mul_assoc, mul_comm (h ^ (-(j.1 : ℝ) - 1)), mul_assoc, ← Real.rpow_natCast h (j.1 + 1),
      ← Real.rpow_add hh0, show (-(j.1 : ℝ) - 1) + ((j.1 + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
      Real.rpow_zero, mul_one]
  · have hnmem : j.1 ∉ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnmem),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hjn), mul_zero]

private lemma abs_taylor_dualPoly_remainder_le {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {n : ℕ} (j : Fin 3) {h : ℝ} (hh0 : 0 < h) :
    |h ^ (-(j.1 : ℝ) - 1) * ∫ x in (0 : ℝ)..h,
        (∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) *
          iteratedDeriv (n + 1) g s) * dualPoly j (x / h)| ≤
      dualPolyBound * h ^ ((n : ℝ) - (j.1 : ℝ)) *
        ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s| := by
  have hgn : Continuous fun s : ℝ ↦ |iteratedDeriv (n + 1) g s| :=
    (hg.continuous_iteratedDeriv (n + 1)
      (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))).abs
  have hinner : ∀ x ∈ Icc (0 : ℝ) h,
      |∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s| ≤
        h ^ n * ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s| := fun x hx ↦ by
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    have hle1 : ∫ s in (0 : ℝ)..x,
        |((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s| ≤
        h ^ n * ∫ s in (0 : ℝ)..x, |iteratedDeriv (n + 1) g s| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx.1
        (((((continuous_const.sub continuous_id).pow n).div_const _).mul
          (hg.continuous_iteratedDeriv (n + 1)
            (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)))).abs.intervalIntegrable 0 x)
        ((continuous_const.mul hgn).intervalIntegrable 0 x) fun s hs ↦ ?_
      rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) n),
        abs_of_nonneg (by positivity)]
      have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
      exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (by linarith [hs.1, hx.2]) n)
        (by positivity)).trans (div_le_self (pow_nonneg hh0.le n) hfac1)) (abs_nonneg _)
    have hle2 : ∫ s in (0 : ℝ)..x, |iteratedDeriv (n + 1) g s| ≤
        ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s| := by
      rw [intervalIntegral_eq_setIntegral_Ioo' hx.1, intervalIntegral_eq_setIntegral_Ioo' hh0.le]
      exact setIntegral_mono_set ((hgn.intervalIntegrable 0 h).1.mono_set Ioo_subset_Ioc_self)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hy ↦ Ioo_subset_Ioo_right hx.2 hy)
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (pow_nonneg hh0.le n))
  have houter : |∫ x in (0 : ℝ)..h,
      (∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) *
        iteratedDeriv (n + 1) g s) * dualPoly j (x / h)| ≤
      dualPolyBound * h ^ (n + 1) * ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hh0.le).trans ?_
    have hrem_c : Continuous fun x : ℝ ↦
        (∫ s in (0 : ℝ)..x, ((x - s) ^ n / (n.factorial : ℝ)) *
          iteratedDeriv (n + 1) g s) * dualPoly j (x / h) := by
      rw [show (fun x : ℝ ↦ (∫ s in (0 : ℝ)..x,
          ((x - s) ^ n / (n.factorial : ℝ)) * iteratedDeriv (n + 1) g s) * dualPoly j (x / h)) =
          fun x ↦ (g x - ∑ m ∈ Finset.range (n + 1),
            (iteratedDeriv m g 0 / (m.factorial : ℝ)) * x ^ m) * dualPoly j (x / h) from
        funext fun x ↦ by congr 1; linarith [taylor_rem_eq hg n x]]
      exact (hg.continuous.sub (continuous_sum_finset _ fun m _ ↦
        continuous_const.mul (continuous_pow m))).mul
        ((contDiff_dualPoly j).continuous.comp (continuous_id.div_const h))
    refine (intervalIntegral.integral_mono_on hh0.le (hrem_c.abs.intervalIntegrable 0 h)
      intervalIntegrable_const (g := fun _ ↦
        dualPolyBound * (h ^ n * ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s|))
      fun x hx ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)
    rw [abs_mul, mul_comm dualPolyBound]
    exact mul_le_mul (hinner x hx)
      (abs_dualPoly_le ⟨div_nonneg hx.1 hh0.le, (div_le_one hh0).mpr hx.2⟩) (abs_nonneg _)
      (mul_nonneg (pow_nonneg hh0.le n) (intervalIntegral.integral_nonneg hh0.le fun _ _ ↦
        abs_nonneg _))
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh0.le _)]
  refine (mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg hh0.le _)).trans_eq ?_
  rw [← Real.rpow_natCast h (n + 1), show h ^ (-(j.1 : ℝ) - 1) * (dualPolyBound *
      h ^ ((n + 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s|) =
    dualPolyBound * (h ^ (-(j.1 : ℝ) - 1) * h ^ ((n + 1 : ℕ) : ℝ)) *
      ∫ s in (0 : ℝ)..h, |iteratedDeriv (n + 1) g s| by ring, ← Real.rpow_add hh0]
  congr 3; push_cast; ring

private lemma hasDerivAt_rescaled (F : ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (h x : ℝ) :
    HasDerivAt (fun z ↦ F (z / h)) (deriv F (x / h) / h) x :=
  (((hF.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable
    one_ne_zero _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)).congr_deriv
    (by simp [div_eq_mul_inv, mul_comm])

private lemma ibp_rescaled_zero {u F F' : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF' : deriv F = F') (h0 : F 0 = 0) (h1 : F 1 = 0)
    {h : ℝ} (hh0 : 0 < h) :
    ∫ x in (0 : ℝ)..h, u x * F' (x / h) = -(h * ∫ x in (0 : ℝ)..h, deriv u x * F (x / h)) := by
  have hF'c : Continuous F' := by
    rw [← hF']; exact (hF.continuous_iteratedDeriv 1
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).congr fun x ↦ by rw [iteratedDeriv_one]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (u' := deriv u) (v := fun x ↦ h * F (x / h)) (v' := fun x ↦ F' (x / h))
    (fun x _ ↦ ((hu.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable
      one_ne_zero x).hasDerivAt)
    (fun x _ ↦ ((hasDerivAt_rescaled F hF h x).const_mul h).congr_deriv (by
      rw [← hF', mul_div_cancel₀ _ hh0.ne']))
    (((hu.continuous_iteratedDeriv 1 (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).congr fun x ↦ by
      rw [iteratedDeriv_one]).intervalIntegrable 0 h)
    ((hF'c.comp (continuous_id.div_const h)).intervalIntegrable 0 h)
  rw [div_self hh0.ne', zero_div, h1, h0, mul_zero, mul_zero, mul_zero, sub_self,
    zero_sub] at hibp
  rw [hibp, ← intervalIntegral.integral_const_mul, ← neg_inj, neg_neg, neg_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma abs_dualPoly_boundary_le (j : Fin 3) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hbu : j.1 < k → iteratedDeriv j.1 u 0 = 0)
    {h : ℝ} (hh0 : 0 < h) :
    |h ^ (-(j.1 : ℝ) - 1) * ∫ x in (0 : ℝ)..h, u x * dualPoly j (x / h)| ≤
      dualPolyBound * h ^ ((k : ℝ) - 1 - (j.1 : ℝ)) *
        ∫ s in (0 : ℝ)..h, |iteratedDeriv k u s| := by
  have hdu : ContDiff ℝ (⊤ : ℕ∞) (deriv u) := contDiff_infty.mpr fun m ↦
    ((by exact_mod_cast hu.of_le (by exact_mod_cast (le_top : (m + 1 : ℕ∞) ≤ ⊤)) :
      ContDiff ℝ ((m : ℕ∞ω) + 1) u).deriv')
  have hrem_bound : ∀ (F : ℝ → ℝ) (hFc : ContDiff ℝ (⊤ : ℕ∞) F)
      (hFb : ∀ y ∈ Icc (0 : ℝ) 1, |F y| ≤ dualPolyBound) (g : ℝ → ℝ) (hg : Continuous g) (m : ℝ),
      |h ^ (-(j.1 : ℝ) - 1 + m) * ∫ x in (0 : ℝ)..h, g x * F (x / h)| ≤
        dualPolyBound * h ^ (m - 1 - (j.1 : ℝ)) * ∫ s in (0 : ℝ)..h, |g s| := by
    intro F hFc hFb g hg m
    have hint : |∫ x in (0 : ℝ)..h, g x * F (x / h)| ≤
        dualPolyBound * ∫ s in (0 : ℝ)..h, |g s| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hh0.le).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hh0.le
        ((hg.mul (hFc.continuous.comp (continuous_id.div_const h))).abs.intervalIntegrable 0 h)
        ((continuous_const.mul hg.abs).intervalIntegrable 0 h) fun x hx ↦ ?_
      rw [abs_mul, mul_comm dualPolyBound]
      exact mul_le_mul_of_nonneg_left
        (hFb _ ⟨div_nonneg hx.1 hh0.le, (div_le_one hh0).mpr hx.2⟩) (abs_nonneg _)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh0.le _)]
    exact (mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hh0.le _)).trans_eq (by ring_nf)
  by_cases hjlt : j.1 < k
  · have hid := taylor_dualPoly_identity hu (n := k - 1) (by omega) j hh0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j.1 ≤ k - 1) h, hbu hjlt, zero_add]
      at hid
    rw [hid, show (k : ℝ) - 1 - (j.1 : ℝ) = ((k - 1 : ℕ) : ℝ) - (j.1 : ℝ) by
      rw [Nat.cast_sub hk1, Nat.cast_one]]
    simpa only [Nat.sub_add_cancel hk1] using
      abs_taylor_dualPoly_remainder_le hu (n := k - 1) j hh0
  · obtain ⟨h11_0, h11_1, h21_0, h21_1, h22_0, h22_1⟩ := dualAntideriv_endpoints
    have hcont_k : Continuous (iteratedDeriv k u) :=
      hu.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    have hd1_eq : deriv u = iteratedDeriv 1 u := funext fun x ↦ by rw [iteratedDeriv_one]
    rcases j with ⟨j_val, hj⟩; change ¬ j_val < k at hjlt
    interval_cases j_val
    · exfalso; exact hjlt (by omega)
    · have hk1_eq : k = 1 := by omega
      subst hk1_eq
      change |h ^ (-((1 : ℕ) : ℝ) - 1) * ∫ x in (0 : ℝ)..h, u x * dualPoly 1 (x / h)| ≤ _
      rw [ibp_rescaled_zero hu contDiff_dualAntideriv11 deriv_dualAntideriv11 h11_0 h11_1 hh0,
        hd1_eq, show h ^ (-((1 : ℕ) : ℝ) - 1) * -(h * ∫ x in (0 : ℝ)..h,
          iteratedDeriv 1 u x * dualAntideriv11 (x / h)) =
          -(h ^ (-((1 : ℕ) : ℝ) - 1 + 1) * ∫ x in (0 : ℝ)..h,
            iteratedDeriv 1 u x * dualAntideriv11 (x / h)) by
          rw [Real.rpow_add_one hh0.ne']; ring, abs_neg]
      simpa using hrem_bound dualAntideriv11 contDiff_dualAntideriv11
        (fun _ hy ↦ (abs_dualAntideriv_le hy).1) _ hcont_k 1
    · have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · change |h ^ (-((2 : ℕ) : ℝ) - 1) * ∫ x in (0 : ℝ)..h, u x * dualPoly 2 (x / h)| ≤ _
        rw [ibp_rescaled_zero hu contDiff_dualAntideriv21 deriv_dualAntideriv21 h21_0 h21_1 hh0,
          hd1_eq, show h ^ (-((2 : ℕ) : ℝ) - 1) * -(h * ∫ x in (0 : ℝ)..h,
            iteratedDeriv 1 u x * dualAntideriv21 (x / h)) =
            -(h ^ (-((2 : ℕ) : ℝ) - 1 + 1) * ∫ x in (0 : ℝ)..h,
              iteratedDeriv 1 u x * dualAntideriv21 (x / h)) by
            rw [Real.rpow_add_one hh0.ne']; ring, abs_neg]
        simpa using hrem_bound dualAntideriv21 contDiff_dualAntideriv21
          (fun _ hy ↦ (abs_dualAntideriv_le hy).2.1) _ hcont_k 1
      · change |h ^ (-((2 : ℕ) : ℝ) - 1) * ∫ x in (0 : ℝ)..h, u x * dualPoly 2 (x / h)| ≤ _
        rw [ibp_rescaled_zero hu contDiff_dualAntideriv21 deriv_dualAntideriv21 h21_0 h21_1 hh0,
          ibp_rescaled_zero hdu contDiff_dualAntideriv22 deriv_dualAntideriv22 h22_0 h22_1 hh0,
          show deriv (deriv u) = iteratedDeriv 2 u from funext fun x ↦ by
            rw [iteratedDeriv_succ', iteratedDeriv_one],
          show h ^ (-((2 : ℕ) : ℝ) - 1) * -(h * -(h * ∫ x in (0 : ℝ)..h,
            iteratedDeriv 2 u x * dualAntideriv22 (x / h))) =
            h ^ (-((2 : ℕ) : ℝ) - 1 + 2) * ∫ x in (0 : ℝ)..h,
              iteratedDeriv 2 u x * dualAntideriv22 (x / h) by
            rw [show h ^ (-((2 : ℕ) : ℝ) - 1) * -(h * -(h * ∫ x in (0 : ℝ)..h,
                iteratedDeriv 2 u x * dualAntideriv22 (x / h))) =
                (h ^ (-((2 : ℕ) : ℝ) - 1) * h ^ (2 : ℕ)) * ∫ x in (0 : ℝ)..h,
                  iteratedDeriv 2 u x * dualAntideriv22 (x / h) by ring,
              ← Real.rpow_natCast h 2, ← Real.rpow_add hh0]; push_cast; rfl]
        simpa using hrem_bound dualAntideriv22 contDiff_dualAntideriv22
          (fun _ hy ↦ (abs_dualAntideriv_le hy).2.2) _ hcont_k 2

private lemma setIntegral_abs_reflect (φ : ℝ → ℝ) (h : ℝ) :
    ∫ x in Ioo (0 : ℝ) h, |φ (1 - x)| = ∫ x in Ioo (1 - h) 1, |φ x| := by
  by_cases hh0 : 0 ≤ h
  · rw [← intervalIntegral_eq_setIntegral_Ioo' hh0,
      ← intervalIntegral_eq_setIntegral_Ioo' (by linarith : 1 - h ≤ 1)]
    have hc := intervalIntegral.integral_comp_sub_left (fun z ↦ |φ z|) 1 (a := 0) (b := h)
    rw [sub_zero] at hc; exact hc
  · rw [Ioo_eq_empty_of_le (not_le.mp hh0).le, Ioo_eq_empty_of_le (by linarith)]; simp

private lemma abs_trace_from_decomp_core {j : Fin 3} {n : ℕ}
    {u g r₀ : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hdec : ∀ x ∈ Ioo (0 : ℝ) 1, u x = r₀ x + g x) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3)
    (hrem_u : |h ^ (-(j.1 : ℝ) - 1) * ∫ x in Ioo (0 : ℝ) h, u x * dualPoly j (x / h)| ≤
      dualPolyBound * h ^ ((n : ℝ) - (j.1 : ℝ)) *
        ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv (n + 1) u s|) :
    h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g 0| ≤
      dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (0 : ℝ) h, |r₀ x|) +
        dualPolyBound * h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g s|) +
        dualPolyBound * h ^ ((n + 1 : ℕ) : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv (n + 1) u s|) := by
  have hIoo_sub : Ioo (0 : ℝ) h ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith)
  have hid_g := taylor_dualPoly_identity hg (n := 4) le_rfl j hh0
  rw [ite_eq_left_iff.mpr fun h1 ↦ absurd (by omega : j.1 ≤ 4) h1] at hid_g
  have hrem_g := abs_taylor_dualPoly_remainder_le hg (n := 4) j hh0
  simp_rw [intervalIntegral_eq_setIntegral_Ioo' hh0.le] at hid_g hrem_g
  have hr₀_c : Set.EqOn r₀ (fun x ↦ u x - g x) (Ioo (0 : ℝ) h) := fun x hx ↦ by
    linarith [hdec x (hIoo_sub hx)]
  have hdz : Continuous fun x : ℝ ↦ dualPoly j (x / h) :=
    (contDiff_dualPoly j).continuous.comp (continuous_id.div_const h)
  have hi_g : IntegrableOn (fun x ↦ g x * dualPoly j (x / h)) (Ioo (0 : ℝ) h) volume :=
    (hg.continuous.mul hdz).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi_u : IntegrableOn (fun x ↦ u x * dualPoly j (x / h)) (Ioo (0 : ℝ) h) volume :=
    (hu.continuous.mul hdz).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi_r : IntegrableOn (fun x ↦ r₀ x * dualPoly j (x / h)) (Ioo (0 : ℝ) h) volume := by
    rw [integrableOn_congr_fun (fun x hx ↦ show r₀ x * dualPoly j (x / h) =
      (u x - g x) * dualPoly j (x / h) from by rw [hr₀_c hx]) measurableSet_Ioo]
    exact ((hu.continuous.sub hg.continuous).mul hdz).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hr₀_int : |∫ x in Ioo (0 : ℝ) h, r₀ x * dualPoly j (x / h)| ≤
      dualPolyBound * ∫ x in Ioo (0 : ℝ) h, |r₀ x| := by
    have hr₀_i : IntegrableOn (fun x ↦ |r₀ x|) (Ioo (0 : ℝ) h) volume := by
      rw [integrableOn_congr_fun (fun x hx ↦ congrArg abs (hr₀_c hx)) measurableSet_Ioo]
      exact (hu.continuous.sub hg.continuous).abs.continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    refine (abs_integral_le_integral_abs (f := fun x ↦ r₀ x * dualPoly j (x / h))).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi_r.abs (hr₀_i.const_mul dualPolyBound) measurableSet_Ioo
      fun x hx ↦ ?_
    rw [abs_mul, mul_comm dualPolyBound]
    exact mul_le_mul_of_nonneg_left
      (abs_dualPoly_le ⟨div_nonneg hx.1.le hh0.le, (div_le_one hh0).mpr hx.2.le⟩) (abs_nonneg _)
  set c := h ^ (-(j.1 : ℝ) - 1)
  have hsub_int : (∫ x in Ioo (0 : ℝ) h, g x * dualPoly j (x / h)) -
      ∫ x in Ioo (0 : ℝ) h, u x * dualPoly j (x / h) =
      -∫ x in Ioo (0 : ℝ) h, r₀ x * dualPoly j (x / h) := by
    rw [← integral_sub hi_g.integrable hi_u.integrable, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hdec x (hIoo_sub hx)]; ring
  set Ir := c * ∫ x in Ioo (0 : ℝ) h, r₀ x * dualPoly j (x / h)
  set Iu := c * ∫ x in Ioo (0 : ℝ) h, u x * dualPoly j (x / h)
  set Ig := c * ∫ x in Ioo (0 : ℝ) h, g x * dualPoly j (x / h)
  set It := c * ∫ x in Ioo (0 : ℝ) h,
    (∫ s in (0 : ℝ)..x, ((x - s) ^ 4 / (Nat.factorial 4 : ℝ)) *
      iteratedDeriv 5 g s) * dualPoly j (x / h)
  have hdiff : Ig - Iu = -Ir := by dsimp only [Ig, Iu, Ir]; rw [← mul_sub, hsub_int]; ring
  have hid_eq : iteratedDeriv j.1 g 0 = (Iu - Ir) - It := by linarith [hid_g, hdiff]
  have htri : |iteratedDeriv j.1 g 0| ≤ |Ir| + |It| + |Iu| := by
    rw [hid_eq]; linarith [abs_sub (Iu - Ir) It, abs_sub Iu Ir]
  have hIr : |Ir| ≤ c * (dualPolyBound * ∫ x in Ioo (0 : ℝ) h, |r₀ x|) := by
    dsimp only [Ir]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh0.le _)]
    exact mul_le_mul_of_nonneg_left hr₀_int (Real.rpow_nonneg hh0.le _)
  have hbase := htri.trans (add_le_add (add_le_add hIr hrem_g) hrem_u)
  have hrp1 : h ^ ((j.1 : ℝ) + 1 / 2) * c = h ^ (-(1 / 2 : ℝ)) := by
    dsimp only [c]; rw [← Real.rpow_add hh0]; congr 1; ring
  have hrp2 : h ^ ((j.1 : ℝ) + 1 / 2) * h ^ ((4 : ℝ) - (j.1 : ℝ)) =
      h ^ (5 : ℝ) * h ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hh0, ← Real.rpow_add hh0]; congr 1; ring
  have hrp3 : h ^ ((j.1 : ℝ) + 1 / 2) * h ^ ((n : ℝ) - (j.1 : ℝ)) =
      h ^ ((n + 1 : ℕ) : ℝ) * h ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hh0, ← Real.rpow_add hh0]; congr 1; push_cast; ring
  refine (mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hh0.le _)).trans_eq ?_
  calc _ = dualPolyBound * ((h ^ ((j.1 : ℝ) + 1 / 2) * c) * ∫ x in Ioo (0 : ℝ) h, |r₀ x|) +
        dualPolyBound * (h ^ ((j.1 : ℝ) + 1 / 2) * h ^ ((4 : ℝ) - (j.1 : ℝ))) *
          (∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g s|) +
        dualPolyBound * (h ^ ((j.1 : ℝ) + 1 / 2) * h ^ ((n : ℝ) - (j.1 : ℝ))) *
          (∫ s in Ioo (0 : ℝ) h, |iteratedDeriv (n + 1) u s|) := by
        simp only [Nat.cast_ofNat]; ring
    _ = _ := by rw [hrp1, hrp2, hrp3]; ring

/-- Left-endpoint weighted trace bound on `u = r₀ + g` when `u` vanishes to order `k` at `0`. -/
theorem abs_trace_from_decomp {j : Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {u g r₀ : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbu : j.1 < k → iteratedDeriv j.1 u 0 = 0) (hdec : ∀ x ∈ Ioo (0 : ℝ) 1, u x = r₀ x + g x)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g 0| ≤
      dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (0 : ℝ) h, |r₀ x|) +
        dualPolyBound * h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g s|) +
        dualPolyBound * h ^ (k : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k u s|) := by
  have hrem_u := abs_dualPoly_boundary_le j hk1 hk4 hu hbu hh0
  rw [intervalIntegral_eq_setIntegral_Ioo' hh0.le, intervalIntegral_eq_setIntegral_Ioo' hh0.le]
    at hrem_u
  have hcore := abs_trace_from_decomp_core (j := j) (n := k - 1) hu hg hdec
    hh0 hh1 (by
      rwa [show ((k - 1 : ℕ) : ℝ) - (j.1 : ℝ) = (k : ℝ) - 1 - (j.1 : ℝ) by
        rw [Nat.cast_sub hk1, Nat.cast_one], Nat.sub_add_cancel hk1])
  simpa only [Nat.sub_add_cancel hk1] using hcore

/-- Right-endpoint weighted trace bound on `u = r₀ + g` when `u` vanishes to order `k` at `1`. -/
theorem abs_trace_from_decomp_one {j : Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {u g r₀ : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbu : j.1 < k → iteratedDeriv j.1 u 1 = 0) (hdec : ∀ x ∈ Ioo (0 : ℝ) 1, u x = r₀ x + g x)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    h ^ ((j.1 : ℝ) + 1 / 2) * |iteratedDeriv j.1 g 1| ≤
      dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (1 - h) 1, |r₀ x|) +
        dualPolyBound * h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g s|) +
        dualPolyBound * h ^ (k : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - h) 1, |iteratedDeriv k u s|) := by
  let u_r : ℝ → ℝ := fun x ↦ u (1 - x)
  let g_r : ℝ → ℝ := fun x ↦ g (1 - x)
  let r₀_r : ℝ → ℝ := fun x ↦ r₀ (1 - x)
  have hu_r : ContDiff ℝ (⊤ : ℕ∞) u_r := hu.comp (contDiff_const.sub contDiff_id)
  have hg_r : ContDiff ℝ (⊤ : ℕ∞) g_r := hg.comp (contDiff_const.sub contDiff_id)
  have hmain := abs_trace_from_decomp (j := j) hk1 hk4 hu_r hg_r
    (fun hj' ↦ by
      dsimp only [u_r]; rw [iteratedDeriv_comp_one_sub j.1 hu 0, sub_zero, hbu hj', mul_zero])
    (fun x hx ↦ hdec (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) hh0 hh1
  have hgj : |iteratedDeriv j.1 g_r 0| = |iteratedDeriv j.1 g 1| := by
    dsimp only [g_r]; rw [iteratedDeriv_comp_one_sub j.1 hg 0, sub_zero, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
  have hsub_der : ∀ (m : ℕ) (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv m (fun x ↦ f (1 - x)) s| =
        ∫ s in Ioo (1 - h) 1, |iteratedDeriv m f s| := fun m f hf ↦ by
    rw [show (fun s : ℝ ↦ |iteratedDeriv m (fun x ↦ f (1 - x)) s|) =
        fun s ↦ |iteratedDeriv m f (1 - s)| from funext fun s ↦ by
          rw [iteratedDeriv_comp_one_sub m hf s, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul]]
    exact setIntegral_abs_reflect (iteratedDeriv m f) h
  rwa [hgj, show ∫ x in Ioo (0 : ℝ) h, |r₀_r x| = ∫ x in Ioo (1 - h) 1, |r₀ x| from
      setIntegral_abs_reflect r₀ h, hsub_der 5 g hg, hsub_der k u hu] at hmain

/-- Coupled second-derivative trace bound `|g''(1) - α g''(0)|` for `3 ≤ k ≤ 4`. -/
theorem abs_coupled_trace_two_from_decomp {α : ℝ} {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    {u g r₀ : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hbu2 : iteratedDeriv 2 u 1 = α * iteratedDeriv 2 u 0)
    (hdec : ∀ x ∈ Ioo (0 : ℝ) 1, u x = r₀ x + g x) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 3) :
    h ^ ((2 : ℝ) + 1 / 2) * |iteratedDeriv 2 g 1 - α * iteratedDeriv 2 g 0| ≤
      dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (1 - h) 1, |r₀ x|) +
        |α| * dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (0 : ℝ) h, |r₀ x|) +
        dualPolyBound * h ^ (5 : ℝ) * ((h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g s|) +
          |α| * (h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g s|)) +
        dualPolyBound * h ^ (k : ℝ) * ((h ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - h) 1, |iteratedDeriv k u s|) +
          |α| * (h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k u s|)) := by
  have hder_rel : ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv m (fun y ↦ f (1 - y) - α * f y) x =
        (-1 : ℝ) ^ m * iteratedDeriv m f (1 - x) - α * iteratedDeriv m f x := fun f hf m x ↦ by
    have hm_le : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hsub_fn : (fun y ↦ f (1 - y) - α * f y) = (fun y ↦ f (1 - y)) - (fun y ↦ α * f y) := rfl
    have h1 : ContDiffAt ℝ m (fun y ↦ f (1 - y)) x :=
      ((hf.comp (contDiff_const.sub contDiff_id)).of_le hm_le).contDiffAt
    have h2 : ContDiffAt ℝ m (fun y ↦ α * f y) x :=
      ((contDiff_const.mul hf).of_le hm_le).contDiffAt
    rw [hsub_fn, iteratedDeriv_sub h1 h2, iteratedDeriv_comp_one_sub m hf x,
      show (fun y ↦ α * f y) = α • f from by ext y; simp [smul_eq_mul],
      iteratedDeriv_const_smul_field, smul_eq_mul]
  let ur : ℝ → ℝ := fun y ↦ u (1 - y) - α * u y
  let gr : ℝ → ℝ := fun y ↦ g (1 - y) - α * g y
  let rr : ℝ → ℝ := fun y ↦ r₀ (1 - y) - α * r₀ y
  have hur : ContDiff ℝ (⊤ : ℕ∞) ur :=
    (hu.comp (contDiff_const.sub contDiff_id)).sub (contDiff_const.mul hu)
  have hgr : ContDiff ℝ (⊤ : ℕ∞) gr :=
    (hg.comp (contDiff_const.sub contDiff_id)).sub (contDiff_const.mul hg)
  have hid_ur := taylor_dualPoly_identity hur (n := k - 1) (by omega) (2 : Fin 3) hh0
  have hrem_ur := abs_taylor_dualPoly_remainder_le hur (n := k - 1) (2 : Fin 3) hh0
  rw [ite_eq_left_iff.mpr fun h1 ↦ absurd (by omega : (2 : Fin 3).1 ≤ k - 1) h1] at hid_ur
  have hur2 : iteratedDeriv 2 ur 0 = 0 := by
    rw [hder_rel u hu 2 0, sub_zero, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, hbu2, sub_self]
  change h ^ (-((2 : Fin 3).1 : ℝ) - 1) * ∫ x in (0 : ℝ)..h, ur x * dualPoly 2 (x / h) =
    iteratedDeriv 2 ur 0 + _ at hid_ur
  rw [hur2, zero_add] at hid_ur
  have hrem_ur' :
      |h ^ (-((2 : Fin 3).1 : ℝ) - 1) * ∫ x in Ioo (0 : ℝ) h, ur x * dualPoly 2 (x / h)| ≤
      dualPolyBound * h ^ (((k - 1 : ℕ) : ℝ) - ((2 : Fin 3).1 : ℝ)) *
        ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv (k - 1 + 1) ur s| := by
    rw [← intervalIntegral_eq_setIntegral_Ioo' hh0.le,
      ← intervalIntegral_eq_setIntegral_Ioo' hh0.le, hid_ur]
    exact hrem_ur
  have hdec_r : ∀ x ∈ Ioo (0 : ℝ) 1, ur x = rr x + gr x := fun x hx ↦ by
    have hx1 : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [ur, gr, rr]; rw [hdec x hx, hdec (1 - x) hx1]; ring
  have hcore := abs_trace_from_decomp_core (j := 2) (n := k - 1) hur hgr
    hdec_r hh0 hh1 hrem_ur'
  have hgr2 : iteratedDeriv (2 : Fin 3).1 gr 0 =
      iteratedDeriv 2 g 1 - α * iteratedDeriv 2 g 0 := by
    change iteratedDeriv 2 gr 0 = _; rw [hder_rel g hg 2 0, sub_zero]; norm_num
  have hIoo_sub : Ioo (0 : ℝ) h ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith)
  have hr₀_0_i : IntegrableOn (fun x ↦ |r₀ x|) (Ioo (0 : ℝ) h) volume := by
    rw [integrableOn_congr_fun (fun x hx ↦ congrArg abs
      (show r₀ x = u x - g x from by linarith [hdec x (hIoo_sub hx)])) measurableSet_Ioo]
    exact (hu.continuous.sub hg.continuous).abs.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hr₀_1_i : IntegrableOn (fun x ↦ |r₀ (1 - x)|) (Ioo (0 : ℝ) h) volume := by
    rw [integrableOn_congr_fun (fun x hx ↦ congrArg abs
      (show r₀ (1 - x) = u (1 - x) - g (1 - x) from by
        linarith [hdec (1 - x) ⟨by linarith [(hIoo_sub hx).2], by linarith [(hIoo_sub hx).1]⟩]))
      measurableSet_Ioo]
    exact (((hu.comp (contDiff_const.sub contDiff_id)).continuous.sub
      (hg.comp (contDiff_const.sub contDiff_id)).continuous).abs.continuousOn.integrableOn_Icc
      |> fun hm ↦ hm.mono_set Ioo_subset_Icc_self)
  have hrr_i : IntegrableOn (fun x ↦ |rr x|) (Ioo (0 : ℝ) h) volume := by
    rw [integrableOn_congr_fun (fun x hx ↦ congrArg abs (show rr x = ur x - gr x from by
      linarith [hdec_r x (hIoo_sub hx)])) measurableSet_Ioo]
    exact (hur.continuous.sub hgr.continuous).abs.continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hrr_le : ∫ x in Ioo (0 : ℝ) h, |rr x| ≤
      (∫ x in Ioo (1 - h) 1, |r₀ x|) + |α| * ∫ x in Ioo (0 : ℝ) h, |r₀ x| := by
    have h2 : ∫ x in Ioo (0 : ℝ) h, |rr x| ≤
        (∫ x in Ioo (0 : ℝ) h, |r₀ (1 - x)|) + |α| * ∫ x in Ioo (0 : ℝ) h, |r₀ x| := by
      rw [← integral_const_mul, ← integral_add hr₀_1_i (hr₀_0_i.const_mul |α|)]
      refine setIntegral_mono_on hrr_i (hr₀_1_i.add (hr₀_0_i.const_mul |α|)) measurableSet_Ioo
        fun x _ ↦ ?_
      dsimp only [rr]; rw [← abs_mul]; exact abs_sub _ _
    rwa [setIntegral_abs_reflect r₀ h] at h2
  have hsub_der_int : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ),
      ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv m (fun y ↦ f (1 - y) - α * f y) s| ≤
        (∫ s in Ioo (1 - h) 1, |iteratedDeriv m f s|) +
          |α| * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv m f s| := fun f hf m ↦ by
    have hm_le : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hc1 : Continuous fun s : ℝ ↦ |iteratedDeriv m f (1 - s)| :=
      ((hf.continuous_iteratedDeriv m hm_le).comp (continuous_const.sub continuous_id)).abs
    have hc2 : Continuous fun s : ℝ ↦ |iteratedDeriv m f s| :=
      (hf.continuous_iteratedDeriv m hm_le).abs
    have hcL : Continuous fun s : ℝ ↦ |iteratedDeriv m (fun y ↦ f (1 - y) - α * f y) s| :=
      (((hf.comp (contDiff_const.sub contDiff_id)).sub
        (contDiff_const.mul hf)).continuous_iteratedDeriv m hm_le).abs
    have h1 : ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv m (fun y ↦ f (1 - y) - α * f y) s| ≤
        (∫ s in Ioo (0 : ℝ) h, |iteratedDeriv m f (1 - s)|) +
          |α| * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv m f s| := by
      rw [← integral_const_mul, ← integral_add
        (hc1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hc2.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul |α|)]
      refine setIntegral_mono_on (hcL.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((hc1.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
          ((hc2.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul |α|))
        measurableSet_Ioo fun s _ ↦ ?_
      rw [hder_rel f hf m s]
      calc |(-1 : ℝ) ^ m * iteratedDeriv m f (1 - s) - α * iteratedDeriv m f s|
          ≤ |(-1 : ℝ) ^ m * iteratedDeriv m f (1 - s)| + |α * iteratedDeriv m f s| := abs_sub _ _
        _ = |iteratedDeriv m f (1 - s)| + |α| * |iteratedDeriv m f s| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
    exact h1.trans_eq (by rw [setIntegral_abs_reflect (iteratedDeriv m f) h])
  change h ^ (((2 : Fin 3).1 : ℝ) + 1 / 2) * |iteratedDeriv (2 : Fin 3).1 gr 0| ≤ _ at hcore
  rw [hgr2, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hcore
  have h5 : ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 gr s| ≤
      (∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g s|) +
        |α| * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g s| := hsub_der_int g hg 5
  have hk_d : ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k ur s| ≤
      (∫ s in Ioo (1 - h) 1, |iteratedDeriv k u s|) +
        |α| * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k u s| := hsub_der_int u hu k
  have hdp : (0 : ℝ) ≤ dualPolyBound := dualPolyBound_nonneg
  have hrp : (0 : ℝ) ≤ h ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hh0.le _
  have hrp5 : (0 : ℝ) ≤ h ^ (5 : ℝ) := Real.rpow_nonneg hh0.le _
  have hrpk : (0 : ℝ) ≤ h ^ (k : ℝ) := Real.rpow_nonneg hh0.le _
  calc h ^ ((2 : ℝ) + 1 / 2) * |iteratedDeriv 2 g 1 - α * iteratedDeriv 2 g 0|
      ≤ dualPolyBound * (h ^ (-(1 / 2 : ℝ)) * ∫ x in Ioo (0 : ℝ) h, |rr x|) +
          dualPolyBound * h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
            ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 gr s|) +
          dualPolyBound * h ^ (k : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
            ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k ur s|) := by
          simpa using hcore
    _ ≤ dualPolyBound * (h ^ (-(1 / 2 : ℝ)) *
            ((∫ x in Ioo (1 - h) 1, |r₀ x|) + |α| * ∫ x in Ioo (0 : ℝ) h, |r₀ x|)) +
          dualPolyBound * h ^ (5 : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
            ((∫ s in Ioo (1 - h) 1, |iteratedDeriv 5 g s|) +
              |α| * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv 5 g s|)) +
          dualPolyBound * h ^ (k : ℝ) * (h ^ (-(1 / 2 : ℝ)) *
            ((∫ s in Ioo (1 - h) 1, |iteratedDeriv k u s|) +
              |α| * ∫ s in Ioo (0 : ℝ) h, |iteratedDeriv k u s|)) := by gcongr
    _ = _ := by ring

/-! ### 3. Cauchy–Schwarz Average and Multiplicative Haar Hardy Bounds -/

private lemma rpow_neg_half_mul_setIntegral_abs_le_norm_l2 {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) {s : Set ℝ} (hs_sub : s ⊆ Ioo (0 : ℝ) 1)
    {h : ℝ} (hh0 : 0 < h) (hvol : volume s = ENNReal.ofReal h) :
    h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |f x| ≤
      (eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by
  let μ := volume.restrict s
  have hfa' : MemLp f 2 μ := hf.mono_measure (Measure.restrict_mono hs_sub le_rfl)
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hfa'.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, hvol,
    show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 by norm_num] at hle
  have h1_eq : eLpNorm f 1 μ = ENNReal.ofReal (∫ x in s, |f x|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfa'.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hfa'.integrable one_le_two).abs.aestronglyMeasurable]
    have hlt : ∫⁻ x, ENNReal.ofReal |f x| ∂μ < ⊤ := by
      have hcon : ∫⁻ x, ENNReal.ofReal |f x| ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
        lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal_abs (f x)).symm
      rw [hcon, ← eLpNorm_one_eq_lintegral_eNorm hfa'.aestronglyMeasurable]
      exact (hfa'.mono_exponent one_le_two).eLpNorm_lt_top
    rw [ENNReal.ofReal_toReal hlt.ne]
    exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (f x)
  have h1_le : ∫ x in s, |f x| ≤ (eLpNorm f 2 μ).toReal * h ^ (1 / 2 : ℝ) := by
    rw [h1_eq, ENNReal.ofReal_rpow_of_pos hh0, ← ENNReal.ofReal_toReal hfa'.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg hh0.le _))).mp hle
  have hmono : (eLpNorm f 2 μ).toReal ≤ (eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1))).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_mono_measure f (Measure.restrict_mono hs_sub le_rfl))
  calc h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |f x|
      ≤ h ^ (-(1 / 2 : ℝ)) * ((eLpNorm f 2 μ).toReal * h ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg hh0.le _)
    _ = (eLpNorm f 2 μ).toReal * (h ^ (-(1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ)) := by ring
    _ = (eLpNorm f 2 μ).toReal := by
          rw [← Real.rpow_add hh0, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1))).toReal := hmono

/-- Cauchy–Schwarz `L¹` average bound `h^(-1/2) ∫_s |f| ≤ ‖f‖_{L²(I)}` for `f ∈ L²(I)`. -/
theorem rpow_neg_half_mul_setIntegral_l2Space_le (f : L2Space) {s : Set ℝ}
    (hs_sub : s ⊆ Ioo (0 : ℝ) 1) {h : ℝ} (hh0 : 0 < h) (hvol : volume s = ENNReal.ofReal h) :
    h ^ (-(1 / 2 : ℝ)) * ∫ x in s, |f x| ≤ ‖f‖ := by
  have hm := rpow_neg_half_mul_setIntegral_abs_le_norm_l2 (Lp.memLp f) hs_sub hh0 hvol
  exact hm.trans_eq (Lp.norm_def f).symm

/-- Multiplicative Haar `L²` Hardy bound at the left boundary `x ∈ (0, (1/3) t^(1/5))`. -/
theorem eLpNorm_hardy_Ioo_le {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    eLpNorm (fun t : ℝ ↦
      if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |φ s|
      else 0) 2 TauCeti.multHaar ≤
      ENNReal.ofReal (2 * Real.sqrt 5) * eLpNorm φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let ψ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun s ↦ s * |φ s|
  have hψ_meas_Ioi : AEStronglyMeasurable ψ (volume.restrict (Ioi (0 : ℝ))) := by
    have heq : ψ = (Ioo (0 : ℝ) 1).indicator ψ := by
      ext s; by_cases hs : s ∈ Ioo (0 : ℝ) 1 <;> simp [ψ, hs]
    rw [heq, aestronglyMeasurable_indicator_iff measurableSet_Ioo, Measure.restrict_restrict
      measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact (continuous_id.aestronglyMeasurable.mul hφ.aestronglyMeasurable.norm).indicator
      measurableSet_Ioo
  let F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (ψ s)
  have hF_ae : AEMeasurable F TauCeti.multHaar := by
    rw [TauCeti.multHaar_def]
    exact (ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
      hψ_meas_Ioi.aemeasurable).mono_ac (withDensity_absolutelyContinuous _ _)
  let H : ℝ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) * ∫⁻ s in Ioc 0 u, F s ∂TauCeti.multHaar
  have hhardy := TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le
    (q := 2) one_le_two (by norm_num : (0 : ℝ) < 1 / 2) hF_ae
  have hH_aesm : AEStronglyMeasurable H TauCeti.multHaar :=
    ((by fun_prop : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ (-(1 / 2 : ℝ)))).mul
      (Monotone.measurable fun _ _ hu ↦
        lintegral_mono_set (Ioc_subset_Ioc_right hu))).aestronglyMeasurable
  let H₃ : ℝ → ℝ≥0∞ := fun u ↦ H ((1 / 3 : ℝ) * u)
  have hH₃_eq : eLpNorm H₃ 2 TauCeti.multHaar = eLpNorm H 2 TauCeti.multHaar := by
    have hm : AEStronglyMeasurable H (TauCeti.multHaar.map (fun u ↦ (1 / 3 : ℝ) * u)) := by
      rw [TauCeti.map_multHaar_mul_left (by norm_num)]; exact hH_aesm
    calc eLpNorm H₃ 2 TauCeti.multHaar
        = eLpNorm H 2 (TauCeti.multHaar.map (fun u ↦ (1 / 3 : ℝ) * u)) :=
          (eLpNorm_map_measure hm (measurable_const_mul _).aemeasurable).symm
      _ = eLpNorm H 2 TauCeti.multHaar := by rw [TauCeti.map_multHaar_mul_left (by norm_num)]
  have hH₃_aesm : AEStronglyMeasurable H₃ TauCeti.multHaar :=
    ((by fun_prop : Measurable fun u : ℝ ↦
      ENNReal.ofReal (((1 / 3 : ℝ) * u) ^ (-(1 / 2 : ℝ)))).mul
      (Monotone.measurable fun _ _ hu ↦
        lintegral_mono_set (Ioc_subset_Ioc_right (by linarith)))).aestronglyMeasurable
  have hrpow := TauCeti.eLpNorm_rpow_multHaar (lam := (1 / 5 : ℝ)) (by norm_num) (q := 2)
    (by norm_num) hH₃_aesm
  have hrpow_c : |(1 / 5 : ℝ)| ^ (-(2 : ℝ≥0∞).toReal⁻¹) = Real.sqrt 5 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      show (1 / 5 : ℝ) ^ (-(2 : ℝ)⁻¹) = (5 : ℝ)⁻¹ ^ (-(2 : ℝ)⁻¹) by norm_num,
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, one_div]
  rw [hrpow_c] at hrpow
  have hrhs_eq : eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * F s) 2
      TauCeti.multHaar = eLpNorm φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    let g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * F s
    have hg_meas : AEMeasurable g TauCeti.multHaar :=
      (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)))).aemeasurable.mul
        hF_ae
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hφ.aestronglyMeasurable]
    congr 1; simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
    have hg_oi : AEMeasurable (fun a : ℝ ↦ g a ^ (2 : ℝ)) (volume.restrict (Ioi (0 : ℝ))) :=
      ((by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)))).aemeasurable.mul
        (ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
          hψ_meas_Ioi.aemeasurable)).pow_const (2 : ℝ)
    rw [TauCeti.multHaar_def, lintegral_withDensity_eq_lintegral_mul₀
      (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal s⁻¹).aemeasurable hg_oi,
      ← setLIntegral_eq_of_support_subset (s := Ioo (0 : ℝ) 1) (μ := volume.restrict (Ioi 0))
        fun s hs ↦ by
          by_contra hns; apply hs
          simp only [Pi.mul_apply, g, F, ψ, Set.indicator_of_notMem hns, ENNReal.ofReal_zero,
            mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), mul_zero],
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    have hg_s : g s = ENNReal.ofReal (s ^ (1 / 2 : ℝ) * |φ s|) := by
      dsimp only [g, F, ψ]
      rw [Set.indicator_of_mem hs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
      congr 1; rw [← mul_assoc, ← Real.rpow_add_one hs0.ne']; congr 2; norm_num
    have hsq : ENNReal.ofReal (s ^ (1 / 2 : ℝ) * |φ s|) ^ (2 : ℝ) =
        ENNReal.ofReal (s * |φ s| ^ 2) := by
      have hh : (s ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ^ (2 : ℕ) = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (mul_nonneg (Real.rpow_nonneg hs0.le _) (abs_nonneg _)) 2, mul_pow]
      exact congrArg ENNReal.ofReal (by rw [hh])
    rw [Pi.mul_apply, hg_s, hsq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs0.le),
      ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _) 2, Real.eNorm_eq_ofReal_abs]
  let lhs : ℝ → ℝ := fun t ↦
    if t ∈ Ioo (0 : ℝ) 1 then
      ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |φ s|
    else 0
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hi_Ioo : IntegrableOn (fun s : ℝ ↦ |φ s|) (Ioo 0 1) volume :=
    (hφ.integrable one_le_two).abs
  have hlhs_meas : Measurable lhs := by
    let G : ℝ → ℝ := fun u ↦ ∫ s in Ioo (0 : ℝ) (min u 1), |φ s|
    have hG_mono : Monotone G := fun u₁ u₂ hu ↦ setIntegral_mono_set
      (hi_Ioo.mono_set (Ioo_subset_Ioo_right (min_le_right _ _)))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun _ hs ↦ Ioo_subset_Ioo_right (min_le_min_right 1 hu) hs)
    have heq : lhs = fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) * G ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ))
      else 0 := funext fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have hle1 : (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ) ≤ 1 := by
          have : t ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num); linarith
        dsimp only [lhs, G]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim, min_eq_left hle1]
      · dsimp only [lhs]; rw [ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim,
          ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim]
    rw [heq]; exact Measurable.ite measurableSet_Ioo
      ((by fun_prop : Measurable fun t : ℝ ↦ ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ))).mul
        (hG_mono.measurable.comp (by fun_prop))) measurable_const
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖lhs t‖ₑ ≤ H₃ (t ^ (1 / 5 : ℝ)) := fun t ht ↦ by
    let h := (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)
    have hh0 : 0 < h := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _)
    have hh1 : h < 1 := by
      have : t ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by norm_num)
      change (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ) < 1; linarith
    have hnonneg : 0 ≤ h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |φ s| :=
      mul_nonneg (Real.rpow_nonneg hh0.le _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
    have hlhs_t : lhs t = h ^ (-(1 / 2 : ℝ)) * ∫ s in Ioo (0 : ℝ) h, |φ s| := by
      dsimp only [lhs, h]; rw [ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim]
    rw [hlhs_t, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg,
      ENNReal.ofReal_mul (Real.rpow_nonneg hh0.le _)]
    have hle_int : ENNReal.ofReal (∫ s in Ioo (0 : ℝ) h, |φ s|) ≤
        ∫⁻ s in Ioc 0 h, F s ∂TauCeti.multHaar := by
      have hint_eq : ∫⁻ s in Ioc 0 h, F s ∂TauCeti.multHaar =
          ∫⁻ s in Ioo (0 : ℝ) h, ENNReal.ofReal |φ s| ∂volume := by
        have hF_oi : AEMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
          ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable hψ_meas_Ioi.aemeasurable
        rw [TauCeti.multHaar_def, setLIntegral_withDensity_eq_lintegral_mul₀
            (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal s⁻¹).aemeasurable hF_oi
            measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi le_rfl)),
          ← setLIntegral_congr Ioo_ae_eq_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hh1⟩
        simp only [Pi.mul_apply, F, ψ, Set.indicator_of_mem hs1]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.1.le), ← mul_assoc, inv_mul_cancel₀ hs.1.ne',
          one_mul]
      rw [hint_eq, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦
        abs_nonneg _) (hi_Ioo.mono_set (Ioo_subset_Ioo_right hh1.le)).aestronglyMeasurable]
      exact ENNReal.ofReal_toReal_le
    exact mul_le_mul_right hle_int _
  have hle_all : eLpNorm lhs 2 TauCeti.multHaar ≤ eLpNorm (fun t ↦ H₃ (t ^ (1 / 5 : ℝ))) 2
      TauCeti.multHaar := by
    refine eLpNorm_mono_eNorm_ae hlhs_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact hpt t ht
    · have hl0 : lhs t = 0 := by dsimp only [lhs]; rw [ite_eq_right_iff.mpr fun hn ↦ (ht hn).elim]
      rw [hl0, eNorm_zero]; exact bot_le
  refine hle_all.trans ?_; rw [hrpow, hH₃_eq, ← hrhs_eq]
  calc ENNReal.ofReal (Real.sqrt 5) * eLpNorm H 2 TauCeti.multHaar
      ≤ ENNReal.ofReal (Real.sqrt 5) * (ENNReal.ofReal (1 / 2 : ℝ)⁻¹ *
          eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * F s) 2 TauCeti.multHaar) :=
          mul_le_mul_right hhardy _
    _ = ENNReal.ofReal (2 * Real.sqrt 5) *
          eLpNorm (fun s ↦ ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * F s) 2 TauCeti.multHaar := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 5)]; congr 2; norm_num; ring

/-- Multiplicative Haar `L²` Hardy bound at the right boundary `x ∈ (1 - (1/3) t^(1/5), 1)`. -/
theorem eLpNorm_hardy_Ioo_reflect_le {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    eLpNorm (fun t : ℝ ↦
      if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) 1, |φ s|
      else 0) 2 TauCeti.multHaar ≤
      ENNReal.ofReal (2 * Real.sqrt 5) * eLpNorm φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let φ_r : ℝ → ℝ := fun y ↦ φ (1 - y)
  have hmp : MeasurePreserving (fun y : ℝ ↦ 1 - y)
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hpre : (fun y : ℝ ↦ 1 - y) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro hy <;> constructor <;>
        linarith [hy.1, hy.2]
    have heq := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage_emb
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding (Ioo (0 : ℝ) 1)
    simpa only [hpre] using heq
  have hmain := eLpNorm_hardy_Ioo_le (hφ.comp_measurePreserving hmp)
  rw [eLpNorm_comp_measurePreserving hφ.aestronglyMeasurable hmp] at hmain
  have hcongr : (fun t : ℝ ↦
      if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (1 - (1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) 1, |φ s|
      else 0) = fun t : ℝ ↦
      if t ∈ Ioo (0 : ℝ) 1 then
        ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          ∫ s in Ioo (0 : ℝ) ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ)), |φ_r s|
      else 0 := funext fun t ↦ by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, ↓reduceIte]; congr 1
      exact (setIntegral_abs_reflect φ ((1 / 3 : ℝ) * t ^ (1 / 5 : ℝ))).symm
    · simp [ht]
  rw [hcongr]; exact hmain

end Papers.arxiv_2205_12200
