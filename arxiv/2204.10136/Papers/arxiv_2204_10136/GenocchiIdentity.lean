module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On a curious integer
   sequence", arXiv:2204.10136v1, https://arxiv.org/abs/2204.10136. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10136.Sequence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Genocchi--Stirling Representation and Integrality of the Sequence

This module formalizes Theorem 2.1 and Corollary 2.4 of Bakir Farhi's paper *On a curious
integer sequence* (`arXiv:2204.10136v1`):

1. **Analytic and formal series composition ($f = -g \circ h$)**: for
   $f(x) = \frac{-2\log(1-x)}{2-x}$, $g(x) = \frac{2x}{e^x + 1}$, and $h(x) = \log(1-x)$ with
   $h(0) = 0$, both the analytic series substitution on $\lvert x \rvert < 1 - e^{-\pi}$ and the
   formal power series identity $\widehat{\mathcal{E}}(a) = -G(\log(1 - X))$ over any commutative
   $\mathbb{Q}$-algebra $A$.
2. **Theorem 2.1**: $a_n = (-1)^{n-1} \sum_{k=0}^n G_k s(n, k)$ for all $n \in \mathbb{N}$.
3. **Corollary 2.4**: every term $a_n$ ($n \in \mathbb{N}$) is an integer, packaged via `aInt`.

## Main declarations

- `Papers.arxiv_2204_10136.farhiF`, `Papers.arxiv_2204_10136.farhiG`,
  `Papers.arxiv_2204_10136.farhiH`, `Papers.arxiv_2204_10136.farhiF_eq_neg_farhiG_comp_farhiH`:
  auxiliary analytic functions $f = -g \circ h$ in the proof of Theorem 2.1
- `Papers.arxiv_2204_10136.hasSum_farhiF_eq_neg_genocchi_log_one_sub`,
  `Papers.arxiv_2204_10136.hasSum_farhiF_eq_double_sum_genocchi_stirlingFirst`:
  analytic series expansion $f(x) = -\sum_{k=0}^\infty G_k \frac{\log^k(1-x)}{k!}$ and swapped
  double-series expansion on $\lvert x \rvert < 1 - e^{-\pi}$
- `Papers.arxiv_2204_10136.aEgf_eq_neg_genocchi_subst_log_neg_X`: formal power series identity
  $\widehat{\mathcal{E}}(a) = -G(\log(1 - X))$
- `Papers.arxiv_2204_10136.aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst`: Theorem 2.1
  expressing $a_n = (-1)^{n-1} \sum_{k=0}^n G_k s(n, k)$
- `Papers.arxiv_2204_10136.aSeq_is_integer`, `Papers.arxiv_2204_10136.aInt`,
  `Papers.arxiv_2204_10136.aInt_cast`: Corollary 2.4 establishing $a_n \in \mathbb{Z}$ for all
  $n \in \mathbb{N}$

## Source correspondence

- `main.tex` (`arXiv:2204.10136v1`):
  - Proof of Theorem 2.1, Eq. (2.4) (`main.tex:185-193`): `farhiF`, `farhiG`, `farhiH`,
    `farhiH_zero`, `farhiF_eq_neg_farhiG_comp_farhiH`,
    `hasSum_farhiF_eq_neg_genocchi_log_one_sub`,
    `hasSum_farhiF_eq_double_sum_genocchi_stirlingFirst`, `aEgf_eq_neg_genocchi_subst_log_neg_X`
  - Theorem 2.1, Eq. (2.1) (`main.tex:132-137`):
    `aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst`,
    `aSeq_eq_intCast_neg_one_pow_mul_sum_genocchiInt_stirlingFirst`
  - Corollary 2.4 (`main.tex:213-215`): `aSeq_is_integer`, `aInt`, `aInt_def`, `aSeq_den_eq_one`,
    `aInt_cast`, `aInt_zero`, `aInt_eq_neg_one_pow_mul_sum_genocchiInt_stirlingFirst`, `aInt_pos`
-/

public section

namespace Papers.arxiv_2204_10136

open Finset
open scoped PowerSeries

/-! ### Analytic composition $f = -g \circ h$ in the proof of Theorem 2.1 -/

section AnalyticComposition

/-- Auxiliary function $f(x) = \frac{-2\log(1-x)}{2-x}$ in the proof of Theorem 2.1. -/
noncomputable def farhiF (x : ℝ) : ℝ := -2 * Real.log (1 - x) / (2 - x)

/-- Definitional unfolding of `farhiF`. -/
theorem farhiF_def (x : ℝ) : farhiF x = -2 * Real.log (1 - x) / (2 - x) := by rw [farhiF]

/-- Auxiliary function $g(x) = \frac{2x}{e^x + 1}$ in the proof of Theorem 2.1. -/
noncomputable def farhiG (x : ℝ) : ℝ := 2 * x / (Real.exp x + 1)

/-- Definitional unfolding of `farhiG`. -/
theorem farhiG_def (x : ℝ) : farhiG x = 2 * x / (Real.exp x + 1) := by rw [farhiG]

/-- Auxiliary function $h(x) = \log(1 - x)$ in the proof of Theorem 2.1. -/
noncomputable def farhiH (x : ℝ) : ℝ := Real.log (1 - x)

/-- Definitional unfolding of `farhiH`. -/
theorem farhiH_def (x : ℝ) : farhiH x = Real.log (1 - x) := by rw [farhiH]

/-- Vanishing at the origin: $h(0) = \log(1) = 0$. -/
@[simp, grind =] theorem farhiH_zero : farhiH 0 = 0 := by simp [farhiH_def]

/-- Functional composition identity $f(x) = -g(h(x))$ for every $x < 1$. -/
theorem farhiF_eq_neg_farhiG_comp_farhiH {x : ℝ} (hx : x < 1) :
    farhiF x = -(farhiG (farhiH x)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  rw [farhiF_def, farhiG_def, farhiH_def, Real.exp_log h1x]
  have h2x : (2 : ℝ) - x ≠ 0 := by linarith
  have h1x1 : 1 - x + 1 ≠ 0 := by linarith
  field_simp [h2x, h1x1]
  ring

/-- Radius-of-convergence bound: for $\lvert x \rvert < 1 - e^{-\pi}$, we have
$\lvert \log(1 - x) \rvert < \pi$. -/
theorem abs_log_one_sub_lt_pi {x : ℝ} (hx : |x| < 1 - Real.exp (-Real.pi)) :
    |Real.log (1 - x)| < Real.pi := by
  have hx_bounds := abs_lt.mp hx
  have h_low : Real.exp (-Real.pi) < 1 - x := by linarith
  have hpos : 0 < 1 - x := lt_trans (Real.exp_pos _) h_low
  have h_epos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have h_high : 1 - x < Real.exp Real.pi := by
    have hlt2 : 1 - x < 2 := by linarith
    have he3 : (2 : ℝ) < Real.exp 3 := by
      have h1 := Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)
      linarith
    exact lt_trans (lt_trans hlt2 he3) (Real.exp_lt_exp.mpr Real.pi_gt_three)
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · have h := Real.log_lt_log (Real.exp_pos _) h_low
    rwa [Real.log_exp] at h
  · have h := Real.log_lt_log hpos h_high
    rwa [Real.log_exp] at h

/-- Intermediate expansion Eq. (2.4) (`main.tex:191-193`) in the proof of Theorem 2.1: for
$\lvert x \rvert < 1 - e^{-\pi}$,
$f(x) = -\sum_{k=0}^\infty G_k \frac{\log^k(1 - x)}{k!}$. -/
theorem hasSum_farhiF_eq_neg_genocchi_log_one_sub {x : ℝ}
    (hx : |x| < 1 - Real.exp (-Real.pi)) :
    HasSum (fun k : ℕ ↦ -((genocchiNumber k : ℝ) * Real.log (1 - x) ^ k / (k.factorial : ℝ)))
      (farhiF x) := by
  have h_epos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have hx1 : x < 1 := by linarith [(abs_lt.mp hx).2]
  rw [farhiF_eq_neg_farhiG_comp_farhiH hx1, farhiG_def, farhiH_def]
  exact (hasSum_genocchiNumber_mul_pow_div_factorial (abs_log_one_sub_lt_pi hx)).neg

/-- Swapped double-series identity in the proof of Theorem 2.1: for
$\lvert x \rvert < 1 - e^{-\pi}$,
$\sum_{n=0}^\infty \left[(-1)^{n-1} \sum_{k=0}^n G_k s(n, k)\right] \frac{x^n}{n!} = f(x)$. -/
theorem hasSum_farhiF_eq_double_sum_genocchi_stirlingFirst {x : ℝ}
    (hx : |x| < 1 - Real.exp (-Real.pi)) :
    HasSum
      (fun n : ℕ ↦
        ((-1 : ℝ) ^ (n - 1) *
          ∑ k ∈ Finset.range (n + 1),
            (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
          x ^ n / (n.factorial : ℝ))
      (farhiF x) := by
  have h_epos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have hx_lt_one : |x| < 1 := by linarith
  have hnegx : |-x| < 1 := by rwa [abs_neg]
  have habs_x : |(|x|)| < 1 := by rwa [abs_abs]
  have h_neg_log_abs : -Real.log (1 - |x|) < Real.pi := by
    have h_low : Real.exp (-Real.pi) < 1 - |x| := by linarith
    have h := Real.log_lt_log (Real.exp_pos _) h_low
    rw [Real.log_exp] at h
    linarith
  have h_neg_log_nonneg : 0 ≤ -Real.log (1 - |x|) := by
    have h1 : 1 - |x| ≤ 1 := by linarith [abs_nonneg x]
    have h0 : 0 < 1 - |x| := by linarith
    linarith [Real.log_nonpos h0.le h1]
  have h_outer_abs : Summable
      (fun k : ℕ ↦ |(genocchiNumber k : ℝ)| * (-Real.log (1 - |x|)) ^ k / (k.factorial : ℝ)) := by
    have hs := (hasSum_genocchiNumber_mul_pow_div_factorial
      (x := -Real.log (1 - |x|)) (by rwa [abs_of_nonneg h_neg_log_nonneg])).summable.abs
    refine hs.congr fun k ↦ ?_
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg h_neg_log_nonneg, Nat.abs_cast]
  have h_col_majorant : ∀ k : ℕ,
      (∑' n : ℕ, |(Nat.signedStirlingFirst n k : ℝ)| * |x| ^ n / (n.factorial : ℝ)) =
        (-Real.log (1 - |x|)) ^ k / (k.factorial : ℝ) := by
    intro k
    have hs := (Real.hasSum_signedStirlingFirst_div_factorial k
      (t := -|x|) (by rwa [abs_neg])).mul_left ((-1 : ℝ) ^ k)
    have hterm :
        (fun n : ℕ ↦
          (-1 : ℝ) ^ k * ((Nat.signedStirlingFirst n k : ℝ) * (-|x|) ^ n / (n.factorial : ℝ))) =
        fun n : ℕ ↦ |(Nat.signedStirlingFirst n k : ℝ)| * |x| ^ n / (n.factorial : ℝ) := by
      funext n
      rw [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      by_cases hkn : k ≤ n
      · have h1 : (-1 : ℝ) ^ k * (((-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ)) *
            (-|x|) ^ n / (n.factorial : ℝ)) =
            ((-1 : ℝ) ^ (k + (n - k)) * (-1 : ℝ) ^ n) *
              ((Nat.stirlingFirst n k : ℝ) * |x| ^ n / (n.factorial : ℝ)) := by
          rw [pow_add, neg_eq_neg_one_mul |x|, mul_pow]
          ring
        have h2 : k + (n - k) = n := Nat.add_sub_cancel' hkn
        have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [h1, h2, hsign, one_mul]
      · have hnk : n < k := by omega
        simp [Nat.stirlingFirst_eq_zero_of_lt hnk]
    rw [hterm] at hs
    have hlim : (-1 : ℝ) ^ k * (Real.log (1 + -|x|) ^ k / (k.factorial : ℝ)) =
        (-Real.log (1 - |x|)) ^ k / (k.factorial : ℝ) := by
      rw [← sub_eq_add_neg, neg_eq_neg_one_mul (Real.log (1 - |x|)), mul_pow]
      ring
    exact hs.tsum_eq.trans hlim
  let F : ℕ → ℕ → ℝ := fun k n ↦
    -((genocchiNumber k : ℝ) * ((Nat.signedStirlingFirst n k : ℝ) * (-x) ^ n / (n.factorial : ℝ)))
  have h_row_norm : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖F k n‖) := fun k ↦ by
    have hs := (Real.hasSum_signedStirlingFirst_div_factorial k hnegx).summable.abs
    refine (hs.mul_left |(genocchiNumber k : ℝ)|).congr fun n ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
  have h_outer_norm : Summable (fun k ↦ ∑' n : ℕ, ‖F k n‖) := by
    refine h_outer_abs.congr fun k ↦ ?_
    have heq : (∑' n : ℕ, ‖F k n‖) =
        |(genocchiNumber k : ℝ)| *
          ∑' n : ℕ, |(Nat.signedStirlingFirst n k : ℝ)| * |x| ^ n / (n.factorial : ℝ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
    rw [heq, h_col_majorant k, mul_div_assoc']
  have h_prod_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨h_row_norm, h_outer_norm⟩
  have h_prod : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2) := h_prod_norm.of_norm
  have h_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F k n)
      (-((genocchiNumber k : ℝ) * Real.log (1 - x) ^ k / (k.factorial : ℝ))) := fun k ↦ by
    have hs := (Real.hasSum_signedStirlingFirst_div_factorial k hnegx).mul_left
      (-(genocchiNumber k : ℝ))
    have hfun :
        (fun n : ℕ ↦ -(genocchiNumber k : ℝ) *
          ((Nat.signedStirlingFirst n k : ℝ) * (-x) ^ n / (n.factorial : ℝ))) =
        fun n : ℕ ↦ F k n := by
      funext n
      dsimp only [F]
      ring
    have hval : -(genocchiNumber k : ℝ) * (Real.log (1 + -x) ^ k / (k.factorial : ℝ)) =
        -((genocchiNumber k : ℝ) * Real.log (1 - x) ^ k / (k.factorial : ℝ)) := by
      rw [← sub_eq_add_neg]
      ring
    rw [hfun, hval] at hs
    exact hs
  have h_col : ∀ n : ℕ, HasSum (fun k : ℕ ↦ F k n)
      (((-1 : ℝ) ^ (n - 1) *
        ∑ k ∈ Finset.range (n + 1),
          (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
        x ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hfinite : (∑ k ∈ Finset.range (n + 1), F k n) =
        ((-1 : ℝ) ^ (n - 1) *
          ∑ k ∈ Finset.range (n + 1),
            (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
          x ^ n / (n.factorial : ℝ) := by
      cases n with
      | zero =>
        simp [F]
      | succ m =>
        rw [Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [F]
        rw [neg_eq_neg_one_mul x, mul_pow, pow_succ']
        ring
    rw [← hfinite]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnk : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [F, Nat.signedStirlingFirst_eq_zero_of_lt hnk]
  have hcomm := h_prod.tsum_comm' (fun k ↦ (h_row k).summable) (fun n ↦ (h_col n).summable)
  have hsum_row : (∑' k : ℕ, ∑' n : ℕ, F k n) = farhiF x := by
    rw [tsum_congr fun k ↦ (h_row k).tsum_eq]
    exact (hasSum_farhiF_eq_neg_genocchi_log_one_sub hx).tsum_eq
  have hsum_col :
      (∑' n : ℕ, ∑' k : ℕ, F k n) =
        ∑' n : ℕ,
          ((-1 : ℝ) ^ (n - 1) *
            ∑ k ∈ Finset.range (n + 1),
              (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
            x ^ n / (n.factorial : ℝ) :=
    tsum_congr fun n ↦ (h_col n).tsum_eq
  have hsumm_col : Summable
      (fun n : ℕ ↦
        ((-1 : ℝ) ^ (n - 1) *
          ∑ k ∈ Finset.range (n + 1),
            (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
          x ^ n / (n.factorial : ℝ)) :=
    (h_prod.prod_symm.prod).congr fun n ↦ (h_col n).tsum_eq
  have htsum_eq :
      (∑' n : ℕ,
        ((-1 : ℝ) ^ (n - 1) *
          ∑ k ∈ Finset.range (n + 1),
            (genocchiNumber k : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
          x ^ n / (n.factorial : ℝ)) = farhiF x := by
    rw [← hsum_col, hcomm, hsum_row]
  exact htsum_eq ▸ hsumm_col.hasSum

end AnalyticComposition

/-! ### Formal power series composition, Theorem 2.1, and Corollary 2.4 -/

section TheoremOneAndIntegrality

private lemma hasSubst_neg_X (A : Type*) [CommRing A] :
    PowerSeries.HasSubst (-PowerSeries.X : A⟦X⟧) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  rw [← PowerSeries.constantCoeff_eq, map_neg, PowerSeries.constantCoeff_X, neg_zero]

private lemma hasSubst_log_neg_X (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.HasSubst ((PowerSeries.log A).subst (-PowerSeries.X : A⟦X⟧)) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero ?_
  have h0 : MvPowerSeries.constantCoeff (-PowerSeries.X : A⟦X⟧) = 0 := by
    rw [← PowerSeries.constantCoeff_eq, map_neg, PowerSeries.constantCoeff_X, neg_zero]
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, PowerSeries.constantCoeff_log,
    map_zero]

/-- Formal exponential generating identity $\widehat{\mathcal{E}}(a) = -G(\log(1 - X))$ over any
commutative $\mathbb{Q}$-algebra $A$. -/
theorem aEgf_eq_neg_genocchi_subst_log_neg_X (A : Type*) [CommRing A] [Algebra ℚ A] :
    aEgf A = -(PowerSeries.genocchi A).subst ((PowerSeries.log A).subst (-PowerSeries.X)) := by
  let H : A⟦X⟧ := (PowerSeries.log A).subst (-PowerSeries.X)
  have hH : PowerSeries.HasSubst H := hasSubst_log_neg_X A
  have hexpH : (PowerSeries.exp A).subst H = 1 - PowerSeries.X := by
    dsimp only [H]
    rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log (hasSubst_neg_X A),
      PowerSeries.subst_exp_log, PowerSeries.subst_add (hasSubst_neg_X A),
      ← PowerSeries.coe_substAlgHom (hasSubst_neg_X A) (R := A), map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X (hasSubst_neg_X A), ← sub_eq_add_neg]
  have hgen := congrArg (PowerSeries.substAlgHom hH) (PowerSeries.exp_add_one_mul_genocchi A)
  rw [map_mul, map_add, map_one, map_nsmul, PowerSeries.coe_substAlgHom, hexpH,
    PowerSeries.subst_X hH] at hgen
  have h2x : (2 - PowerSeries.X : A⟦X⟧) * (-(PowerSeries.genocchi A).subst H) =
      (2 - PowerSeries.X : A⟦X⟧) * aEgf A := by
    rw [two_sub_X_mul_aEgf, mul_neg]
    have h1 : (2 - PowerSeries.X : A⟦X⟧) * (PowerSeries.genocchi A).subst H = 2 • H := by
      have heq : (2 - PowerSeries.X : A⟦X⟧) = 1 - PowerSeries.X + 1 := by ring
      rw [heq, hgen]
    rw [h1, neg_smul, ← natCast_zsmul]
    rfl
  exact ((isUnit_two_sub_X A).mul_right_injective h2x).symm

private lemma coeff_log_neg_X_pow (n k : ℕ) :
    PowerSeries.coeff n (((PowerSeries.log ℚ).subst (-PowerSeries.X : ℚ⟦X⟧)) ^ k) =
      (k.factorial : ℚ) * (-1 : ℚ) ^ n *
        ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) := by
  have hsubst : (PowerSeries.log ℚ).subst (-PowerSeries.X : ℚ⟦X⟧) =
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul, map_neg, map_one, neg_one_mul]
  have hC : PowerSeries.rescale (-1 : ℚ) (PowerSeries.C (k.factorial : ℚ)) =
      PowerSeries.C (k.factorial : ℚ) := by
    ext m
    cases m <;> simp
  rw [hsubst, ← map_pow, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
    PowerSeries.smul_eq_C_mul, map_mul, hC, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingFirstPow]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

private lemma coeff_log_neg_X_pow_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (((PowerSeries.log ℚ).subst (-PowerSeries.X : ℚ⟦X⟧)) ^ k) = 0 := by
  rw [coeff_log_neg_X_pow, Nat.signedStirlingFirst_eq_zero_of_lt hnk]
  simp

/-- **Theorem 2.1**: for every natural number $n$,
$a_n = (-1)^{n - 1} \sum_{k=0}^n G_k s(n, k)$. -/
theorem aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst (n : ℕ) :
    aSeq n =
      (-1 : ℚ) ^ (n - 1) *
        ∑ k ∈ Finset.range (n + 1), genocchiNumber k * (Nat.signedStirlingFirst n k : ℚ) := by
  let H : ℚ⟦X⟧ := (PowerSeries.log ℚ).subst (-PowerSeries.X : ℚ⟦X⟧)
  have hH : PowerSeries.HasSubst H := hasSubst_log_neg_X ℚ
  have hc := congrArg (PowerSeries.coeff n) (aEgf_eq_neg_genocchi_subst_log_neg_X ℚ)
  rw [coeff_aEgf, Algebra.algebraMap_self, RingHom.id_apply, map_neg,
    PowerSeries.coeff_subst' hH] at hc
  have hsupp :
      (Function.support fun k : ℕ ↦
        PowerSeries.coeff k (PowerSeries.genocchi ℚ) • PowerSeries.coeff n (H ^ k)) ⊆
        (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hle
    exact hk (by simp [H, coeff_log_neg_X_pow_eq_zero_of_lt (by omega : n < k)])
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hc
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc' := congrArg (· * (n.factorial : ℚ)) hc
  rw [div_mul_cancel₀ _ hnf] at hc'
  rw [hc', neg_mul, Finset.sum_mul]
  cases n with
  | zero =>
    simp [H, coeff_log_neg_X_pow]
  | succ m =>
    rw [Nat.add_sub_cancel, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [H, PowerSeries.coeff_genocchi, Algebra.algebraMap_self, RingHom.id_apply,
      smul_eq_mul, coeff_log_neg_X_pow]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmf : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hsign : -((-1 : ℚ) ^ (m + 1)) = (-1 : ℚ) ^ m := by
      rw [pow_succ']
      ring
    calc
      -(genocchiNumber k / (k.factorial : ℚ) *
          ((k.factorial : ℚ) * (-1 : ℚ) ^ (m + 1) *
            ((Nat.signedStirlingFirst (m + 1) k : ℚ) / ((m + 1).factorial : ℚ))) *
          ((m + 1).factorial : ℚ))
          = -((-1 : ℚ) ^ (m + 1)) * genocchiNumber k *
              (Nat.signedStirlingFirst (m + 1) k : ℚ) *
              ((k.factorial : ℚ) / (k.factorial : ℚ)) *
              (((m + 1).factorial : ℚ) / ((m + 1).factorial : ℚ)) := by ring
      _ = (-1 : ℚ) ^ m * (genocchiNumber k * (Nat.signedStirlingFirst (m + 1) k : ℚ)) := by
          rw [hsign, div_self hkf, div_self hmf]
          ring

/-- Integer-cast form of Theorem 2.1:
$a_n = \left((-1)^{n - 1} \sum_{k=0}^n G_k s(n, k) : \mathbb{Z}\right)$ in $\mathbb{Q}$. -/
theorem aSeq_eq_intCast_neg_one_pow_mul_sum_genocchiInt_stirlingFirst (n : ℕ) :
    aSeq n =
      (((-1 : ℤ) ^ (n - 1) *
        ∑ k ∈ Finset.range (n + 1), genocchiInt k * Nat.signedStirlingFirst n k : ℤ) : ℚ) := by
  rw [aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst]
  push_cast
  simp only [genocchiInt_cast]

/-- **Corollary 2.4**: every term $a_n$ ($n \in \mathbb{N}$) of the sequence is an integer. -/
theorem aSeq_is_integer (n : ℕ) : ∃ z : ℤ, aSeq n = (z : ℚ) :=
  ⟨(-1 : ℤ) ^ (n - 1) * ∑ k ∈ Finset.range (n + 1), genocchiInt k * Nat.signedStirlingFirst n k,
    aSeq_eq_intCast_neg_one_pow_mul_sum_genocchiInt_stirlingFirst n⟩

/-- The integer value of the $n$-th term $a_n \in \mathbb{Z}$ (`Corollary 2.4`). -/
def aInt (n : ℕ) : ℤ := (aSeq n).num

/-- Definitional unfolding of `aInt`. -/
theorem aInt_def (n : ℕ) : aInt n = (aSeq n).num := by rw [aInt]

/-- The denominator of every rational term `aSeq n` equals $1$. -/
@[simp, grind =] theorem aSeq_den_eq_one (n : ℕ) : (aSeq n).den = 1 := by
  obtain ⟨z, hz⟩ := aSeq_is_integer n
  rw [hz, Rat.den_intCast]

/-- Casting `aInt n` to $\mathbb{Q}$ recovers `aSeq n`. -/
@[simp, grind =] theorem aInt_cast (n : ℕ) : (aInt n : ℚ) = aSeq n := by
  rw [aInt_def]
  exact Rat.num_div_den (aSeq n) ▸ by simp

/-- Base value $a_0 = 0$ in $\mathbb{Z}$. -/
@[simp, grind =] theorem aInt_zero : aInt 0 = 0 := by
  exact_mod_cast (aInt_cast 0).trans aSeq_zero

/-- Explicit integer Genocchi--Stirling formula for `aInt n`:
$a_n = (-1)^{n - 1} \sum_{k=0}^n G_k s(n, k)$ in $\mathbb{Z}$. -/
theorem aInt_eq_neg_one_pow_mul_sum_genocchiInt_stirlingFirst (n : ℕ) :
    aInt n =
      (-1 : ℤ) ^ (n - 1) *
        ∑ k ∈ Finset.range (n + 1), genocchiInt k * Nat.signedStirlingFirst n k := by
  exact_mod_cast (aInt_cast n).trans
    (aSeq_eq_intCast_neg_one_pow_mul_sum_genocchiInt_stirlingFirst n)

/-- Every integer term $a_n$ with $n \ge 1$ is strictly positive in $\mathbb{Z}$. -/
theorem aInt_pos {n : ℕ} (hn : 1 ≤ n) : 0 < aInt n := by
  have hq : (0 : ℚ) < (aInt n : ℚ) := (aInt_cast n).symm ▸ aSeq_pos hn
  exact_mod_cast hq

end TheoremOneAndIntegrality

end Papers.arxiv_2204_10136
