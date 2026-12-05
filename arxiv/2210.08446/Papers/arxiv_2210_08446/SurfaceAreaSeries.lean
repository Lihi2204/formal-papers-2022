module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area and volume of a hyperboloid of one
   sheet via Mellin-Barnes type contour integration", arXiv:2210.08446 (v1),
   https://arxiv.org/abs/2210.08446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.SrivastavaDaoust
public import Papers.arxiv_2210_08446.SurfaceAreaDefs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2210_08446.Integrals

/-!
# Triple Hypergeometric Series Expansion for the Hyperboloid Curved Surface Area

This module formalizes the binomial power-series expansion, Pochhammer shift-reflection
identities, dominated-convergence interchange, and termwise evaluation of the curved surface area
$\hat{S}$ of a finite frustum of a hyperboloid of one sheet into a convergent triple
hypergeometric series (Section 3 of Pathan, Qureshi, and Majid, `arXiv:2210.08446v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `tripleSurfaceTerm` and `summable_tripleSurfaceTerm`: general term and absolute summability
  on the Srivastava–Daoust convergence domain $0 \le x, y, q < 1$, $(1 + x) q < 1$.
- `curvedSurfaceArea_eq_tsum_triple`: expresses `curvedSurfaceArea a b c H` as the convergent
  triple series in $x = b^2 / a^2 - 1$, $y = 1 - 1 / \lambda^2$, and
  $q = a^2 (1 - \lambda^2) / (c^2 \lambda^2)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08446

open MeasureTheory Polynomial Set
open scoped ENNReal Nat Topology

/-! ### 1. Binomial and Pochhammer Helpers -/

private lemma real_hasSum_one_sub_rpow_neg_half {w : ℝ} (hw : |w| < 1) :
    HasSum (fun p : ℕ ↦ ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * w ^ p)
      (Real.sqrt (1 - w)) := by
  have hw_norm : ‖(w : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hw
  have hre := Complex.reCLM.hasSum (Complex.hasSum_one_sub_cpow_neg (-1 / 2 : ℂ) hw_norm)
  have h1w_pos : 0 < 1 - w := by linarith [(abs_lt.mp hw).2]
  have hrhs : Complex.reCLM ((1 - (w : ℂ)) ^ (-(-1 / 2 : ℂ))) = Real.sqrt (1 - w) := by
    have h1 : (1 - (w : ℂ)) = ((1 - w : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (-(-1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow h1w_pos.le (1 / 2 : ℝ)]
    simp [Real.sqrt_eq_rpow]
  rw [hrhs] at hre
  refine hre.congr_fun fun p ↦ ?_
  have hpoch : (ascPochhammer ℂ p).eval (-1 / 2 : ℂ) =
      (((ascPochhammer ℝ p).eval (-1 / 2) : ℝ) : ℂ) := by
    have h1 : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1]
    change _ = Complex.ofRealHom ((ascPochhammer ℝ p).eval (-1 / 2))
    rw [← eval_map_apply, ascPochhammer_map]
    rfl
  simp only [Complex.reCLM_apply]
  rw [hpoch]
  norm_cast

private lemma abs_eval_ascPochhammer_neg_half_le_factorial (p : ℕ) :
    |(ascPochhammer ℝ p).eval (-1 / 2)| ≤ (p ! : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, abs_mul]
    have hstep : |-1 / 2 + (p : ℝ)| ≤ (p : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) p], by linarith⟩
    calc |(ascPochhammer ℝ p).eval (-1 / 2)| * |-1 / 2 + (p : ℝ)|
        ≤ (p ! : ℝ) * ((p : ℝ) + 1) := mul_le_mul ih hstep (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ((p + 1 : ℕ) : ℝ) * (p ! : ℝ) := by push_cast; ring

private lemma eval_ascPochhammer_two_eq_factorial_succ (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih]
    conv_rhs => rw [Nat.factorial_succ]
    push_cast; ring

private lemma eval_ascPochhammer_half_div_three_halves (p : ℕ) :
    (ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2) =
      1 / (1 + 2 * (p : ℝ)) := by
  have h1 : (ascPochhammer ℝ (p + 1)).eval (1 / 2) =
      (1 / 2 : ℝ) * (ascPochhammer ℝ p).eval (3 / 2) := by
    have hX : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
    rw [ascPochhammer_succ_left, eval_mul, eval_X, hX, ascPochhammer_eval_comp]; norm_num
  have h2 : (ascPochhammer ℝ (p + 1)).eval (1 / 2) =
      (ascPochhammer ℝ p).eval (1 / 2) * (1 / 2 + (p : ℝ)) :=
    ascPochhammer_succ_eval p (1 / 2)
  have hpos : (ascPochhammer ℝ p).eval (3 / 2) ≠ 0 :=
    (ascPochhammer_pos p (3 / 2) (by norm_num)).ne'
  have hden : 1 + 2 * (p : ℝ) ≠ 0 := by positivity
  field_simp [hpos, hden]; linarith

private lemma ascPochhammer_eval_sub_natCast_real (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (a - (n : ℝ)) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (ascPochhammer ℝ (n + 1)).eval (a - ((n + 1 : ℕ) : ℝ)) =
        (ascPochhammer ℝ 1).eval (a - ((n + 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ n).eval (a - ((n + 1 : ℕ) : ℝ) + 1) := by
      rw [show n + 1 = 1 + n from Nat.add_comm n 1]
      simp only [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_one,
        Nat.cast_one]
    have hstep : a - ((n + 1 : ℕ) : ℝ) + 1 = a - (n : ℝ) := by push_cast; ring
    have hsign : a - ((n + 1 : ℕ) : ℝ) = -(1 - a + (n : ℝ)) := by push_cast; ring
    rw [hmul, ascPochhammer_one, eval_X, hstep, ih, hsign, ascPochhammer_succ_eval]; ring

private lemma ascPochhammer_eval_add_nat_real (m n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + n)).eval a =
      (ascPochhammer ℝ m).eval a * (ascPochhammer ℝ n).eval (a + (m : ℝ)) := by
  have hX : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [← ascPochhammer_mul, eval_mul, hX, ascPochhammer_eval_comp]; simp

private lemma eval_ascPochhammer_neg_half_sub_ne_zero (m p : ℕ) :
    (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ)) ≠ 0 := by
  induction p with
  | zero => simp
  | succ k ihk =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ihk fun h0 ↦ ?_
    have hcast : ((-1 - 2 * (m : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      push_cast; linarith
    have hint : (-1 - 2 * (m : ℤ) + 2 * (k : ℤ) : ℤ) = 0 := Int.cast_injective hcast
    omega

private lemma pochhammer_neg_half_bridge (m p : ℕ) :
    (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) =
      (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ p).eval (-1 / 2) * (-1 : ℝ) ^ m /
        Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) := by
  have hway1 : (ascPochhammer ℝ (m + p)).eval (3 / 2 - (p : ℝ)) =
      (-1 : ℝ) ^ p * (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ m).eval (3 / 2) := by
    rw [Nat.add_comm m p, ascPochhammer_eval_add_nat_real p m (3 / 2 - (p : ℝ)),
      ascPochhammer_eval_sub_natCast_real (3 / 2) p]
    rw [show 1 - (3 / 2 : ℝ) = -1 / 2 by norm_num, show 3 / 2 - (p : ℝ) + (p : ℝ) = 3 / 2 by ring]
  have hway2 : (ascPochhammer ℝ (m + p)).eval (3 / 2 - (p : ℝ)) =
      (-1 : ℝ) ^ p * (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) *
        (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ)) := by
    rw [ascPochhammer_eval_add_nat_real m p (3 / 2 - (p : ℝ)),
      show 3 / 2 - (p : ℝ) + (m : ℝ) = (3 / 2 + (m : ℝ)) - (p : ℝ) by ring,
      ascPochhammer_eval_sub_natCast_real (3 / 2 + (m : ℝ)) p,
      show 1 - (3 / 2 + (m : ℝ)) = -1 / 2 - (m : ℝ) by ring]
    ring
  have hp_sign : (-1 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  have hcross : (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ m).eval (3 / 2) =
      (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) *
        (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ)) :=
    mul_left_cancel₀ hp_sign (by linear_combination hway1.symm.trans hway2)
  have hrefl := Hypergeometric.realPochhammer_neg_half_intCast m p
  have hrp_ne := Hypergeometric.realPochhammer_neg_half_intCast_ne_zero m p
  have hm32_ne : (ascPochhammer ℝ m).eval (3 / 2) ≠ 0 :=
    (ascPochhammer_pos m (3 / 2) (by norm_num)).ne'
  rw [eq_div_iff hrp_ne]
  apply mul_right_cancel₀ (mul_ne_zero hm32_ne (eval_ascPochhammer_neg_half_sub_ne_zero m p))
  calc ((ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ))) *
        Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
        ((ascPochhammer ℝ m).eval (3 / 2) * (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ)))
      = (ascPochhammer ℝ p).eval (-1 / 2) *
          ((ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) *
            (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ))) *
          (Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
            (ascPochhammer ℝ m).eval (3 / 2)) := by ring
    _ = (ascPochhammer ℝ p).eval (-1 / 2) *
          ((ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ m).eval (3 / 2)) *
          ((-1 : ℝ) ^ m * (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ))) := by
          rw [← hcross, hrefl]
    _ = (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ p).eval (-1 / 2) * (-1 : ℝ) ^ m *
          ((ascPochhammer ℝ m).eval (3 / 2) * (ascPochhammer ℝ p).eval (-1 / 2 - (m : ℝ))) := by
          ring

private lemma add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
          = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by
              rw [← Nat.choose_succ_succ n k]; ring
        _ = ((n + 1) * Nat.choose n k + Nat.choose (n + 1) (k + 1)) +
              (n + 1) * Nat.choose n (k + 1) := by ring
        _ = ((k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1)) +
              (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) := by rw [ih k, ih (k + 1)]
        _ = (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) := by ring
        _ = (k + 1 + 1) * Nat.choose (n + 1 + 1) (k + 1 + 1) := by
              rw [← Nat.choose_succ_succ (n + 1) (k + 1)]

private lemma abs_eval_ascPochhammer_three_halves_sub_le_choose_of_le {m p : ℕ} (hmp : m ≤ p) :
    |(ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ))| / (m ! : ℝ) ≤ (Nat.choose p m : ℝ) := by
  induction m generalizing p with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, abs_mul]
    have harg : 3 / 2 - ((q + 1 : ℕ) : ℝ) + 1 = 3 / 2 - (q : ℝ) := by push_cast; ring
    have habs_fac : |3 / 2 - ((q + 1 : ℕ) : ℝ)| ≤ ((q + 1 : ℕ) : ℝ) := by
      cases q with
      | zero => norm_num
      | succ q' =>
        rw [abs_of_neg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) q'])]
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) q']
    rw [harg, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_comm]
    refine (mul_le_mul (div_le_div_of_nonneg_right habs_fac (Nat.cast_nonneg (α := ℝ) (k + 1)))
      (ih (by omega)) (by positivity) (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, div_eq_iff (Nat.cast_pos.mpr (Nat.succ_pos k)).ne', mul_comm,
      Nat.succ_eq_add_one, mul_comm (Nat.choose q k : ℝ),
      mul_comm (Nat.choose (q + 1) (k + 1) : ℝ)]
    exact_mod_cast add_one_mul_choose_eq q k

private lemma abs_eval_ascPochhammer_three_halves_sub_le (m p : ℕ) :
    |(ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ))| / (m ! : ℝ) ≤
      (Nat.choose p m : ℝ) + ((m : ℝ) + 1) := by
  by_cases hmp : m ≤ p
  · exact (abs_eval_ascPochhammer_three_halves_sub_le_choose_of_le hmp).trans
      (le_add_of_nonneg_right (by positivity))
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : p ≤ m)
    have hp_le : |(ascPochhammer ℝ p).eval (3 / 2 - (p : ℝ))| ≤ (p ! : ℝ) := by
      have h := abs_eval_ascPochhammer_three_halves_sub_le_choose_of_le (le_refl p)
      rwa [Nat.choose_self, Nat.cast_one, div_le_one (Nat.cast_pos.mpr p.factorial_pos)] at h
    have hr_le : |(ascPochhammer ℝ r).eval (3 / 2)| ≤ ((r + 1)! : ℝ) := by
      have hle2 (j : ℕ) : (ascPochhammer ℝ j).eval (3 / 2) ≤ (ascPochhammer ℝ j).eval 2 := by
        induction j with
        | zero => simp
        | succ s ihs =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
          exact mul_le_mul ihs (by linarith [Nat.cast_nonneg (α := ℝ) s])
            (by positivity) (ascPochhammer_pos s 2 (by norm_num)).le
      rw [abs_of_pos (ascPochhammer_pos r (3 / 2) (by norm_num)),
        ← eval_ascPochhammer_two_eq_factorial_succ]
      exact hle2 r
    rw [ascPochhammer_eval_add_nat_real p r (3 / 2 - (p : ℝ)),
      show 3 / 2 - (p : ℝ) + (p : ℝ) = 3 / 2 by ring, abs_mul]
    have hnat : p ! * (r + 1)! ≤ (r + 1) * (p + r)! := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p r)
      rw [Nat.add_sub_cancel_left] at hch
      have hpos : 1 ≤ Nat.choose (p + r) p := Nat.choose_pos (Nat.le_add_right p r)
      rw [Nat.factorial_succ]
      calc p ! * ((r + 1) * r !) = (r + 1) * (1 * (p ! * r !)) := by ring
        _ ≤ (r + 1) * (Nat.choose (p + r) p * (p ! * r !)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpos)
        _ = (r + 1) * (p + r)! := by rw [← mul_assoc (Nat.choose (p + r) p), hch]
    have hdiv :
        |(ascPochhammer ℝ p).eval (3 / 2 - (p : ℝ))| *
          |(ascPochhammer ℝ r).eval (3 / 2)| / ((p + r)! : ℝ) ≤
            ((r + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (p + r).factorial_pos)]
      refine (mul_le_mul hp_le hr_le (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast hnat
    refine hdiv.trans ?_
    have hnonneg : (0 : ℝ) ≤ (Nat.choose p (p + r) : ℝ) := Nat.cast_nonneg _
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) p]

/-! ### 2. Triple Series Summability and Termwise Evaluation -/

/-- General $(m, n, p)$-term of the triple hypergeometric series for the hyperboloid surface
area. -/
@[expose] def tripleSurfaceTerm (x y q : ℝ) (m n p : ℕ) : ℝ :=
  ((ascPochhammer ℝ (n + p)).eval (1 / 2) * (ascPochhammer ℝ m).eval (1 / 2) *
    (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ p).eval (-1 / 2) *
    (ascPochhammer ℝ p).eval (-1 / 2) *
    (-x) ^ m * y ^ n * (-q) ^ p) /
  (Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
    (ascPochhammer ℝ (n + p)).eval (3 / 2) * (ascPochhammer ℝ m).eval 1 *
    (m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ))

/-- Definitional expansion of `tripleSurfaceTerm`. -/
theorem tripleSurfaceTerm_def (x y q : ℝ) (m n p : ℕ) :
    tripleSurfaceTerm x y q m n p =
      ((ascPochhammer ℝ (n + p)).eval (1 / 2) * (ascPochhammer ℝ m).eval (1 / 2) *
        (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ p).eval (-1 / 2) *
        (ascPochhammer ℝ p).eval (-1 / 2) *
        (-x) ^ m * y ^ n * (-q) ^ p) /
      (Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
        (ascPochhammer ℝ (n + p)).eval (3 / 2) * (ascPochhammer ℝ m).eval 1 *
        (m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ)) := rfl

private lemma abs_pochhammer_ratio_le (m p : ℕ) :
    |(ascPochhammer ℝ p).eval (-1 / 2)| /
        |Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)| / (m ! : ℝ) ≤
      (Nat.choose p m : ℝ) + ((m : ℝ) + 1) := by
  have hp_ne_of (k : ℕ) : (ascPochhammer ℝ k).eval (-1 / 2) ≠ 0 := by
    induction k with
    | zero => simp
    | succ r ihr =>
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero ihr fun h0 ↦ ?_
      have hcast : ((-1 + 2 * (r : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
      have hint : (-1 + 2 * (r : ℤ) : ℤ) = 0 := Int.cast_injective hcast
      omega
  have hp_abs_ne : |(ascPochhammer ℝ p).eval (-1 / 2)| ≠ 0 := abs_ne_zero.mpr (hp_ne_of p)
  have hbr := congrArg abs (pochhammer_neg_half_bridge m p)
  have hrp_pos : 0 <
      |Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)| :=
    abs_pos.mpr (Hypergeometric.realPochhammer_neg_half_intCast_ne_zero m p)
  rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    eq_div_iff hrp_pos.ne', mul_assoc] at hbr
  have hcancel := mul_left_cancel₀ hp_abs_ne hbr
  have hratio : |(ascPochhammer ℝ p).eval (-1 / 2)| /
      |Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)| =
      |(ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ))| := by
    rw [div_eq_iff hrp_pos.ne', hcancel]
  rw [hratio]
  exact abs_eval_ascPochhammer_three_halves_sub_le m p

private lemma norm_tripleSurfaceTerm_aux (r1 r2 ny r4 r5 xm qp cpm m1 : ℝ)
    (hr1_le : r1 ≤ 1) (hr2 : 0 ≤ r2) (hr2_le : r2 ≤ 1)
    (hny : 0 ≤ ny) (hr4 : 0 ≤ r4) (hr4_le : r4 ≤ 1)
    (hr5 : 0 ≤ r5) (hr5_le : r5 ≤ cpm + m1) (hxm : 0 ≤ xm) (hqp : 0 ≤ qp) :
    r1 * r2 * ny * r4 * (r5 * xm * qp) ≤ ny * (cpm * xm * qp) + ny * (m1 * xm * qp) := by
  have h12 : r1 * r2 ≤ 1 := (mul_le_mul hr1_le hr2_le hr2 zero_le_one).trans_eq (one_mul 1)
  have h124 : r1 * r2 * r4 ≤ 1 :=
    (mul_le_mul h12 hr4_le hr4 zero_le_one).trans_eq (one_mul 1)
  have hxqp : 0 ≤ xm * qp := mul_nonneg hxm hqp
  have h5' : r5 * (xm * qp) ≤ (cpm + m1) * (xm * qp) := mul_le_mul_of_nonneg_right hr5_le hxqp
  have hleft : (r1 * r2 * r4) * ny ≤ 1 * ny := mul_le_mul_of_nonneg_right h124 hny
  have hprod : (r1 * r2 * r4) * ny * (r5 * (xm * qp)) ≤
      (1 * ny) * ((cpm + m1) * (xm * qp)) :=
    mul_le_mul hleft h5' (mul_nonneg hr5 hxqp) (by simpa using hny)
  refine (Eq.le ?_).trans (hprod.trans_eq ?_)
  · ring
  · ring

private lemma norm_tripleSurfaceTerm_eq_aux
    (pnp12 pm12 pn1f pmf pnf ppf phrp pnp32 pm12' x y q : ℝ) :
    (pnp12 * pm12 * pn1f * pm12' * pm12' * x * y * q) /
      (phrp * pnp32 * pmf * pmf * pnf * ppf) =
    (pnp12 / pnp32) * (pm12 / pmf) * ((pn1f / pnf) * y) * (pm12' / ppf) *
      ((pm12' / phrp / pmf) * x * q) := by
  ring

private lemma ascPochhammer_half_div_factorial_le_one (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) / (k ! : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.mpr k.factorial_pos)]
  have hle (j : ℕ) : (ascPochhammer ℝ j).eval (1 / 2) ≤ (ascPochhammer ℝ j).eval 1 := by
    induction j with
    | zero => simp
    | succ r ihr =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      exact mul_le_mul ihr (by linarith [Nat.cast_nonneg (α := ℝ) r])
        (by positivity) (ascPochhammer_pos r 1 (by norm_num)).le
  simpa only [ascPochhammer_eval_one] using hle k

private lemma abs_eval_ascPochhammer_neg_half_div_factorial_le_inv_succ (p : ℕ) :
    |(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) ≤ 1 / ((p : ℝ) + 1) := by
  cases p with
  | zero => simp
  | succ k =>
    have hX : (X + (1 : ℝ[X])) = (X + (1 : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
    have hstep : (ascPochhammer ℝ (k + 1)).eval (-1 / 2) =
        (-1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2) := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X, hX, ascPochhammer_eval_comp]
      norm_num
    have hpos_k : 0 ≤ (ascPochhammer ℝ k).eval (1 / 2) :=
      (ascPochhammer_pos k (1 / 2) (by norm_num)).le
    have hkf : 0 < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [hstep, abs_mul, abs_of_nonneg hpos_k, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hdiv : (1 / 2) * (ascPochhammer ℝ k).eval (1 / 2) /
          (((k : ℝ) + 1) * (k ! : ℝ)) =
        ((ascPochhammer ℝ k).eval (1 / 2) / (k ! : ℝ)) * (1 / (2 * ((k : ℝ) + 1))) := by
      field_simp [hkf.ne', hk1.ne']
    rw [hdiv]
    calc ((ascPochhammer ℝ k).eval (1 / 2) / (k ! : ℝ)) * (1 / (2 * ((k : ℝ) + 1)))
        ≤ 1 * (1 / (2 * ((k : ℝ) + 1))) := by
          gcongr
          exact ascPochhammer_half_div_factorial_le_one k
      _ = 1 / (2 * ((k : ℝ) + 1)) := one_mul _
      _ ≤ 1 / ((k : ℝ) + 1 + 1) := by
          rw [one_div_le_one_div (by positivity) (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma norm_tripleSurfaceTerm_scale_aux
    (pnp12 pm12 pn1f pmf pnf ppf phrp pnp32 pm12' x y q p1 : ℝ) (hp1 : p1 ≠ 0) :
    (pnp12 * pm12 * pn1f * pm12' * pm12' * x * y * q) /
      (phrp * pnp32 * pmf * pmf * pnf * ppf) =
    (p1 * (pnp12 / pnp32)) * (pm12 / pmf) * ((pn1f / pnf) * y) * (p1 * (pm12' / ppf)) *
      ((pm12' / phrp / pmf) * x * (q / p1 ^ 2)) := by
  field_simp [hp1]

private lemma norm_tripleSurfaceTerm_le {x y q : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hq0 : 0 ≤ q) (m n p : ℕ) :
    ‖tripleSurfaceTerm x y q m n p‖ ≤
      ((n : ℝ) + 1) * y ^ n *
        ((Nat.choose p m : ℝ) * x ^ m * (q ^ p / ((p : ℝ) + 1) ^ 2)) +
      ((n : ℝ) + 1) * y ^ n *
        (((m : ℝ) + 1) * x ^ m * (q ^ p / ((p : ℝ) + 1) ^ 2)) := by
  have hnp12 : |(ascPochhammer ℝ (n + p)).eval (1 / 2)| =
      (ascPochhammer ℝ (n + p)).eval (1 / 2) :=
    abs_of_pos (ascPochhammer_pos (n + p) (1 / 2) (by norm_num))
  have hm12 : |(ascPochhammer ℝ m).eval (1 / 2)| = (ascPochhammer ℝ m).eval (1 / 2) :=
    abs_of_pos (ascPochhammer_pos m (1 / 2) (by norm_num))
  have hnp32 : |(ascPochhammer ℝ (n + p)).eval (3 / 2)| =
      (ascPochhammer ℝ (n + p)).eval (3 / 2) :=
    abs_of_pos (ascPochhammer_pos (n + p) (3 / 2) (by norm_num))
  have hmf : |(m ! : ℝ)| = (m ! : ℝ) := abs_of_pos (Nat.cast_pos.mpr m.factorial_pos)
  have hnf : |(n ! : ℝ)| = (n ! : ℝ) := abs_of_pos (Nat.cast_pos.mpr n.factorial_pos)
  have hpf : |(p ! : ℝ)| = (p ! : ℝ) := abs_of_pos (Nat.cast_pos.mpr p.factorial_pos)
  have hn1f : |((n + 1)! : ℝ)| = ((n + 1)! : ℝ) :=
    abs_of_pos (Nat.cast_pos.mpr (n + 1).factorial_pos)
  have h1 : ((p : ℝ) + 1) * ((ascPochhammer ℝ (n + p)).eval (1 / 2) /
      (ascPochhammer ℝ (n + p)).eval (3 / 2)) ≤ 1 := by
    rw [eval_ascPochhammer_half_div_three_halves, mul_one_div, div_le_one (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
  have h2_nn : 0 ≤ (ascPochhammer ℝ m).eval (1 / 2) / (m ! : ℝ) :=
    div_nonneg (ascPochhammer_pos m (1 / 2) (by norm_num)).le (Nat.cast_nonneg _)
  have h2 : (ascPochhammer ℝ m).eval (1 / 2) / (m ! : ℝ) ≤ 1 :=
    ascPochhammer_half_div_factorial_le_one m
  have h3 : ((n + 1)! : ℝ) / (n ! : ℝ) = (n : ℝ) + 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have h4_nn : 0 ≤ ((p : ℝ) + 1) * (|(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ)) :=
    mul_nonneg (by positivity) (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  have h4 : ((p : ℝ) + 1) * (|(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ)) ≤ 1 := by
    calc ((p : ℝ) + 1) * (|(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ))
        ≤ ((p : ℝ) + 1) * (1 / ((p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (abs_eval_ascPochhammer_neg_half_div_factorial_le_inv_succ p)
            (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have h5_nn : 0 ≤ |(ascPochhammer ℝ p).eval (-1 / 2)| /
      |Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)| / (m ! : ℝ) :=
    div_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg _)
  have h5 := abs_pochhammer_ratio_le m p
  have hny_nn : 0 ≤ ((n : ℝ) + 1) * y ^ n :=
    mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (pow_nonneg hy0 n)
  have hqp_nn : 0 ≤ q ^ p / ((p : ℝ) + 1) ^ 2 := by positivity
  have hineq := norm_tripleSurfaceTerm_aux _ _ _ _ _ _ _ _ _
    h1 h2_nn h2 hny_nn h4_nn h4 h5_nn h5 (pow_nonneg hx0 m) hqp_nn
  have hnorm_eq : ‖tripleSurfaceTerm x y q m n p‖ =
      ((ascPochhammer ℝ (n + p)).eval (1 / 2) * (ascPochhammer ℝ m).eval (1 / 2) *
        ((n + 1)! : ℝ) * |(ascPochhammer ℝ p).eval (-1 / 2)| *
        |(ascPochhammer ℝ p).eval (-1 / 2)| * x ^ m * y ^ n * q ^ p) /
      (|Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)| *
        (ascPochhammer ℝ (n + p)).eval (3 / 2) * (m ! : ℝ) *
        (m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ)) := by
    rw [tripleSurfaceTerm_def, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_pow, abs_pow, abs_neg, abs_neg, abs_of_nonneg hx0, abs_of_nonneg hy0,
      abs_of_nonneg hq0, ascPochhammer_eval_one, eval_ascPochhammer_two_eq_factorial_succ,
      hnp12, hm12, hnp32, hmf, hnf, hpf, hn1f]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have heq2 := norm_tripleSurfaceTerm_scale_aux
    ((ascPochhammer ℝ (n + p)).eval (1 / 2)) ((ascPochhammer ℝ m).eval (1 / 2))
    ((n + 1)! : ℝ) (m ! : ℝ) (n ! : ℝ) (p ! : ℝ)
    (|Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ)|)
    ((ascPochhammer ℝ (n + p)).eval (3 / 2)) (|(ascPochhammer ℝ p).eval (-1 / 2)|)
    (x ^ m) (y ^ n) (q ^ p) ((p : ℝ) + 1) hp1_ne
  rw [h3] at heq2
  exact (hnorm_eq.trans heq2).le.trans hineq

private lemma summable_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  exact (h1.add (summable_geometric_of_lt_one hr0 hr1)).congr fun k ↦ by ring

private lemma summable_inv_succ_sq :
    Summable (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) + 1) ^ 2) := by
  have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine (h2.comp_injective Nat.succ_injective).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [one_div, Nat.cast_succ, Real.rpow_two]

private lemma summable_choose_mul_pow_div_sq {x q : ℝ}
    (hx0 : 0 ≤ x) (hq0 : 0 ≤ q) (hxq : (1 + x) * q ≤ 1) :
    Summable (fun pm : ℕ × ℕ ↦
      (Nat.choose pm.1 pm.2 : ℝ) * x ^ pm.2 * (q ^ pm.1 / ((pm.1 : ℝ) + 1) ^ 2)) := by
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  refine ⟨fun p ↦ summable_of_ne_finset_zero (s := Finset.range (p + 1)) fun m hm ↦ ?_, ?_⟩
  · simp [Nat.choose_eq_zero_of_lt (by simp at hm; omega : p < m)]
  · have hrow : ∀ p : ℕ,
        (∑' m : ℕ, (Nat.choose p m : ℝ) * x ^ m * (q ^ p / ((p : ℝ) + 1) ^ 2)) =
          ((1 + x) * q) ^ p / ((p : ℝ) + 1) ^ 2 := by
      intro p
      rw [tsum_eq_sum (s := Finset.range (p + 1)) fun m hm ↦ by
        simp [Nat.choose_eq_zero_of_lt (by simp at hm; omega : p < m)]]
      rw [← Finset.sum_mul, add_comm 1 x, mul_pow, add_pow x 1 p]
      have hsum : (∑ m ∈ Finset.range (p + 1), x ^ m * 1 ^ (p - m) * (Nat.choose p m : ℝ)) =
          ∑ m ∈ Finset.range (p + 1), (Nat.choose p m : ℝ) * x ^ m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [one_pow, mul_one, mul_comm]
      rw [← hsum]
      ring
    simp_rw [hrow]
    refine summable_inv_succ_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    have hpow_le : ((1 + x) * q) ^ p ≤ 1 :=
      pow_le_one₀ (by positivity) hxq
    gcongr

/-- Absolute summability of `tripleSurfaceTerm x y q` on the closed Srivastava–Daoust convergence
domain $0 \le x < 1$, $0 \le y < 1$, $0 \le q$ with $(1 + x) q \le 1$. -/
theorem summable_tripleSurfaceTerm {x y q : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hq0 : 0 ≤ q) (hxq : (1 + x) * q ≤ 1) :
    Summable (fun t : (ℕ × ℕ) × ℕ ↦ ‖tripleSurfaceTerm x y q t.1.1 t.1.2 t.2‖) := by
  have hq1 : q ≤ 1 := by nlinarith
  have hq_sum : Summable (fun p : ℕ ↦ q ^ p / ((p : ℝ) + 1) ^ 2) := by
    refine summable_inv_succ_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    have hpow : q ^ p ≤ 1 := pow_le_one₀ hq0 hq1
    gcongr
  let e1 : ((ℕ × ℕ) × ℕ) ≃ (ℕ × (ℕ × ℕ)) :=
    { toFun := fun t ↦ (t.1.2, (t.2, t.1.1))
      invFun := fun u ↦ ((u.2.2, u.1), u.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hs1' := (summable_succ_mul_pow hy0 hy1).mul_of_nonneg
    (summable_choose_mul_pow_div_sq hx0 hq0 hxq)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hs1 := hs1'.comp_injective e1.injective
  let e2 : ((ℕ × ℕ) × ℕ) ≃ (ℕ × (ℕ × ℕ)) :=
    { toFun := fun t ↦ (t.1.2, (t.1.1, t.2))
      invFun := fun u ↦ ((u.2.1, u.1), u.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hmp_sum := (summable_succ_mul_pow hx0 hx1).mul_of_nonneg hq_sum
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hs2' := (summable_succ_mul_pow hy0 hy1).mul_of_nonneg hmp_sum
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hs2 := hs2'.comp_injective e2.injective
  refine (hs1.add hs2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  dsimp only [Function.comp_apply, e1, e2]
  exact norm_tripleSurfaceTerm_le hx0 hy0 hq0 t.1.1 t.1.2 t.2

/-- Basic positivity and unit-interval bounds for the hyperboloid series parameters
$x = 1 - b^2 / a^2$, $y = 1 - 1 / \lambda^2$, and $q = a^2 (\lambda^2 - 1) / (c^2 \lambda^2)$. -/
theorem hyperboloid_series_params_bounds {a b c lam : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hlam : 1 < lam) :
    0 < a ∧ 0 < lam ∧ 0 < lam ^ 2 - 1 ∧
      0 ≤ 1 - b ^ 2 / a ^ 2 ∧ 1 - b ^ 2 / a ^ 2 < 1 ∧
      0 ≤ 1 - 1 / lam ^ 2 ∧ 1 - 1 / lam ^ 2 < 1 ∧
      0 ≤ a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2) := by
  have ha : 0 < a := hb.trans hba
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hlam21_pos : 0 < lam ^ 2 - 1 := by nlinarith
  have hx0 : 0 ≤ 1 - b ^ 2 / a ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos ha)]; nlinarith
  have hx1 : 1 - b ^ 2 / a ^ 2 < 1 := by
    have hba2 : 0 < b ^ 2 / a ^ 2 := by positivity
    linarith
  have hy0 : 0 ≤ 1 - 1 / lam ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hlam_pos)]; nlinarith
  have hy1 : 1 - 1 / lam ^ 2 < 1 := by
    have hlam2 : 0 < 1 / lam ^ 2 := by positivity
    linarith
  exact ⟨ha, hlam_pos, hlam21_pos, hx0, hx1, hy0, hy1, by positivity⟩

private lemma prefactor_ring_aux (a b c lam pi P1 S1 C2 A2 L2 M1 Q1 D1 : ℝ)
    (ha : a ≠ 0) (hlam : lam ≠ 0) (hA2 : A2 ≠ 0) (hD1 : D1 ≠ 0) :
    a * b * (P1 * M1 * (c * C2)) *
      (2 * pi * b / (a ^ 2 * A2⁻¹)) *
      (lam * L2 * (S1 * Q1) / (lam ^ 2 * D1)) =
    (2 * b ^ 2 * c * S1 * pi / (lam * a)) *
      (1 / D1) * P1 * (A2 * M1 * Q1 * C2 * L2) := by
  field_simp [ha, hlam, hA2, hD1]

private lemma tripleSurfaceTerm_p_prefactor {a b c lam : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hlam_pos : 0 < lam) (hlam21_pos : 0 < lam ^ 2 - 1) (p : ℕ) :
    a * b * (((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c ^ 2) ^ (1 / 2 - (p : ℝ))) *
      (2 * Real.pi * b / a ^ (1 + 2 * (1 / 2 - (p : ℝ)))) *
      (lam ^ (2 * (1 / 2 - (p : ℝ))) * (lam ^ 2 - 1) ^ (1 - (1 / 2 - (p : ℝ))) /
        (2 * lam ^ 2 * (1 - (1 / 2 - (p : ℝ))))) =
    (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      ((ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2)) *
      ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) *
      (-(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2))) ^ p := by
  have hc_pow : (c ^ 2) ^ (1 / 2 - (p : ℝ)) = c * (c ^ (2 * p))⁻¹ := by
    rw [← Real.rpow_two c, ← Real.rpow_mul hc.le,
      show (2 : ℝ) * (1 / 2 - (p : ℝ)) = 1 + -(2 * (p : ℝ)) by ring,
      Real.rpow_add hc, Real.rpow_one, Real.rpow_neg hc.le,
      ← Real.rpow_natCast c (2 * p), Nat.cast_mul, Nat.cast_ofNat]
  have ha_pow : a ^ (1 + 2 * (1 / 2 - (p : ℝ))) = a ^ 2 * (a ^ (2 * p))⁻¹ := by
    rw [show 1 + 2 * (1 / 2 - (p : ℝ)) = 2 + -(2 * (p : ℝ)) by ring,
      Real.rpow_add ha, ← Real.rpow_natCast a 2, Real.rpow_neg ha.le,
      ← Real.rpow_natCast a (2 * p), Nat.cast_mul, Nat.cast_ofNat]
  have hlam_pow : lam ^ (2 * (1 / 2 - (p : ℝ))) = lam * (lam ^ (2 * p))⁻¹ := by
    rw [show 2 * (1 / 2 - (p : ℝ)) = 1 + -(2 * (p : ℝ)) by ring,
      Real.rpow_add hlam_pos, Real.rpow_one, Real.rpow_neg hlam_pos.le,
      ← Real.rpow_natCast lam (2 * p), Nat.cast_mul, Nat.cast_ofNat]
  have hlam21_pow : (lam ^ 2 - 1) ^ (1 - (1 / 2 - (p : ℝ))) =
      Real.sqrt (lam ^ 2 - 1) * (lam ^ 2 - 1) ^ p := by
    rw [show 1 - (1 / 2 - (p : ℝ)) = 1 / 2 + (p : ℝ) by ring,
      Real.rpow_add hlam21_pos, Real.sqrt_eq_rpow, Real.rpow_natCast]
  have h1sp : 2 * lam ^ 2 * (1 - (1 / 2 - (p : ℝ))) = lam ^ 2 * (1 + 2 * (p : ℝ)) := by ring
  have hq_pow : (-(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2))) ^ p =
      a ^ (2 * p) * (-1 : ℝ) ^ p * (lam ^ 2 - 1) ^ p * (c ^ (2 * p))⁻¹ * (lam ^ (2 * p))⁻¹ := by
    have hq_eq : -(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) =
        a ^ 2 * (-1 : ℝ) * (lam ^ 2 - 1) * (c ^ 2)⁻¹ * (lam ^ 2)⁻¹ := by ring
    rw [hq_eq, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      ← pow_mul, ← pow_mul, ← pow_mul]
  have ha_ne : a ≠ 0 := ha.ne'
  have ha2p_ne : a ^ (2 * p) ≠ 0 := pow_ne_zero (2 * p) ha_ne
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hp12_ne : 1 + 2 * (p : ℝ) ≠ 0 := by positivity
  have hpoch_ratio := eval_ascPochhammer_half_div_three_halves p
  have hmid := prefactor_ring_aux a b c lam Real.pi
    ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ))
    (Real.sqrt (lam ^ 2 - 1)) ((c ^ (2 * p))⁻¹) (a ^ (2 * p)) ((lam ^ (2 * p))⁻¹)
    ((-1 : ℝ) ^ p) ((lam ^ 2 - 1) ^ p) (1 + 2 * (p : ℝ))
    ha_ne hlam_ne ha2p_ne hp12_ne
  have h1 : a * b * (((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c ^ 2) ^ (1 / 2 - (p : ℝ))) =
      a * b * (((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c * (c ^ (2 * p))⁻¹)) := by
    rw [hc_pow]
  have h2 : (2 * Real.pi * b / a ^ (1 + 2 * (1 / 2 - (p : ℝ)))) =
      (2 * Real.pi * b / (a ^ 2 * (a ^ (2 * p))⁻¹)) := by
    rw [ha_pow]
  have h3 : (lam ^ (2 * (1 / 2 - (p : ℝ))) * (lam ^ 2 - 1) ^ (1 - (1 / 2 - (p : ℝ))) /
        (2 * lam ^ 2 * (1 - (1 / 2 - (p : ℝ))))) =
      (lam * (lam ^ (2 * p))⁻¹ * (Real.sqrt (lam ^ 2 - 1) * (lam ^ 2 - 1) ^ p) /
        (lam ^ 2 * (1 + 2 * (p : ℝ)))) := by
    rw [hlam_pow, hlam21_pow, h1sp]
  have hlhs : a * b * (((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c ^ 2) ^ (1 / 2 - (p : ℝ))) *
      (2 * Real.pi * b / a ^ (1 + 2 * (1 / 2 - (p : ℝ)))) *
      (lam ^ (2 * (1 / 2 - (p : ℝ))) * (lam ^ 2 - 1) ^ (1 - (1 / 2 - (p : ℝ))) /
        (2 * lam ^ 2 * (1 - (1 / 2 - (p : ℝ))))) =
    a * b * (((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c * (c ^ (2 * p))⁻¹)) *
      (2 * Real.pi * b / (a ^ 2 * (a ^ (2 * p))⁻¹)) *
      (lam * (lam ^ (2 * p))⁻¹ * (Real.sqrt (lam ^ 2 - 1) * (lam ^ 2 - 1) ^ p) /
        (lam ^ 2 * (1 + 2 * (p : ℝ)))) :=
    congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3
  have hrhs1 : (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      ((ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2)) =
      (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      (1 / (1 + 2 * (p : ℝ))) :=
    congrArg _ hpoch_ratio
  have hrhs : (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      ((ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2)) *
      ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) *
      (-(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2))) ^ p =
    (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      (1 / (1 + 2 * (p : ℝ))) *
      ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) *
      (a ^ (2 * p) * (-1 : ℝ) ^ p * (lam ^ 2 - 1) ^ p * (c ^ (2 * p))⁻¹ *
        (lam ^ (2 * p))⁻¹) :=
    congrArg₂ (· * ·) (congrArg (· * ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ))) hrhs1) hq_pow
  exact hlhs.trans (hmid.trans hrhs.symm)

private lemma eval_ascPochhammer_neg_half_ne_zero (p : ℕ) :
    (ascPochhammer ℝ p).eval (-1 / 2) ≠ 0 := by
  induction p with
  | zero => simp
  | succ k ihk =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ihk fun h0 ↦ ?_
    have hcast : ((-1 + 2 * (k : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have hint : (-1 + 2 * (k : ℤ) : ℤ) = 0 := Int.cast_injective hcast
    omega

private lemma tripleSurfaceTerm_p_algebra_aux
    (p12 p32 pm12 pn2 pm12_neg Hr xm yn qp mf nf pf : ℝ)
    (pn12 pn32 pnp12 pnp32 pm1 pm32 sM sP : ℝ)
    (h1 : p32 ≠ 0) (h2 : Hr ≠ 0) (h3 : pm1 ≠ 0) (h4 : mf ≠ 0) (h5 : nf ≠ 0) (h6 : pf ≠ 0)
    (h4b : pn32 ≠ 0) (hnp1 : p12 * pn12 = pnp12) (hnp2 : p32 * pn32 = pnp32)
    (hbr : pm32 = pm12_neg * sM / Hr) (_ : sM * sM = 1) :
    (p12 / p32) * (pm12_neg / pf) * (sP * qp) *
        (((pm12 * pm32 / (pm1 * mf)) * xm) * ((pn2 * pn12 / (pn32 * nf)) * yn)) =
      (pnp12 * pm12 * pn2 * pm12_neg * pm12_neg * (sM * xm) * yn * (sP * qp)) /
        (Hr * pnp32 * pm1 * mf * nf * pf) := by
  rw [← hnp1, ← hnp2, hbr]
  field_simp [h1, h2, h3, h4, h5, h6, h4b]

private lemma tripleSurfaceTerm_p_algebra (a b c lam : ℝ) (m n p : ℕ) :
    ((ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2)) *
      ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) *
      (-(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2))) ^ p *
      (((ascPochhammer ℝ m).eval (1 / 2) * (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) /
        ((ascPochhammer ℝ m).eval 1 * (m ! : ℝ))) * (1 - b ^ 2 / a ^ 2) ^ m *
      (((ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (1 / 2 + (p : ℝ)) /
        ((ascPochhammer ℝ n).eval (3 / 2 + (p : ℝ)) * (n ! : ℝ))) * (1 - 1 / lam ^ 2) ^ n)) =
    tripleSurfaceTerm (1 - b ^ 2 / a ^ 2) (1 - 1 / lam ^ 2)
      (a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) m n p := by
  have hpoch_np1 : (ascPochhammer ℝ p).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (1 / 2 + (p : ℝ)) = (ascPochhammer ℝ (n + p)).eval (1 / 2) := by
    rw [Nat.add_comm n p, ascPochhammer_eval_add_nat_real p n (1 / 2)]
  have hpoch_np2 : (ascPochhammer ℝ p).eval (3 / 2) *
      (ascPochhammer ℝ n).eval (3 / 2 + (p : ℝ)) = (ascPochhammer ℝ (n + p)).eval (3 / 2) := by
    rw [Nat.add_comm n p, ascPochhammer_eval_add_nat_real p n (3 / 2)]
  have hbridge := pochhammer_neg_half_bridge m p
  have hrp_ne := Hypergeometric.realPochhammer_neg_half_intCast_ne_zero m p
  have hp32_ne : (ascPochhammer ℝ p).eval (3 / 2) ≠ 0 :=
    (ascPochhammer_pos p (3 / 2) (by norm_num)).ne'
  have hn32_ne : (ascPochhammer ℝ n).eval (3 / 2 + (p : ℝ)) ≠ 0 :=
    (ascPochhammer_pos n (3 / 2 + (p : ℝ)) (by positivity)).ne'
  have hm1_ne : (ascPochhammer ℝ m).eval 1 ≠ 0 :=
    (ascPochhammer_pos m 1 (by norm_num)).ne'
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpf : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  have hp_ne := eval_ascPochhammer_neg_half_ne_zero p
  have hbridge' : (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) =
      (ascPochhammer ℝ p).eval (-1 / 2) * (-1 : ℝ) ^ m /
        Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) := by
    rw [eq_div_iff hrp_ne]
    apply mul_left_cancel₀ hp_ne
    calc (ascPochhammer ℝ p).eval (-1 / 2) *
          ((ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) *
            Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ))
        = ((ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ))) *
            Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) := by ring
      _ = (ascPochhammer ℝ p).eval (-1 / 2) * (ascPochhammer ℝ p).eval (-1 / 2) * (-1 : ℝ) ^ m := by
          rw [hbridge, div_mul_cancel₀ _ hrp_ne]
      _ = (ascPochhammer ℝ p).eval (-1 / 2) *
            ((ascPochhammer ℝ p).eval (-1 / 2) * (-1 : ℝ) ^ m) := by ring
  have hsM : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [tripleSurfaceTerm_def, neg_pow (1 - b ^ 2 / a ^ 2) m,
    neg_pow (a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) p]
  exact tripleSurfaceTerm_p_algebra_aux
    ((ascPochhammer ℝ p).eval (1 / 2)) ((ascPochhammer ℝ p).eval (3 / 2))
    ((ascPochhammer ℝ m).eval (1 / 2)) ((ascPochhammer ℝ n).eval 2)
    ((ascPochhammer ℝ p).eval (-1 / 2))
    (Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ))
    ((1 - b ^ 2 / a ^ 2) ^ m) ((1 - 1 / lam ^ 2) ^ n)
    ((a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) ^ p)
    (m ! : ℝ) (n ! : ℝ) (p ! : ℝ)
    ((ascPochhammer ℝ n).eval (1 / 2 + (p : ℝ)))
    ((ascPochhammer ℝ n).eval (3 / 2 + (p : ℝ)))
    ((ascPochhammer ℝ (n + p)).eval (1 / 2))
    ((ascPochhammer ℝ (n + p)).eval (3 / 2))
    ((ascPochhammer ℝ m).eval 1)
    ((ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)))
    ((-1 : ℝ) ^ m) ((-1 : ℝ) ^ p)
    hp32_ne hrp_ne hm1_ne hmf hnf hpf hn32_ne
    hpoch_np1 hpoch_np2 hbridge' hsM

private lemma tripleSurfaceTerm_p_eval_assoc
    (ab Cp fac1 fac2 Sm Sn K pr1 pr2 nqp : ℝ)
    (hpref : ab * Cp * fac1 * fac2 = K * pr1 * pr2 * nqp) :
    ab * (Cp * ((fac1 * Sm) * (fac2 * Sn))) = K * (pr1 * pr2 * nqp * (Sm * Sn)) := by
  calc ab * (Cp * ((fac1 * Sm) * (fac2 * Sn)))
      = (ab * Cp * fac1 * fac2) * (Sm * Sn) := by ring
    _ = (K * pr1 * pr2 * nqp) * (Sm * Sn) := by rw [hpref]
    _ = K * (pr1 * pr2 * nqp * (Sm * Sn)) := by ring

private lemma tripleSurfaceTerm_p_eval {a b c lam : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hlam : 1 < lam)
    (_ : (1 + (1 - b ^ 2 / a ^ 2)) * (a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) ≤ 1) (p : ℕ) :
    a * b * ∫ z in Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 : ℝ) lam,
      ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c ^ 2 * z.2 ^ 2 / (z.2 ^ 2 - 1) *
          ((Real.cos z.1) ^ 2 / a ^ 2 + (Real.sin z.1) ^ 2 / b ^ 2)) ^ (1 / 2 - (p : ℝ)) * z.2 =
    (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a)) *
      ∑' m : ℕ, ∑' n : ℕ,
        tripleSurfaceTerm (1 - b ^ 2 / a ^ 2) (1 - 1 / lam ^ 2)
          (a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) m n p := by
  rcases hyperboloid_series_params_bounds hb hba hc hlam with
    ⟨ha, hlam_pos, hlam21_pos, hx0, hx1, hy0, hy1, hq0⟩
  let x : ℝ := 1 - b ^ 2 / a ^ 2; let y : ℝ := 1 - 1 / lam ^ 2
  let q : ℝ := a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)
  let sp : ℝ := 1 / 2 - (p : ℝ)
  have hsp_lt : sp < 1 := by dsimp only [sp]; linarith [Nat.cast_nonneg (α := ℝ) p]
  let fth : ℝ → ℝ := fun theta ↦ ((Real.cos theta / a) ^ 2 + (Real.sin theta / b) ^ 2) ^ sp
  let fr : ℝ → ℝ := fun r ↦ r ^ (2 * sp + 1) / (r ^ 2 - 1) ^ sp
  let Cp : ℝ := ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p * (c ^ 2) ^ sp
  let S : Set (ℝ × ℝ) := Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 : ℝ) lam
  have hsplit_int : ∫ z in S,
      ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
        (c ^ 2 * z.2 ^ 2 / (z.2 ^ 2 - 1) *
          ((Real.cos z.1) ^ 2 / a ^ 2 + (Real.sin z.1) ^ 2 / b ^ 2)) ^ (1 / 2 - (p : ℝ)) * z.2 =
      Cp * ((∫ theta in (-Real.pi)..Real.pi, fth theta) * (∫ r in (1 : ℝ)..lam, fr r)) := by
    have hcongr : ∀ z ∈ S,
        ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
          (c ^ 2 * z.2 ^ 2 / (z.2 ^ 2 - 1) *
            ((Real.cos z.1) ^ 2 / a ^ 2 + (Real.sin z.1) ^ 2 / b ^ 2)) ^ (1 / 2 - (p : ℝ)) * z.2 =
        Cp * (fth z.1 * fr z.2) := by
      rintro ⟨theta, r⟩ ⟨_, ⟨hr1, _⟩⟩
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      have hr21_pos : 0 < r ^ 2 - 1 := by nlinarith
      have htrig_pos : 0 < (Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2 := by
        have h1 : ((Real.cos theta) ^ 2 + (Real.sin theta) ^ 2) / a ^ 2 ≤
            (Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2 := by rw [add_div]; gcongr
        rw [Real.cos_sq_add_sin_sq] at h1
        exact lt_of_lt_of_le (by positivity) h1
      have hdiv_pos : 0 < c ^ 2 * r ^ 2 / (r ^ 2 - 1) := by positivity
      have hr2_pow : (r ^ 2) ^ sp * r = r ^ (2 * sp + 1) := by
        rw [← Real.rpow_two r, ← Real.rpow_mul hr_pos.le, Real.rpow_add hr_pos, Real.rpow_one]
      dsimp only [Cp, fth, fr, sp]
      rw [Real.mul_rpow hdiv_pos.le htrig_pos.le, Real.div_rpow (by positivity) hr21_pos.le,
        Real.mul_rpow (sq_nonneg c) (sq_nonneg r), div_pow, div_pow, ← hr2_pow]
      ring
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
      MeasureTheory.integral_const_mul]
    congr 1
    rw [Measure.volume_eq_prod, setIntegral_prod_mul fth fr (Ioo (-Real.pi) Real.pi) (Ioo 1 lam),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
  have hth_val : ∫ theta in (-Real.pi)..Real.pi, fth theta =
      (2 * Real.pi * b / a ^ (1 + 2 * sp)) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + sp) 1 x := theorem1 (s := sp) hb hba.le
  have hr_val : ∫ r in (1 : ℝ)..lam, fr r =
      (lam ^ (2 * sp) * (lam ^ 2 - 1) ^ (1 - sp) / (2 * lam ^ 2 * (1 - sp))) *
        ordinaryHypergeometric 2 (1 - sp) (2 - sp) y :=
    integral_rpow_div_rpow_sub_one hlam.le hsp_lt
  have h2F1_th : ordinaryHypergeometric (1 / 2 : ℝ) (1 + sp) 1 x =
      ∑' m : ℕ, ((ascPochhammer ℝ m).eval (1 / 2) *
        (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) /
        ((ascPochhammer ℝ m).eval 1 * (m ! : ℝ))) * x ^ m := by
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp only [smul_eq_mul, sp]
    rw [show 1 + (1 / 2 - (p : ℝ)) = 3 / 2 - (p : ℝ) by ring]; ring
  have h2F1_r : ordinaryHypergeometric 2 (1 - sp) (2 - sp) y =
      ∑' n : ℕ, ((ascPochhammer ℝ n).eval 2 *
        (ascPochhammer ℝ n).eval (1 / 2 + (p : ℝ)) /
        ((ascPochhammer ℝ n).eval (3 / 2 + (p : ℝ)) * (n ! : ℝ))) * y ^ n := by
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [smul_eq_mul, sp]
    rw [show 1 - (1 / 2 - (p : ℝ)) = 1 / 2 + (p : ℝ) by ring,
      show 2 - (1 / 2 - (p : ℝ)) = 3 / 2 + (p : ℝ) by ring]; ring
  have hpref := tripleSurfaceTerm_p_prefactor (b := b) ha hc hlam_pos hlam21_pos p
  rw [hsplit_int, hth_val, hr_val, h2F1_th, h2F1_r]
  generalize hSm : (∑' m : ℕ, ((ascPochhammer ℝ m).eval (1 / 2) *
    (ascPochhammer ℝ m).eval (3 / 2 - (p : ℝ)) /
    ((ascPochhammer ℝ m).eval 1 * (m ! : ℝ))) * x ^ m) = Sm
  generalize hSn : (∑' n : ℕ, ((ascPochhammer ℝ n).eval 2 *
    (ascPochhammer ℝ n).eval (1 / 2 + (p : ℝ)) /
    ((ascPochhammer ℝ n).eval (3 / 2 + (p : ℝ)) * (n ! : ℝ))) * y ^ n) = Sn
  have hassoc := tripleSurfaceTerm_p_eval_assoc (a * b) Cp
    (2 * Real.pi * b / a ^ (1 + 2 * sp))
    (lam ^ (2 * sp) * (lam ^ 2 - 1) ^ (1 - sp) / (2 * lam ^ 2 * (1 - sp)))
    Sm Sn (2 * b ^ 2 * c * Real.sqrt (lam ^ 2 - 1) * Real.pi / (lam * a))
    ((ascPochhammer ℝ p).eval (1 / 2) / (ascPochhammer ℝ p).eval (3 / 2))
    ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ))
    ((-q) ^ p) hpref
  rw [hassoc]
  congr 1
  rw [← hSm, ← hSn, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [mul_assoc]
  exact tripleSurfaceTerm_p_algebra a b c lam m n p

/-! ### 3. Triple Hypergeometric Series Expansion -/

private lemma hyperboloid_integrand_bounds {a b c lam : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hlam : 1 < lam)
    (hq1 : a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2) < 1)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 : ℝ) lam) :
    let Az : ℝ := c ^ 2 * z.2 ^ 2 / (z.2 ^ 2 - 1) *
      ((Real.cos z.1) ^ 2 / a ^ 2 + (Real.sin z.1) ^ 2 / b ^ 2)
    1 < Az ∧ (Az)⁻¹ ≤ a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2) ∧
      Az ≤ (c ^ 2 * lam ^ 2 / b ^ 2) / (z.2 - 1) := by
  rcases hyperboloid_series_params_bounds hb hba hc hlam with
    ⟨ha, hlam_pos, hlam21_pos, _, _, _, _, _⟩
  rcases z with ⟨theta, r⟩
  rcases hz with ⟨_, ⟨hr1, hrlam⟩⟩
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr21_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hr2_le : r ^ 2 ≤ lam ^ 2 := by nlinarith
  have htrig_ge : 1 / a ^ 2 ≤ (Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2 := by
    have h1 : ((Real.cos theta) ^ 2 + (Real.sin theta) ^ 2) / a ^ 2 ≤
        (Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2 := by rw [add_div]; gcongr
    rwa [Real.cos_sq_add_sin_sq] at h1
  have hrad_ge : lam ^ 2 / (lam ^ 2 - 1) ≤ r ^ 2 / (r ^ 2 - 1) := by
    rw [div_le_div_iff₀ hlam21_pos hr21_pos]
    linarith
  let q : ℝ := a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hA_ge : q⁻¹ ≤ c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
      ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2) := by
    have hq_inv : q⁻¹ = (c ^ 2 * (lam ^ 2 / (lam ^ 2 - 1))) * (1 / a ^ 2) := by
      dsimp only [q]; field_simp [ha.ne', hc.ne', hlam_pos.ne', hlam21_pos.ne']
    rw [hq_inv, mul_div_assoc (c ^ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrad_ge (sq_nonneg c)) htrig_ge
      (by positivity) (mul_nonneg (sq_nonneg c) (div_nonneg (sq_nonneg r) hr21_pos.le))
  have hA_gt1 : 1 < c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
      ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2) :=
    ((one_lt_inv₀ hq_pos).mpr hq1).trans_le hA_ge
  have hinv_le : (c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
      ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2))⁻¹ ≤ q := by
    rw [inv_le_comm₀ (zero_lt_one.trans hA_gt1) hq_pos]; exact hA_ge
  have htrig_le : (Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2 ≤ 1 / b ^ 2 := by
    have h1 : (Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2 ≤
        ((Real.cos theta) ^ 2 + (Real.sin theta) ^ 2) / b ^ 2 := by rw [add_div]; gcongr
    rwa [Real.cos_sq_add_sin_sq] at h1
  have hA_le : c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
      ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2) ≤
      (c ^ 2 * lam ^ 2 / b ^ 2) / (r - 1) := by
    have hr1_sub : 0 < r - 1 := sub_pos.mpr hr1
    have hp1_gt : 1 < r + 1 := by linarith
    rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, div_mul_eq_div_div]
    calc c ^ 2 * r ^ 2 / (r - 1) / (r + 1) *
          ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)
        ≤ c ^ 2 * lam ^ 2 / (r - 1) / 1 * (1 / b ^ 2) := by gcongr
      _ = (c ^ 2 * lam ^ 2 / b ^ 2) / (r - 1) := by ring
  exact ⟨hA_gt1, hinv_le, hA_le⟩

private lemma integrableOn_r_sub_one_rpow_neg_half {lam : ℝ} (hlam : 1 < lam) (C : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ C * (z.2 - 1) ^ (-1 / 2 : ℝ))
      (Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 : ℝ) lam) volume := by
  have hth_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (by simp)
  have hr_int : IntegrableOn (fun r : ℝ ↦ C * (r - 1) ^ (-1 / 2 : ℝ)) (Ioo 1 lam) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le]
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume (1 - 1) (lam - 1) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa only [sub_add_cancel] using (h1.comp_sub_right 1).const_mul C
  have hprod := hth_int.mul_prod hr_int
  change Integrable _ ((volume.restrict (Ioo (-Real.pi) Real.pi)).prod
    (volume.restrict (Ioo 1 lam))) at hprod
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa only [one_mul] using hprod

private lemma tsum_tripleSurfaceTerm_fubini {x y q : ℝ}
    (hs_triple : Summable (fun t : (ℕ × ℕ) × ℕ ↦ ‖tripleSurfaceTerm x y q t.1.1 t.1.2 t.2‖)) :
    (∑' p : ℕ, ∑' m : ℕ, ∑' n : ℕ, tripleSurfaceTerm x y q m n p) =
      ∑' m : ℕ, ∑' n : ℕ, ∑' p : ℕ, tripleSurfaceTerm x y q m n p := by
  let f : (ℕ × ℕ) × ℕ → ℝ := fun t ↦ tripleSurfaceTerm x y q t.1.1 t.1.2 t.2
  have hf_norm : Summable (fun t : (ℕ × ℕ) × ℕ ↦ ‖f t‖) := hs_triple
  have hf_real : Summable f := hf_norm.of_norm
  let swap3 : ((ℕ × ℕ) × ℕ) ≃ (ℕ × (ℕ × ℕ)) :=
    { toFun := fun t ↦ (t.2, t.1)
      invFun := fun t ↦ (t.2, t.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let g : ℕ × (ℕ × ℕ) → ℝ := fun u ↦ f (u.2, u.1)
  have hg_real : Summable g := (swap3.summable_iff).mp hf_real
  have hswap_eq : (∑' t : (ℕ × ℕ) × ℕ, f t) = ∑' u : ℕ × (ℕ × ℕ), g u :=
    Equiv.tsum_eq swap3 g
  have h1 : (∑' t : (ℕ × ℕ) × ℕ, f t) = ∑' p : ℕ, ∑' m : ℕ, ∑' n : ℕ, f ((m, n), p) := by
    rw [hswap_eq,
      hg_real.tsum_prod' (fun p ↦ hg_real.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    refine tsum_congr fun p ↦ ?_
    have hgp : Summable (fun mn : ℕ × ℕ ↦ g (p, mn)) :=
      hg_real.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
    exact hgp.tsum_prod' (fun m ↦ hgp.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))
  have h2 : (∑' t : (ℕ × ℕ) × ℕ, f t) = ∑' m : ℕ, ∑' n : ℕ, ∑' p : ℕ, f ((m, n), p) := by
    rw [hf_real.tsum_prod' (fun mn ↦ hf_real.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    have hs_norm_sigma : Summable (Sigma.uncurry fun (mn : ℕ × ℕ) (p : ℕ) ↦ ‖f (mn, p)‖) :=
      (Equiv.sigmaEquivProd (ℕ × ℕ) ℕ).summable_iff.mpr hf_norm
    have hs_norm_outer : Summable (fun mn : ℕ × ℕ ↦ ∑' p : ℕ, ‖f (mn, p)‖) :=
      ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hs_norm_sigma).2
    have hs_mn_outer : Summable (fun mn : ℕ × ℕ ↦ ∑' p : ℕ, f (mn, p)) :=
      Summable.of_norm_bounded hs_norm_outer fun mn ↦
        norm_tsum_le_tsum_norm (hf_norm.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))
    exact hs_mn_outer.tsum_prod'
      (fun m ↦ hs_mn_outer.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))
  exact h1.symm.trans h2

private lemma polar_integral_eq_tsum_setIntegral {a b c H lam : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hH : 0 < H)
    (hlam_eq : lam = scaleFactor c H) (hlam : 1 < lam)
    (hq1 : a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2) < 1) :
    curvedSurfaceArea a b c H =
      a * b * ∑' p : ℕ, ∫ z in Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 : ℝ) lam,
        ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
          (c ^ 2 * z.2 ^ 2 / (z.2 ^ 2 - 1) *
            ((Real.cos z.1) ^ 2 / a ^ 2 + (Real.sin z.1) ^ 2 / b ^ 2)) ^ (1 / 2 - (p : ℝ)) *
          z.2 := by
  rcases hyperboloid_series_params_bounds hb hba hc hlam with
    ⟨ha, hlam_pos, hlam21_pos, _, _, _, _, hq0⟩
  let q : ℝ := a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)
  let A : ℝ × ℝ → ℝ := fun z ↦
    c ^ 2 * z.2 ^ 2 / (z.2 ^ 2 - 1) *
      ((Real.cos z.1) ^ 2 / a ^ 2 + (Real.sin z.1) ^ 2 / b ^ 2)
  let S : Set (ℝ × ℝ) := Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 : ℝ) lam
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hA_cont : ContinuousOn A S := by
    have h1 : ContinuousOn (fun w : ℝ × ℝ ↦ c ^ 2 * w.2 ^ 2 / (w.2 ^ 2 - 1)) S :=
      (continuous_const.mul (continuous_snd.pow 2)).continuousOn.div
        ((continuous_snd.pow 2).sub continuous_const).continuousOn (fun w hw ↦ by
          nlinarith [hw.2.1])
    have h2 : ContinuousOn
        (fun w : ℝ × ℝ ↦ (Real.cos w.1) ^ 2 / a ^ 2 + (Real.sin w.1) ^ 2 / b ^ 2) S :=
      ((((Real.continuous_cos.comp continuous_fst).pow 2).div_const _).add
        (((Real.continuous_sin.comp continuous_fst).pow 2).div_const _)).continuousOn
    exact h1.mul h2
  let g : ℕ → ℝ × ℝ → ℝ := fun p z ↦
    ((ascPochhammer ℝ p).eval (-1 / 2) / (p ! : ℝ)) * (-1 : ℝ) ^ p *
      (A z) ^ (1 / 2 - (p : ℝ)) * z.2
  have hpoint_bound : ∀ p : ℕ, ∀ z ∈ S,
      ‖g p z‖ ≤ (|(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) * q ^ p *
        (lam * Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2))) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by
    intro p z hz
    rcases hyperboloid_integrand_bounds hb hba hc hlam hq1 hz with ⟨hA_gt1, hinv_le, hA_le⟩
    have hA_pos : 0 < A z := zero_lt_one.trans hA_gt1
    have hr_pos : 0 < z.2 := zero_lt_one.trans hz.2.1
    have hr1_sub : 0 < z.2 - 1 := sub_pos.mpr hz.2.1
    have hpf : |(p ! : ℝ)| = (p ! : ℝ) := abs_of_pos (Nat.cast_pos.mpr p.factorial_pos)
    have hApow : (A z) ^ (1 / 2 - (p : ℝ)) = Real.sqrt (A z) * ((A z)⁻¹) ^ p := by
      rw [sub_eq_add_neg, Real.rpow_add hA_pos, Real.sqrt_eq_rpow,
        Real.rpow_neg hA_pos.le, Real.rpow_natCast, inv_pow]
    have hsqrt_le : Real.sqrt (A z) ≤
        Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by
      calc Real.sqrt (A z)
          ≤ Real.sqrt ((c ^ 2 * lam ^ 2 / b ^ 2) / (z.2 - 1)) := Real.sqrt_le_sqrt hA_le
        _ = Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2) / Real.sqrt (z.2 - 1) :=
            Real.sqrt_div (by positivity) (z.2 - 1)
        _ = Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow (z.2 - 1), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
              Real.rpow_neg hr1_sub.le, div_eq_mul_inv]
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, hpf, abs_of_pos (Real.rpow_pos_of_pos hA_pos _), abs_of_pos hr_pos, hApow]
    calc |(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) *
          (Real.sqrt (A z) * ((A z)⁻¹) ^ p) * z.2
        ≤ |(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) *
          ((Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2) * (z.2 - 1) ^ (-1 / 2 : ℝ)) * q ^ p) * lam := by
          have hinv_pow : ((A z)⁻¹) ^ p ≤ q ^ p :=
            pow_le_pow_left₀ (inv_nonneg.mpr hA_pos.le) hinv_le p
          have hle_z2 : z.2 ≤ lam := hz.2.2.le
          gcongr
      _ = (|(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) * q ^ p *
            (lam * Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2))) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by ring
  have hg_int : ∀ p : ℕ, Integrable (g p) (volume.restrict S) := by
    intro p
    have hg_meas : AEStronglyMeasurable (g p) (volume.restrict S) := by
      refine ContinuousOn.aestronglyMeasurable (fun z hz ↦ ?_) hS_meas
      have hA_pos_z : 0 < A z :=
        zero_lt_one.trans (hyperboloid_integrand_bounds hb hba hc hlam hq1 hz).1
      have hrpow_cont : ContinuousWithinAt (fun w : ℝ × ℝ ↦ (A w) ^ (1 / 2 - (p : ℝ))) S z :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hA_pos_z.ne')).comp_continuousWithinAt
          (hA_cont z hz)
      exact (continuousWithinAt_const.mul hrpow_cont).mul continuous_snd.continuousWithinAt
    refine (integrableOn_r_sub_one_rpow_neg_half hlam (|(ascPochhammer ℝ p).eval (-1 / 2)| /
      (p ! : ℝ) * q ^ p * (lam * Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2)))).mono' hg_meas ?_
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    exact hpoint_bound p z hz
  have hg_sum : Summable (fun p : ℕ ↦ ∫ z in S, ‖g p z‖) := by
    let W : ℝ := (lam * Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2)) *
      ∫ z in S, (z.2 - 1) ^ (-1 / 2 : ℝ)
    have hW_nonneg : 0 ≤ W := mul_nonneg (by positivity)
      (setIntegral_nonneg hS_meas fun z hz ↦ Real.rpow_nonneg (sub_pos.mpr hz.2.1).le _)
    have hbase : Summable (fun p : ℕ ↦
        |(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) * q ^ p) := by
      refine (summable_geometric_of_lt_one hq0 hq1).of_nonneg_of_le
        (fun _ ↦ by positivity) fun p ↦ ?_
      have h1 : |(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr p.factorial_pos)]
        exact abs_eval_ascPochhammer_neg_half_le_factorial p
      calc |(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) * q ^ p ≤ 1 * q ^ p := by gcongr
        _ = q ^ p := one_mul _
    refine (hbase.mul_right W).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hle : ∫ z in S, ‖g p z‖ ≤
        ∫ z in S, (|(ascPochhammer ℝ p).eval (-1 / 2)| / (p ! : ℝ) * q ^ p *
          (lam * Real.sqrt (c ^ 2 * lam ^ 2 / b ^ 2))) * (z.2 - 1) ^ (-1 / 2 : ℝ) :=
      setIntegral_mono_on (hg_int p).norm (integrableOn_r_sub_one_rpow_neg_half hlam _) hS_meas
        (hpoint_bound p)
    rw [MeasureTheory.integral_const_mul] at hle
    exact hle.trans_eq (by dsimp only [W]; ring)
  rw [curvedSurfaceArea_eq_polar_integral ha hb hc hH, ← hlam_eq]
  change a * b * ∫ theta in (-Real.pi)..Real.pi, ∫ r in (1 : ℝ)..lam,
      Real.sqrt (1 + c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
        ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)) * r =
    a * b * ∑' p : ℕ, ∫ z in S, g p z
  congr 1
  have hback : ∫ theta in (-Real.pi)..Real.pi, ∫ r in (1 : ℝ)..lam,
      Real.sqrt (1 + c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
        ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)) * r =
      ∫ z in S, Real.sqrt (1 + A z) * z.2 := by
    have hint_S : IntegrableOn (fun z : ℝ × ℝ ↦ Real.sqrt (1 + A z) * z.2) S
        (volume.prod volume) := by
      have hdom1 := integrableOn_r_sub_one_rpow_neg_half hlam
        (lam * Real.sqrt (2 * c ^ 2 * lam ^ 2 / b ^ 2))
      change Integrable _ (volume.restrict S) at hdom1
      rw [Measure.volume_eq_prod] at hdom1
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ Real.sqrt (1 + A z) * z.2)
          ((volume.prod volume).restrict S) := by
        refine ContinuousOn.aestronglyMeasurable (fun z hz ↦ ?_) hS_meas
        exact (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.add (hA_cont z hz))).mul continuous_snd.continuousWithinAt
      refine hdom1.mono' hmeas ?_
      filter_upwards [ae_restrict_mem hS_meas] with z hz
      rcases hyperboloid_integrand_bounds hb hba hc hlam hq1 hz with ⟨hA_gt1, _, hA_le⟩
      have hA_pos : 0 < A z := zero_lt_one.trans hA_gt1
      have hr_pos : 0 < z.2 := zero_lt_one.trans hz.2.1
      have hr1_sub : 0 < z.2 - 1 := sub_pos.mpr hz.2.1
      have h1A_le : 1 + A z ≤ (2 * c ^ 2 * lam ^ 2 / b ^ 2) / (z.2 - 1) := by
        have h2 : 1 + A z ≤ 2 * A z := by linarith
        calc 1 + A z ≤ 2 * A z := h2
          _ ≤ 2 * ((c ^ 2 * lam ^ 2 / b ^ 2) / (z.2 - 1)) := by gcongr
          _ = (2 * c ^ 2 * lam ^ 2 / b ^ 2) / (z.2 - 1) := by ring
      have hsqrt_le : Real.sqrt (1 + A z) ≤
          Real.sqrt (2 * c ^ 2 * lam ^ 2 / b ^ 2) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by
        calc Real.sqrt (1 + A z)
            ≤ Real.sqrt ((2 * c ^ 2 * lam ^ 2 / b ^ 2) / (z.2 - 1)) := Real.sqrt_le_sqrt h1A_le
          _ = Real.sqrt (2 * c ^ 2 * lam ^ 2 / b ^ 2) / Real.sqrt (z.2 - 1) :=
              Real.sqrt_div (by positivity) (z.2 - 1)
          _ = Real.sqrt (2 * c ^ 2 * lam ^ 2 / b ^ 2) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow (z.2 - 1), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
                Real.rpow_neg hr1_sub.le, div_eq_mul_inv]
      rw [Real.norm_of_nonneg (by positivity)]
      have hle_z2 : z.2 ≤ lam := hz.2.2.le
      calc Real.sqrt (1 + A z) * z.2
          ≤ (Real.sqrt (2 * c ^ 2 * lam ^ 2 / b ^ 2) * (z.2 - 1) ^ (-1 / 2 : ℝ)) * lam := by
            gcongr
        _ = (lam * Real.sqrt (2 * c ^ 2 * lam ^ 2 / b ^ 2)) * (z.2 - 1) ^ (-1 / 2 : ℝ) := by
            ring
    dsimp only [S] at hint_S ⊢
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_S,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun theta _ ↦ ?_
    rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
  rw [hback, MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum]
  refine setIntegral_congr_fun hS_meas fun z hz ↦ ?_
  rcases hyperboloid_integrand_bounds hb hba hc hlam hq1 hz with ⟨hA_gt1, hinv_le, _⟩
  have hA_pos : 0 < A z := zero_lt_one.trans hA_gt1
  have hw_abs : |(-(A z)⁻¹)| < 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr hA_pos)]; exact hinv_le.trans_lt hq1
  have hbin := (real_hasSum_one_sub_rpow_neg_half hw_abs).mul_left (Real.sqrt (A z) * z.2)
  have h1A : Real.sqrt (A z) * z.2 * Real.sqrt (1 - -(A z)⁻¹) = Real.sqrt (1 + A z) * z.2 := by
    calc Real.sqrt (A z) * z.2 * Real.sqrt (1 - -(A z)⁻¹)
        = (Real.sqrt (A z) * Real.sqrt (1 + (A z)⁻¹)) * z.2 := by
            rw [sub_neg_eq_add]; ring
      _ = Real.sqrt (A z * (1 + (A z)⁻¹)) * z.2 := by rw [← Real.sqrt_mul hA_pos.le]
      _ = Real.sqrt (1 + A z) * z.2 := by congr 2; field_simp [hA_pos.ne']; ring
  rw [h1A] at hbin
  rw [← hbin.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp only [g]
  have hApow : (A z) ^ (1 / 2 - (p : ℝ)) = Real.sqrt (A z) * ((A z)⁻¹) ^ p := by
    rw [sub_eq_add_neg, Real.rpow_add hA_pos, Real.sqrt_eq_rpow,
      Real.rpow_neg hA_pos.le, Real.rpow_natCast, inv_pow]
  rw [hApow]
  ring

/-- Triple hypergeometric series representation of the curved surface area of a hyperboloid of
one sheet on the sharp convergence domain `(1 + (1 - b^2/a^2)) * |a^2(1-λ^2)/(c^2 λ^2)| ≤ 1`:
$$\hat{S} = \frac{2 b^2 c \sqrt{\lambda^2 - 1}\,\pi}{\lambda a}
\sum_{m, n, p = 0}^{\infty}
\frac{(\frac{1}{2})_{n+p} (\frac{1}{2})_m (2)_n (-\frac{1}{2})_p (-\frac{1}{2})_p
\left(\frac{b^2}{a^2} - 1\right)^m \left(1 - \frac{1}{\lambda^2}\right)^n
\left(\frac{a^2(1-\lambda^2)}{c^2\lambda^2}\right)^p}
{(-\frac{1}{2})_{-m+p} (\frac{3}{2})_{n+p} (1)_m\,m!\,n!\,p!}.$$ -/
theorem curvedSurfaceArea_eq_tsum_triple {a b c H : ℝ}
    (hb : 0 < b) (hba : b < a) (hc : 0 < c) (hH : 0 < H)
    (hconv : (1 + (1 - b ^ 2 / a ^ 2)) *
      |a ^ 2 * (1 - (scaleFactor c H) ^ 2) / (c ^ 2 * (scaleFactor c H) ^ 2)| ≤ 1) :
    curvedSurfaceArea a b c H =
      (2 * b ^ 2 * c * Real.sqrt ((scaleFactor c H) ^ 2 - 1) * Real.pi /
        (scaleFactor c H * a)) *
        ∑' m : ℕ, ∑' n : ℕ, ∑' p : ℕ,
          ((ascPochhammer ℝ (n + p)).eval (1 / 2) * (ascPochhammer ℝ m).eval (1 / 2) *
            (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ p).eval (-1 / 2) *
            (ascPochhammer ℝ p).eval (-1 / 2) *
            (b ^ 2 / a ^ 2 - 1) ^ m * (1 - 1 / (scaleFactor c H) ^ 2) ^ n *
            (a ^ 2 * (1 - (scaleFactor c H) ^ 2) / (c ^ 2 * (scaleFactor c H) ^ 2)) ^ p) /
          (Hypergeometric.realPochhammer (-1 / 2) ((-(m : ℤ) + (p : ℤ) : ℤ) : ℝ) *
            (ascPochhammer ℝ (n + p)).eval (3 / 2) * (ascPochhammer ℝ m).eval 1 *
            (m ! : ℝ) * (n ! : ℝ) * (p ! : ℝ)) := by
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℝ, lam = scaleFactor c H := ⟨scaleFactor c H, rfl⟩
  rw [← hlam_eq] at hconv ⊢
  have hlam : 1 < lam := by rw [hlam_eq]; exact one_lt_scaleFactor hc.ne' hH.ne'
  rcases hyperboloid_series_params_bounds hb hba hc hlam with
    ⟨ha, _, _, hx0, hx1, hy0, hy1, hq0⟩
  have hxq : (1 + (1 - b ^ 2 / a ^ 2)) *
      (a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) ≤ 1 := by
    have heq : a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2) =
        -(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) := by ring
    rwa [heq, abs_neg, abs_of_nonneg hq0] at hconv
  have hx_pos : 0 < 1 - b ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos ha)]; nlinarith
  have hq1 : a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2) < 1 := by nlinarith
  rw [polar_integral_eq_tsum_setIntegral hb hba hc hH hlam_eq hlam hq1,
    ← tsum_mul_left,
    tsum_congr fun p ↦ tripleSurfaceTerm_p_eval hb hba hc hlam hxq p,
    tsum_mul_left,
    tsum_tripleSurfaceTerm_fubini (summable_tripleSurfaceTerm hx0 hx1 hy0 hy1 hq0 hxq)]
  congr 1
  refine tsum_congr fun m ↦ tsum_congr fun n ↦ tsum_congr fun p ↦ ?_
  have hnx : -(1 - b ^ 2 / a ^ 2) = b ^ 2 / a ^ 2 - 1 := by ring
  have hnq : -(a ^ 2 * (lam ^ 2 - 1) / (c ^ 2 * lam ^ 2)) =
      a ^ 2 * (1 - lam ^ 2) / (c ^ 2 * lam ^ 2) := by ring
  rw [tripleSurfaceTerm_def, hnx, hnq]

end Papers.arxiv_2210_08446
