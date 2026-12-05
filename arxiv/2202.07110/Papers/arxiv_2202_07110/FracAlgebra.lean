module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.Equivalences

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Fractional Periodic Sobolev Algebra, Discrete Young Convolution, and Helmholtz Bridges

This module develops the reusable algebraic and analytic infrastructure on
`RealFracSobolev (Fin 1) s` needed for energy estimates in supercritical fractional Sobolev spaces
(`1 / 2 < σ` / `3 / 2 < s`):
1. Constant embeddings `constFrac s α` and their Fourier, evaluation, and derivative laws.
2. Discrete $\ell^1 * \ell^2 \to \ell^2$ Young inequality and Cauchy–Schwarz weighted coefficient
   bounds on `(Fin 1 → ℤ) → ℝ`.
3. The Banach algebra multiplication `fracMul` (`1 / 2 < σ`), natural-number powers `fracMulPow`,
   and Lipschitz polynomial bounds `exists_const_norm_fracMulPow_sub_le`.
4. Exact evaluation bridges `fracEval_helmholtzInvL` and `fracEval_helmholtzInvDerivL`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Complex Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Real

/-! ### 1. Constant Functions in `RealFracSobolev (Fin 1) s` -/

section ConstantFunctions

private lemma summable_single_torus {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : (Fin 1 → ℤ) → α) :
    Summable fun k : Fin 1 → ℤ ↦ if k = 0 then f k else 0 :=
  summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    have hne : k ≠ 0 := by simpa using hk
    simp [hne]

/-- Constant function `α` as an element of `RealFracSobolev (Fin 1) s` for any `s : ℝ`. -/
def constFrac (s α : ℝ) : RealFracSobolev (Fin 1) s :=
  RealFracSobolev.ofRealCoeffs (fun k : Fin 1 → ℤ ↦ if k = 0 then (α : ℂ) else 0)
    (fun k ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · have hnk : -k ≠ 0 := by simpa using hk
        simp [hk, hnk])
    ((summable_single_torus (fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ s * ‖(α : ℂ)‖ ^ 2)).congr
      fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
    ((summable_single_torus (fun _ : Fin 1 → ℤ ↦ ‖(α : ℂ)‖ ^ 2)).congr
      fun k ↦ by by_cases hk : k = 0 <;> simp [hk])

@[simp]
theorem mFourierCoeff_constFrac (s α : ℝ) (k : Fin 1 → ℤ) :
    mFourierCoeff (constFrac s α).toFracSobolev.val k = if k = 0 then (α : ℂ) else 0 :=
  RealFracSobolev.mFourierCoeff_ofRealCoeffs _ _ _ _ k

theorem fracEval_constFrac {s : ℝ} (hs : 1 / 2 < s) (α x : ℝ) :
    fracEval s (constFrac s α) x = α := by
  have hs' : (Fintype.card (Fin 1) : ℝ) / 2 < s := by simpa using hs
  rw [fracEval_apply, realSobolevRep_apply, sobolevRep_apply,
    ← RealFracSobolev.val_toFracSobolev]
  have heq : (fun n : Fin 1 → ℤ ↦
      mFourierCoeff (constFrac s α).toFracSobolev.val n *
        mFourier n (fun _ : Fin 1 ↦ (x : UnitAddCircle))) =
      fun n : Fin 1 → ℤ ↦ if n = 0 then (α : ℂ) else 0 := by
    ext n; by_cases hn : n = 0 <;> simp [hn, UnitAddTorus.mFourier_zero]
  rw [heq, tsum_ite_eq, Complex.ofReal_re]

@[simp]
theorem constFrac_zero (s : ℝ) : constFrac s 0 = 0 := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_constFrac, map_zero, ← FracSobolev.mFourierCoeffCLM_apply k 0, map_zero]
  split_ifs <;> simp

theorem constFrac_add (s α β : ℝ) : constFrac s (α + β) = constFrac s α + constFrac s β := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_constFrac, map_add, ← FracSobolev.mFourierCoeffCLM_apply k, map_add,
    FracSobolev.mFourierCoeffCLM_apply, FracSobolev.mFourierCoeffCLM_apply,
    mFourierCoeff_constFrac, mFourierCoeff_constFrac]
  split_ifs <;> simp

theorem constFrac_smul (s c α : ℝ) : constFrac s (c * α) = c • constFrac s α := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  have hsmul : (c • constFrac s α).toFracSobolev = (c : ℂ) • (constFrac s α).toFracSobolev := by
    rw [map_smul]; rfl
  rw [mFourierCoeff_constFrac, hsmul, ← FracSobolev.mFourierCoeffCLM_apply k, map_smul,
    FracSobolev.mFourierCoeffCLM_apply, mFourierCoeff_constFrac]
  split_ifs <;> simp

@[simp]
theorem toLower_constFrac {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : ℝ) :
    RealFracSobolev.toLower h (constFrac s₂ α) = constFrac s₁ α := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower,
    mFourierCoeff_constFrac, mFourierCoeff_constFrac]

theorem toRealFracSobolev_const {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    (PeriodicSobolev.const m α).toRealFracSobolev = constFrac (m : ℝ) α := by
  have hm' : (1 / 2 : ℝ) < (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  refine fracEval_injective hm' (funext fun x ↦ ?_)
  rw [fracEval_toRealFracSobolev hm, PeriodicSobolev.evalLift_const, fracEval_constFrac hm']

@[simp]
theorem derivL_constFrac {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    RealFracSobolev.derivL hs (constFrac (s + 1) α) = 0 := by
  refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [RealFracSobolev.mFourierCoeff_derivL, mFourierCoeff_constFrac, map_zero,
    ← FracSobolev.mFourierCoeffCLM_apply k 0, map_zero]
  by_cases hk : k = 0 <;> simp [hk]

@[simp]
theorem fracDeriv_constFrac {s : ℝ} (hs : 3 / 2 < s) (α : ℝ) :
    fracDeriv hs (constFrac s α) = 0 := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  refine fracEval_injective hs1 (funext fun x ↦ ?_)
  have h1 : HasDerivAt (fracEval s (constFrac s α))
      (fracEval (s - 1) (fracDeriv hs (constFrac s α)) x) x :=
    hasDerivAt_fracEval hs (constFrac s α) x
  have h2 : HasDerivAt (fracEval s (constFrac s α)) 0 x := by
    rw [show fracEval s (constFrac s α) = fun _ : ℝ ↦ α from
      funext (fracEval_constFrac (by linarith) α)]
    exact hasDerivAt_const x α
  rw [h1.unique h2, fracEval_zero]

end ConstantFunctions

/-! ### 2. Discrete Young Inequality and Torus Bracket Bounds -/

section DiscreteYoung

/-- Cauchy–Schwarz summability and $\ell^2$ bound for arbitrary index types. -/
theorem cs_summable_tsum_le {ι : Type*} {a b : ι → ℝ}
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    Summable (fun i ↦ |a i * b i|) ∧
      ∑' i, |a i * b i| ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hsum : Summable fun i ↦ |a i * b i| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ by
        rw [abs_mul]
        nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)])
      ((ha.add hb).div_const 2)
  refine ⟨hsum, ?_⟩
  refine hsum.tsum_le_of_sum_le fun S ↦ ?_
  have hfin := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ |a i|) (fun i ↦ |b i|)
  have h1 : ∑ i ∈ S, |a i| ^ 2 ≤ ∑' i, a i ^ 2 := by
    simpa only [sq_abs] using ha.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
  have h2 : ∑ i ∈ S, |b i| ^ 2 ≤ ∑' i, b i ^ 2 := by
    simpa only [sq_abs] using hb.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
  have hprod : (∑ i ∈ S, |a i * b i|) ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
    calc (∑ i ∈ S, |a i * b i|) ^ 2
        = (∑ i ∈ S, |a i| * |b i|) ^ 2 := by simp_rw [abs_mul]
      _ ≤ (∑ i ∈ S, |a i| ^ 2) * (∑ i ∈ S, |b i| ^ 2) := hfin
      _ ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := mul_le_mul h1 h2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hprod
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsqrt

/-- Product-space summability of non-negative separable functions. -/
theorem summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hf : Summable f) (hg : Summable g) :
    Summable fun p : α × β ↦ f p.1 * g p.2 := by
  refine (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))).2
    ⟨fun x ↦ hg.mul_left (f x), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

/-- Discrete Young convolution inequality $\ell^1 * \ell^2 \to \ell^2$ on `Fin 1 → ℤ`. -/
theorem discrete_young_l1_l2 {a b : (Fin 1 → ℤ) → ℝ}
    (ha : Summable fun j ↦ |a j|) (hb : Summable fun k ↦ b k ^ 2) :
    (∀ n, Summable fun j ↦ |a j * b (n - j)|) ∧
      Summable (fun n ↦ (∑' j, |a j * b (n - j)|) ^ 2) ∧
      ∑' n, (∑' j, |a j * b (n - j)|) ^ 2 ≤ (∑' j, |a j|) ^ 2 * ∑' k, b k ^ 2 := by
  set A := ∑' j, |a j|
  set B := ∑' k, b k ^ 2
  have hA0 : 0 ≤ A := tsum_nonneg fun _ ↦ abs_nonneg _
  have hB0 : 0 ≤ B := tsum_nonneg fun _ ↦ sq_nonneg _
  have hble : ∀ k, b k ^ 2 ≤ B := fun k ↦ hb.le_tsum k (fun _ _ ↦ sq_nonneg _)
  have hsum_j : ∀ n, Summable fun j ↦ |a j * b (n - j)| := fun n ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
      ((ha.mul_left (Real.sqrt B)).congr fun j ↦ mul_comm _ _)
    rw [abs_mul]
    have hbj : |b (n - j)| ≤ Real.sqrt B := by
      have hs := Real.sqrt_le_sqrt (hble (n - j))
      rwa [Real.sqrt_sq_eq_abs] at hs
    exact mul_le_mul_of_nonneg_left hbj (abs_nonneg _)
  have hprod_sum :
      Summable (fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ |a p.2| * b (p.1 - p.2) ^ 2) := by
    let e : (Fin 1 → ℤ) × (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
      { toFun := fun p ↦ (p.1 + p.2, p.2)
        invFun := fun p ↦ (p.1 - p.2, p.2)
        left_inv := fun ⟨k, j⟩ ↦ by simp
        right_inv := fun ⟨n, j⟩ ↦ by simp }
    rw [← e.summable_iff]
    have h0 := summable_prod_mul_of_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) ha hb
    refine ((Equiv.prodComm (Fin 1 → ℤ) (Fin 1 → ℤ)).summable_iff.mpr h0).congr fun p ↦ ?_
    simp [e]
  have hrow_sum : ∀ n, Summable fun j ↦ |a j| * b (n - j) ^ 2 := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ mul_le_mul_of_nonneg_left (hble (n - j)) (abs_nonneg _))
      (ha.mul_right B)
  have hpt : ∀ n, (∑' j, |a j * b (n - j)|) ^ 2 ≤ A * ∑' j, |a j| * b (n - j) ^ 2 := fun n ↦ by
    have hcs := cs_summable_tsum_le (a := fun j ↦ Real.sqrt |a j|)
      (b := fun j ↦ Real.sqrt |a j| * |b (n - j)|)
      (ha.congr fun j ↦ (Real.sq_sqrt (abs_nonneg _)).symm)
      ((hrow_sum n).congr fun j ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs])
    have heq1 : (fun j ↦ |Real.sqrt |a j| * (Real.sqrt |a j| * |b (n - j)|)|) =
        fun j ↦ |a j * b (n - j)| := by
      ext j
      rw [abs_of_nonneg (by positivity), ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
    have heq2 : ∑' j, Real.sqrt |a j| ^ 2 = A := by
      simp_rw [Real.sq_sqrt (abs_nonneg _)]; rfl
    have heq3 : ∑' j, (Real.sqrt |a j| * |b (n - j)|) ^ 2 = ∑' j, |a j| * b (n - j) ^ 2 := by
      refine tsum_congr fun j ↦ ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [heq1, heq2, heq3] at hcs
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hcs.2 2
    rwa [mul_pow, Real.sq_sqrt hA0,
      Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)] at hsq
  have houter : Summable fun n ↦ ∑' j, |a j| * b (n - j) ^ 2 :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hprod_sum |>.2
  have hsum_sq : Summable fun n ↦ (∑' j, |a j * b (n - j)|) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (houter.mul_left A)
  have htsum_eq : ∑' n, ∑' j, |a j| * b (n - j) ^ 2 = A * B := by
    rw [← hprod_sum.tsum_prod' hrow_sum]
    let e : (Fin 1 → ℤ) × (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) × (Fin 1 → ℤ) :=
      { toFun := fun p ↦ (p.2, p.1 - p.2)
        invFun := fun p ↦ (p.1 + p.2, p.1)
        left_inv := fun ⟨n, j⟩ ↦ by simp
        right_inv := fun ⟨j, k⟩ ↦ by simp }
    have hprod_ab : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ |a p.1| * b p.2 ^ 2 :=
      summable_prod_mul_of_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _) ha hb
    exact (e.tsum_eq (fun q : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ |a q.1| * b q.2 ^ 2)).trans
      (ha.tsum_mul_tsum hb hprod_ab).symm
  refine ⟨hsum_j, hsum_sq, ?_⟩
  calc ∑' n, (∑' j, |a j * b (n - j)|) ^ 2
      ≤ ∑' n, A * ∑' j, |a j| * b (n - j) ^ 2 :=
        hsum_sq.tsum_le_tsum hpt (houter.mul_left A)
    _ = A * ∑' n, ∑' j, |a j| * b (n - j) ^ 2 := tsum_mul_left
    _ = A ^ 2 * B := by rw [htsum_eq]; ring

/-- Peetre-type weight inequality `⟨n⟩^r ≤ 2^r (⟨j⟩^r + ⟨n - j⟩^r)` for `0 ≤ r`. -/
theorem torusBracketSq_submul_rpow_half_real {r : ℝ} (hr : 0 ≤ r) (n j : Fin 1 → ℤ) :
    torusBracketSq n ^ (r / 2) ≤
      2 ^ r * (torusBracketSq j ^ (r / 2) + torusBracketSq (n - j) ^ (r / 2)) := by
  have hbr : torusBracketSq n ≤ 4 * max (torusBracketSq j) (torusBracketSq (n - j)) := by
    simp only [torusBracketSq_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.sub_apply, Int.cast_sub]
    have hsplit : (n 0 : ℝ) = (j 0 : ℝ) + ((n 0 : ℝ) - (j 0 : ℝ)) := by ring
    have hsq : (n 0 : ℝ) ^ 2 ≤ 2 * (j 0 : ℝ) ^ 2 + 2 * ((n 0 : ℝ) - (j 0 : ℝ)) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg ((j 0 : ℝ) - ((n 0 : ℝ) - (j 0 : ℝ)))]
    have h1 : 1 + (j 0 : ℝ) ^ 2 ≤ max (1 + (j 0 : ℝ) ^ 2) (1 + ((n 0 : ℝ) - (j 0 : ℝ)) ^ 2) :=
      le_max_left _ _
    have h2 : 1 + ((n 0 : ℝ) - (j 0 : ℝ)) ^ 2 ≤
        max (1 + (j 0 : ℝ) ^ 2) (1 + ((n 0 : ℝ) - (j 0 : ℝ)) ^ 2) := le_max_right _ _
    linarith
  have hr2 : 0 ≤ r / 2 := by linarith
  have hmax_nn : 0 ≤ max (torusBracketSq j) (torusBracketSq (n - j)) :=
    le_trans (torusBracketSq_pos j).le (le_max_left _ _)
  have h4 : (4 : ℝ) ^ (r / 2) = 2 ^ r := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  have hpow : torusBracketSq n ^ (r / 2) ≤
      2 ^ r * max (torusBracketSq j) (torusBracketSq (n - j)) ^ (r / 2) := by
    have h1 := Real.rpow_le_rpow (torusBracketSq_pos n).le hbr hr2
    rwa [Real.mul_rpow (by norm_num) hmax_nn, h4] at h1
  have hmax_pow : max (torusBracketSq j) (torusBracketSq (n - j)) ^ (r / 2) ≤
      torusBracketSq j ^ (r / 2) + torusBracketSq (n - j) ^ (r / 2) := by
    rcases le_total (torusBracketSq j) (torusBracketSq (n - j)) with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (torusBracketSq_rpow_nonneg _ _)
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (torusBracketSq_rpow_nonneg _ _)
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg zero_le_two _))

/-- Weighted $\ell^1$ Fourier coefficient bound from $H^s(\mathbb{S})$ when `1 / 2 < s - r`. -/
theorem summable_torusBracketSq_mul_norm_le {s r : ℝ} (hgt : 1 / 2 < s - r)
    (u : RealFracSobolev (Fin 1) s) :
    Summable (fun k : Fin 1 → ℤ ↦
        torusBracketSq k ^ (r / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖) ∧
      ∑' k : Fin 1 → ℤ, torusBracketSq k ^ (r / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖ ≤
        Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-(s - r))) * ‖u‖ := by
  have hsub : Summable fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ (-(s - r)) :=
    summable_torusBracketSq_rpow_neg (d := Fin 1) (by simpa using hgt)
  have hu2 : Summable fun k : Fin 1 → ℤ ↦
      (torusBracketSq k ^ (s / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖) ^ 2 := by
    refine ((FracSobolev.hasSum_norm_sq u.toFracSobolev).summable).congr fun k ↦ ?_
    rw [mul_pow, ← Real.rpow_two (torusBracketSq k ^ (s / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  have hcs := cs_summable_tsum_le
    (a := fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ (-(s - r) / 2))
    (b := fun k : Fin 1 → ℤ ↦ torusBracketSq k ^ (s / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖)
    (hsub.congr fun k ↦ by
      rw [← Real.rpow_two (torusBracketSq k ^ (-(s - r) / 2)),
        ← Real.rpow_mul (torusBracketSq_pos k).le]
      congr 1; ring)
    hu2
  have heq : (fun k : Fin 1 → ℤ ↦
      |torusBracketSq k ^ (-(s - r) / 2) *
        (torusBracketSq k ^ (s / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖)|) =
      fun k : Fin 1 → ℤ ↦
        torusBracketSq k ^ (r / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖ := by
    ext k
    have hnn : 0 ≤ torusBracketSq k ^ (-(s - r) / 2) *
        (torusBracketSq k ^ (s / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖) :=
      mul_nonneg (torusBracketSq_rpow_nonneg _ _)
        (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _))
    rw [abs_of_nonneg hnn, ← mul_assoc, ← torusBracketSq_rpow_add,
      show -(s - r) / 2 + s / 2 = r / 2 by ring]
  have heq_a : ∑' k : Fin 1 → ℤ, (torusBracketSq k ^ (-(s - r) / 2)) ^ 2 =
      ∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-(s - r)) := by
    refine tsum_congr fun k ↦ ?_
    rw [← Real.rpow_two (torusBracketSq k ^ (-(s - r) / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le]
    congr 1; ring
  have heq_b : ∑' k : Fin 1 → ℤ,
      (torusBracketSq k ^ (s / 2) * ‖mFourierCoeff u.toFracSobolev.val k‖) ^ 2 = ‖u‖ ^ 2 := by
    rw [← RealFracSobolev.norm_toFracSobolev u, FracSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, ← Real.rpow_two (torusBracketSq k ^ (s / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  rw [heq, heq_a, heq_b, Real.sqrt_sq (norm_nonneg u)] at hcs
  exact hcs

end DiscreteYoung

/-! ### 3. Multiplication Algebra `fracMul` and Polynomial Powers `fracMulPow` -/

section MultiplicationAlgebra

private lemma mFourierCoeff_realSobolevRep_mul {σ₁ σ₂ : ℝ} (hσ₁ : 1 / 2 < σ₁) (hσ₂ : 1 / 2 < σ₂)
    (u : RealFracSobolev (Fin 1) σ₁) (v : RealFracSobolev (Fin 1) σ₂) (n : Fin 1 → ℤ) :
    mFourierCoeff
        (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 1)))
          (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ
            ⟨fun z ↦ realSobolevRep u.val z * realSobolevRep v.val z,
              (continuous_realSobolevRep (by simpa using hσ₁) u.mem).mul
                (continuous_realSobolevRep (by simpa using hσ₂) v.mem)⟩)) n =
      ∑' j : Fin 1 → ℤ,
        mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (n - j) := by
  let cu := fun j ↦ mFourierCoeff u.toFracSobolev.val j
  let cv := fun k ↦ mFourierCoeff v.toFracSobolev.val k
  have hcu_sum : Summable fun j ↦ ‖cu j‖ := by
    simpa only [Real.rpow_zero, one_mul, zero_div] using
      (summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) u).1
  have hcv_sum : Summable fun k ↦ ‖cv k‖ := by
    simpa only [Real.rpow_zero, one_mul, zero_div] using
      (summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) v).1
  let F : UnitAddTorus (Fin 1) → ℝ := fun z ↦ realSobolevRep u.val z * realSobolevRep v.val z
  have hFc : Continuous F :=
    (continuous_realSobolevRep (by simpa using hσ₁) u.mem).mul
      (continuous_realSobolevRep (by simpa using hσ₂) v.mem)
  let F_lp : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    ContinuousMap.toLp 2 volume ℝ ⟨F, hFc⟩
  have hae : (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 1))) F_lp :
      UnitAddTorus (Fin 1) → ℂ) =ᵐ[volume] fun z ↦ (F z : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL F_lp,
      ContinuousMap.coeFn_toAEEqFun volume ⟨F, hFc⟩] with z hz1 hz2
    dsimp only [F_lp] at hz1 hz2 ⊢
    rw [hz1, Complex.ofRealCLM_apply]; exact congrArg Complex.ofReal hz2
  have hm_eq : mFourierCoeff
      (Complex.ofRealCLM.compLpL 2 (volume : Measure (UnitAddTorus (Fin 1))) F_lp) n =
      ∫ z : UnitAddTorus (Fin 1), mFourier (-n) z • (F z : ℂ) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hm_eq]
  have hprod_norm : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ ‖cu p.1‖ * ‖cv p.2‖ :=
    summable_prod_mul_of_nonneg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hcu_sum hcv_sum
  have hprod_sum : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ cu p.1 * cv p.2 :=
    Summable.of_norm (hprod_norm.congr fun p ↦ (norm_mul _ _).symm)
  have hpt : ∀ z : UnitAddTorus (Fin 1),
      mFourier (-n) z • (F z : ℂ) =
        ∑' p : (Fin 1 → ℤ) × (Fin 1 → ℤ),
          (cu p.1 * cv p.2) * mFourier (p.1 + p.2 - n) z := fun z ↦ by
    have hu_rep : (realSobolevRep u.val z : ℂ) = ∑' j, cu j * mFourier j z := by
      rw [ofReal_realSobolevRep (by simpa using hσ₁) u.mem z, sobolevRep_apply,
        ← RealFracSobolev.val_toFracSobolev]
    have hv_rep : (realSobolevRep v.val z : ℂ) = ∑' k, cv k * mFourier k z := by
      rw [ofReal_realSobolevRep (by simpa using hσ₂) v.mem z, sobolevRep_apply,
        ← RealFracSobolev.val_toFracSobolev]
    have hu_z : Summable fun j ↦ cu j * mFourier j z :=
      Summable.of_norm (hcu_sum.congr fun j ↦ by rw [norm_mul, norm_mFourier_apply, mul_one])
    have hv_z : Summable fun k ↦ cv k * mFourier k z :=
      Summable.of_norm (hcv_sum.congr fun k ↦ by rw [norm_mul, norm_mFourier_apply, mul_one])
    have hp_z : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦
        (cu p.1 * mFourier p.1 z) * (cv p.2 * mFourier p.2 z) :=
      Summable.of_norm (hprod_norm.congr fun p ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply,
          mul_one, mul_one])
    dsimp only [F]
    rw [Complex.ofReal_mul, hu_rep, hv_rep, hu_z.tsum_mul_tsum hv_z hp_z, smul_eq_mul,
      ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [show p.1 + p.2 - n = -n + (p.1 + p.2) by abel, mFourier_add, mFourier_add]
    ring
  simp_rw [hpt]
  have hF_int : ∀ p : (Fin 1 → ℤ) × (Fin 1 → ℤ),
      Integrable (fun z : UnitAddTorus (Fin 1) ↦
        (cu p.1 * cv p.2) * mFourier (p.1 + p.2 - n) z) volume := fun p ↦
    ((mFourier (p.1 + p.2 - n)).continuous.const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hF_norm_sum : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦
      ∫ z : UnitAddTorus (Fin 1), ‖(cu p.1 * cv p.2) * mFourier (p.1 + p.2 - n) z‖ := by
    refine hprod_norm.congr fun p ↦ ?_
    have heq : (fun z : UnitAddTorus (Fin 1) ↦
        ‖(cu p.1 * cv p.2) * mFourier (p.1 + p.2 - n) z‖) =
        fun _ ↦ ‖cu p.1‖ * ‖cv p.2‖ := by
      ext z; rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one]
    rw [heq, integral_const, MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum).tsum_eq]
  have hint_eval : (fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦
      ∫ z : UnitAddTorus (Fin 1), (cu p.1 * cv p.2) * mFourier (p.1 + p.2 - n) z) =
      fun p ↦ if p.2 = n - p.1 then cu p.1 * cv p.2 else 0 := by
    ext p
    rw [integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
    have hiff : p.1 + p.2 - n = 0 ↔ p.2 = n - p.1 := by
      constructor <;> intro h
      · exact eq_sub_of_add_eq' (sub_eq_zero.mp h)
      · rw [h]; abel
    by_cases h : p.1 + p.2 - n = 0
    · simp [hiff.mp h]
    · have hne : p.2 ≠ n - p.1 := mt hiff.mpr h
      simp [h, hne]
  rw [hint_eval]
  have hsum_ite : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦
      if p.2 = n - p.1 then cu p.1 * cv p.2 else 0 :=
    Summable.of_norm_bounded_eventually (g := fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ ‖cu p.1 * cv p.2‖)
      (hprod_norm.congr fun p ↦ (norm_mul _ _).symm)
      (Eventually.of_forall fun p ↦ by
        by_cases hp : p.2 = n - p.1
        · simp only [hp, ↓reduceIte, le_refl]
        · simp only [hp, ↓reduceIte, norm_zero]; positivity)
  rw [hsum_ite.tsum_prod' (fun b ↦ summable_of_ne_finset_zero (s := {n - b})
    fun c hc ↦ by
      have hne : c ≠ n - b := by simpa using hc
      simp [hne])]
  refine tsum_congr fun j ↦ tsum_ite_eq (n - j) _

private lemma fracMul_pt_sq_le {σ : ℝ} (hσ : 1 / 2 < σ) {cu cv : (Fin 1 → ℤ) → ℂ} {n : Fin 1 → ℤ}
    (hy1_n : Summable fun k ↦ |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|)
    (hy2_n : Summable fun j ↦ |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) :
    torusBracketSq n ^ σ * ‖∑' j, cu j * cv (n - j)‖ ^ 2 ≤
      2 * (2 ^ σ) ^ 2 *
        ((∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|) ^ 2 +
          (∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2) := by
  have hterm : Summable fun j ↦ ‖cu j * cv (n - j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      have hnn : 0 ≤ ‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖) :=
        mul_nonneg (norm_nonneg _)
          (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _))
      rw [norm_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_torusBracketSq_rpow (by linarith) _))
        (norm_nonneg _)) hy2_n
  have hsub1 : Summable fun j ↦
      torusBracketSq n ^ (σ / 2) * (‖cu j‖ * ‖cv (n - j)‖) :=
    (hterm.congr fun j ↦ norm_mul _ _).mul_left _
  let e : (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) :=
    { toFun := fun k ↦ n - k, invFun := fun j ↦ n - j,
      left_inv := fun k ↦ sub_sub_cancel n k, right_inv := fun j ↦ sub_sub_cancel n j }
  have h1sum : Summable fun j ↦ (torusBracketSq j ^ (σ / 2) * ‖cu j‖) * ‖cv (n - j)‖ := by
    refine (e.summable_iff.mpr hy1_n).congr fun j ↦ ?_
    have hnn : 0 ≤ ‖cv (n - j)‖ * (torusBracketSq j ^ (σ / 2) * ‖cu j‖) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _))
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, sub_sub_cancel]
    rw [abs_of_nonneg hnn]
    ring
  have h2sum : Summable fun j ↦ ‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖) :=
    hy2_n.congr fun j ↦ abs_of_nonneg
      (mul_nonneg (norm_nonneg _) (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)))
  have hle_j : ∀ j, torusBracketSq n ^ (σ / 2) * (‖cu j‖ * ‖cv (n - j)‖) ≤
      2 ^ σ * ((torusBracketSq j ^ (σ / 2) * ‖cu j‖) * ‖cv (n - j)‖ +
        ‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)) := fun j ↦ by
    have hbr := torusBracketSq_submul_rpow_half_real (by linarith : 0 ≤ σ) n j
    calc torusBracketSq n ^ (σ / 2) * (‖cu j‖ * ‖cv (n - j)‖)
        ≤ 2 ^ σ * (torusBracketSq j ^ (σ / 2) + torusBracketSq (n - j) ^ (σ / 2)) *
            (‖cu j‖ * ‖cv (n - j)‖) :=
          mul_le_mul_of_nonneg_right hbr (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hsum_eq1 : ∑' j, (torusBracketSq j ^ (σ / 2) * ‖cu j‖) * ‖cv (n - j)‖ =
      ∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)| := by
    have he := e.tsum_eq
      (fun j ↦ (torusBracketSq j ^ (σ / 2) * ‖cu j‖) * ‖cv (n - j)‖)
    rw [← he]
    refine tsum_congr fun k ↦ ?_
    have hnn : 0 ≤ ‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _))
    simp only [e, Equiv.coe_fn_mk, sub_sub_cancel]
    rw [abs_of_nonneg hnn]
    ring
  have hsum_eq2 : ∑' j, ‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖) =
      ∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)| :=
    tsum_congr fun j ↦ (abs_of_nonneg
      (mul_nonneg (norm_nonneg _)
        (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)))).symm
  have hnorm : torusBracketSq n ^ (σ / 2) * ‖∑' j, cu j * cv (n - j)‖ ≤
      2 ^ σ * (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)| +
        ∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) := by
    calc torusBracketSq n ^ (σ / 2) * ‖∑' j, cu j * cv (n - j)‖
        ≤ torusBracketSq n ^ (σ / 2) * ∑' j, ‖cu j * cv (n - j)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm)
            (torusBracketSq_rpow_nonneg _ _)
      _ = ∑' j, torusBracketSq n ^ (σ / 2) * (‖cu j‖ * ‖cv (n - j)‖) := by
          rw [← tsum_mul_left]; refine tsum_congr fun j ↦ by rw [norm_mul]
      _ ≤ ∑' j, 2 ^ σ * ((torusBracketSq j ^ (σ / 2) * ‖cu j‖) * ‖cv (n - j)‖ +
            ‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)) :=
          hsub1.tsum_le_tsum hle_j ((h1sum.add h2sum).mul_left _)
      _ = 2 ^ σ * (∑' j, (torusBracketSq j ^ (σ / 2) * ‖cu j‖) * ‖cv (n - j)‖ +
            ∑' j, ‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)) := by
          rw [tsum_mul_left, h1sum.tsum_add h2sum]
      _ = _ := by rw [hsum_eq1, hsum_eq2]
  have hsq := pow_le_pow_left₀
    (mul_nonneg (torusBracketSq_rpow_nonneg _ _) (norm_nonneg _)) hnorm 2
  rw [mul_pow, ← Real.rpow_two (torusBracketSq n ^ _),
    ← Real.rpow_mul (torusBracketSq_pos n).le, div_mul_cancel₀ _ two_ne_zero] at hsq
  have h2 :
      (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)| +
        ∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2 ≤
      2 * ((∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|) ^ 2 +
        (∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2) := by
    nlinarith [sq_nonneg
      (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)| -
        ∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|)]
  calc torusBracketSq n ^ σ * ‖∑' j, cu j * cv (n - j)‖ ^ 2
      ≤ (2 ^ σ * (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)| +
          ∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|)) ^ 2 := hsq
    _ = (2 ^ σ) ^ 2 *
          (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)| +
            ∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2 :=
        mul_pow _ _ _
    _ ≤ (2 ^ σ) ^ 2 * (2 *
          ((∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|) ^ 2 +
            (∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- Pointwise multiplication on `RealFracSobolev (Fin 1) σ` for `1 / 2 < σ`. -/
def fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u v : RealFracSobolev (Fin 1) σ) :
    RealFracSobolev (Fin 1) σ :=
  ⟨ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 1))) ℝ
    ⟨fun z ↦ realSobolevRep u.val z * realSobolevRep v.val z,
      (continuous_realSobolevRep (by simpa using hσ) u.mem).mul
        (continuous_realSobolevRep (by simpa using hσ) v.mem)⟩, by
    rw [memRealFracSobolev_def, memFracSobolev_iff]
    let cu := fun j ↦ mFourierCoeff u.toFracSobolev.val j
    let cv := fun k ↦ mFourierCoeff v.toFracSobolev.val k
    have hcu_l1 := (summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) u).1
    have hcv_l1 := (summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) v).1
    have hcu_l2 : Summable fun j ↦ (torusBracketSq j ^ (σ / 2) * ‖cu j‖) ^ 2 := by
      refine (FracSobolev.hasSum_norm_sq u.toFracSobolev).summable.congr fun j ↦ ?_
      rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ (σ / 2)),
        ← Real.rpow_mul (torusBracketSq_pos j).le, div_mul_cancel₀ _ two_ne_zero]
    have hcv_l2 : Summable fun k ↦ (torusBracketSq k ^ (σ / 2) * ‖cv k‖) ^ 2 := by
      refine (FracSobolev.hasSum_norm_sq v.toFracSobolev).summable.congr fun k ↦ ?_
      rw [mul_pow, ← Real.rpow_two (torusBracketSq k ^ (σ / 2)),
        ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
    have hy1 := discrete_young_l1_l2
      (a := fun k ↦ ‖cv k‖) (b := fun j ↦ torusBracketSq j ^ (σ / 2) * ‖cu j‖)
      (hcv_l1.congr fun k ↦ by
        dsimp only [cv]; rw [zero_div, Real.rpow_zero, one_mul, abs_norm])
      hcu_l2
    have hy2 := discrete_young_l1_l2
      (a := fun j ↦ ‖cu j‖) (b := fun k ↦ torusBracketSq k ^ (σ / 2) * ‖cv k‖)
      (hcu_l1.congr fun j ↦ by
        dsimp only [cu]; rw [zero_div, Real.rpow_zero, one_mul, abs_norm])
      hcv_l2
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ _) (sq_nonneg _)) (fun n ↦ ?_)
      ((hy1.2.1.add hy2.2.1).mul_left (2 * (2 ^ σ) ^ 2))
    rw [mFourierCoeff_realSobolevRep_mul hσ hσ u v n]
    exact fracMul_pt_sq_le hσ (hy1.1 n) (hy2.1 n)⟩

theorem mFourierCoeff_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u v : RealFracSobolev (Fin 1) σ)
    (n : Fin 1 → ℤ) :
    mFourierCoeff (fracMul hσ u v).toFracSobolev.val n =
      ∑' j : Fin 1 → ℤ,
        mFourierCoeff u.toFracSobolev.val j * mFourierCoeff v.toFracSobolev.val (n - j) := by
  rw [RealFracSobolev.val_toFracSobolev]
  exact mFourierCoeff_realSobolevRep_mul hσ hσ u v n

@[simp]
theorem fracEval_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u v : RealFracSobolev (Fin 1) σ) (x : ℝ) :
    fracEval σ (fracMul hσ u v) x = fracEval σ u x * fracEval σ v x := by
  have hσ' : (Fintype.card (Fin 1) : ℝ) / 2 < σ := by simpa using hσ
  have hc_prod : Continuous fun z : UnitAddTorus (Fin 1) ↦
      realSobolevRep u.val z * realSobolevRep v.val z :=
    (continuous_realSobolevRep hσ' u.mem).mul (continuous_realSobolevRep hσ' v.mem)
  have hae : (realSobolevRep (fracMul hσ u v).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun z ↦ realSobolevRep u.val z * realSobolevRep v.val z := by
    have h1 := realSobolevRep_ae_eq hσ' (fracMul hσ u v).mem
    have h2 : ((fracMul hσ u v).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        fun z ↦ realSobolevRep u.val z * realSobolevRep v.val z :=
      ContinuousMap.coeFn_toAEEqFun volume ⟨_, hc_prod⟩
    filter_upwards [h1, h2] with z hz1 hz2
    exact hz1.symm.trans hz2
  have heq : (realSobolevRep (fracMul hσ u v).val : UnitAddTorus (Fin 1) → ℝ) =
      fun z ↦ realSobolevRep u.val z * realSobolevRep v.val z :=
    ((continuous_realSobolevRep hσ' (fracMul hσ u v).mem).ae_eq_iff_eq volume hc_prod).mp hae
  simpa only [fracEval_apply] using congrFun heq (fun _ ↦ (x : UnitAddCircle))

/-- Banach algebra estimate `‖fracMul hσ u v‖ ≤ C * ‖u‖ * ‖v‖` on `RealFracSobolev (Fin 1) σ`
(`1 / 2 < σ`). -/
theorem exists_const_norm_fracMul_le {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C > 0, ∀ u v : RealFracSobolev (Fin 1) σ, ‖fracMul hσ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  set S := Real.sqrt (∑' k : Fin 1 → ℤ, torusBracketSq k ^ (-σ))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  refine ⟨2 * (2 ^ σ) * (S + 1), by positivity, fun u v ↦ ?_⟩
  let cu := fun j ↦ mFourierCoeff u.toFracSobolev.val j
  let cv := fun k ↦ mFourierCoeff v.toFracSobolev.val k
  have hcu_b := summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) u
  have hcv_b := summable_torusBracketSq_mul_norm_le (r := 0) (by linarith) v
  have hcu_l2 : Summable fun j ↦ (torusBracketSq j ^ (σ / 2) * ‖cu j‖) ^ 2 := by
    refine (FracSobolev.hasSum_norm_sq u.toFracSobolev).summable.congr fun j ↦ ?_
    rw [mul_pow, ← Real.rpow_two (torusBracketSq j ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos j).le, div_mul_cancel₀ _ two_ne_zero]
  have hcv_l2 : Summable fun k ↦ (torusBracketSq k ^ (σ / 2) * ‖cv k‖) ^ 2 := by
    refine (FracSobolev.hasSum_norm_sq v.toFracSobolev).summable.congr fun k ↦ ?_
    rw [mul_pow, ← Real.rpow_two (torusBracketSq k ^ (σ / 2)),
      ← Real.rpow_mul (torusBracketSq_pos k).le, div_mul_cancel₀ _ two_ne_zero]
  have hy1 := discrete_young_l1_l2
    (a := fun k ↦ ‖cv k‖) (b := fun j ↦ torusBracketSq j ^ (σ / 2) * ‖cu j‖)
    (hcv_b.1.congr fun k ↦ by
      dsimp only [cv]; rw [zero_div, Real.rpow_zero, one_mul, abs_norm])
    hcu_l2
  have hy2 := discrete_young_l1_l2
    (a := fun j ↦ ‖cu j‖) (b := fun k ↦ torusBracketSq k ^ (σ / 2) * ‖cv k‖)
    (hcu_b.1.congr fun j ↦ by
      dsimp only [cu]; rw [zero_div, Real.rpow_zero, one_mul, abs_norm])
    hcv_l2
  have hsq : ‖fracMul hσ u v‖ ^ 2 ≤ (2 * (2 ^ σ) * (S + 1) * ‖u‖ * ‖v‖) ^ 2 := by
    rw [← RealFracSobolev.norm_toFracSobolev, FracSobolev.norm_sq_eq_tsum]
    have hpt : ∀ n : Fin 1 → ℤ,
        torusBracketSq n ^ σ * ‖mFourierCoeff (fracMul hσ u v).toFracSobolev.val n‖ ^ 2 ≤
          2 * (2 ^ σ) ^ 2 *
            ((∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|) ^ 2 +
              (∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2) :=
      fun n ↦ by
      rw [mFourierCoeff_fracMul]
      exact fracMul_pt_sq_le hσ (hy1.1 n) (hy2.1 n)
    have hsum_lhs := (FracSobolev.hasSum_norm_sq (fracMul hσ u v).toFracSobolev).summable
    have hsum_rhs := (hy1.2.1.add hy2.2.1).mul_left (2 * (2 ^ σ) ^ 2)
    have h1 := hsum_lhs.tsum_le_tsum hpt hsum_rhs
    rw [tsum_mul_left, hy1.2.1.tsum_add hy2.2.1] at h1
    have hu_sq : ∑' j, (torusBracketSq j ^ (σ / 2) * ‖cu j‖) ^ 2 = ‖u‖ ^ 2 := by
      rw [← RealFracSobolev.norm_toFracSobolev u, FracSobolev.norm_sq_eq_tsum]
      refine tsum_congr fun j ↦ ?_
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos j).le,
        div_mul_cancel₀ _ two_ne_zero]
    have hv_sq : ∑' k, (torusBracketSq k ^ (σ / 2) * ‖cv k‖) ^ 2 = ‖v‖ ^ 2 := by
      rw [← RealFracSobolev.norm_toFracSobolev v, FracSobolev.norm_sq_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos k).le,
        div_mul_cancel₀ _ two_ne_zero]
    have hA_u : ∑' j, |‖cu j‖| ≤ S * ‖u‖ := by
      dsimp only [cu]
      simpa only [abs_norm, Real.rpow_zero, one_mul, zero_div, sub_zero] using hcu_b.2
    have hA_v : ∑' k, |‖cv k‖| ≤ S * ‖v‖ := by
      dsimp only [cv]
      simpa only [abs_norm, Real.rpow_zero, one_mul, zero_div, sub_zero] using hcv_b.2
    have hy1_b : ∑' n, (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|) ^ 2 ≤
        (S * ‖v‖) ^ 2 * ‖u‖ ^ 2 := by
      refine hy1.2.2.trans ?_
      rw [hu_sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hA_v 2) (sq_nonneg _)
    have hy2_b : ∑' n, (∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2 ≤
        (S * ‖u‖) ^ 2 * ‖v‖ ^ 2 := by
      refine hy2.2.2.trans ?_
      rw [hv_sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hA_u 2) (sq_nonneg _)
    refine h1.trans ?_
    calc 2 * (2 ^ σ) ^ 2 *
          (∑' n, (∑' k, |‖cv k‖ * (torusBracketSq (n - k) ^ (σ / 2) * ‖cu (n - k)‖)|) ^ 2 +
            ∑' n, (∑' j, |‖cu j‖ * (torusBracketSq (n - j) ^ (σ / 2) * ‖cv (n - j)‖)|) ^ 2)
        ≤ 2 * (2 ^ σ) ^ 2 * ((S * ‖v‖) ^ 2 * ‖u‖ ^ 2 + (S * ‖u‖) ^ 2 * ‖v‖ ^ 2) := by
          gcongr
      _ = 4 * (2 ^ σ) ^ 2 * S ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ 4 * (2 ^ σ) ^ 2 * (S + 1) ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
          have hS : S ^ 2 ≤ (S + 1) ^ 2 := pow_le_pow_left₀ hS0 (by linarith) 2
          gcongr
      _ = (2 * (2 ^ σ) * (S + 1) * ‖u‖ * ‖v‖) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (norm_nonneg u))
      (norm_nonneg v)) hsq

theorem fracMul_comm {σ : ℝ} (hσ : 1 / 2 < σ) (u v : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u v = fracMul hσ v u := by
  refine fracEval_injective hσ (funext fun x ↦ ?_); simp [mul_comm]

theorem fracMul_assoc {σ : ℝ} (hσ : 1 / 2 < σ) (u v w : RealFracSobolev (Fin 1) σ) :
    fracMul hσ (fracMul hσ u v) w = fracMul hσ u (fracMul hσ v w) := by
  refine fracEval_injective hσ (funext fun x ↦ ?_); simp [mul_assoc]

theorem fracMul_add {σ : ℝ} (hσ : 1 / 2 < σ) (u v w : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u (v + w) = fracMul hσ u v + fracMul hσ u w := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_add hσ, mul_add]

theorem add_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u v w : RealFracSobolev (Fin 1) σ) :
    fracMul hσ (u + v) w = fracMul hσ u w + fracMul hσ v w := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_add hσ, add_mul]

theorem fracMul_sub {σ : ℝ} (hσ : 1 / 2 < σ) (u v w : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u (v - w) = fracMul hσ u v - fracMul hσ u w := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_sub hσ, mul_sub]

theorem sub_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u v w : RealFracSobolev (Fin 1) σ) :
    fracMul hσ (u - v) w = fracMul hσ u w - fracMul hσ v w := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_sub hσ, sub_mul]

theorem smul_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (a : ℝ) (u v : RealFracSobolev (Fin 1) σ) :
    fracMul hσ (a • u) v = a • fracMul hσ u v := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_smul, mul_assoc]

theorem fracMul_smul {σ : ℝ} (hσ : 1 / 2 < σ) (a : ℝ) (u v : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u (a • v) = a • fracMul hσ u v := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_smul]; ring

theorem fracMul_neg {σ : ℝ} (hσ : 1 / 2 < σ) (u v : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u (-v) = -fracMul hσ u v := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_neg]

theorem neg_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u v : RealFracSobolev (Fin 1) σ) :
    fracMul hσ (-u) v = -fracMul hσ u v := by
  refine fracEval_injective hσ (funext fun x ↦ ?_)
  simp [fracEval_neg]

@[simp]
theorem fracMul_zero {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u 0 = 0 := by
  refine fracEval_injective hσ (funext fun x ↦ ?_); simp

@[simp]
theorem zero_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) :
    fracMul hσ 0 u = 0 := by
  refine fracEval_injective hσ (funext fun x ↦ ?_); simp

@[simp]
theorem fracMul_constFrac_one {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) :
    fracMul hσ u (constFrac σ 1) = u := by
  refine fracEval_injective hσ (funext fun x ↦ ?_); simp [fracEval_constFrac hσ]

@[simp]
theorem constFrac_one_fracMul {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) :
    fracMul hσ (constFrac σ 1) u = u := by
  refine fracEval_injective hσ (funext fun x ↦ ?_); simp [fracEval_constFrac hσ]

theorem fracMul_toLower {σ₁ σ₂ : ℝ} (hσ₁ : 1 / 2 < σ₁) (h : σ₁ ≤ σ₂)
    (u v : RealFracSobolev (Fin 1) σ₂) :
    fracMul hσ₁ (RealFracSobolev.toLower h u) (RealFracSobolev.toLower h v) =
      RealFracSobolev.toLower h (fracMul (hσ₁.trans_le h) u v) := by
  refine fracEval_injective hσ₁ (funext fun x ↦ ?_)
  simp

/-- Natural-number power in `RealFracSobolev (Fin 1) σ` (`1 / 2 < σ`). -/
def fracMulPow {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) :
    ℕ → RealFracSobolev (Fin 1) σ
  | 0 => constFrac σ 1
  | n + 1 => fracMul hσ (fracMulPow hσ u n) u

@[simp]
theorem fracMulPow_zero {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) :
    fracMulPow hσ u 0 = constFrac σ 1 := by rw [fracMulPow]

@[simp]
theorem fracMulPow_succ {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ) (n : ℕ) :
    fracMulPow hσ u (n + 1) = fracMul hσ (fracMulPow hσ u n) u := by rw [fracMulPow]

@[simp]
theorem fracEval_fracMulPow {σ : ℝ} (hσ : 1 / 2 < σ) (u : RealFracSobolev (Fin 1) σ)
    (n : ℕ) (x : ℝ) : fracEval σ (fracMulPow hσ u n) x = fracEval σ u x ^ n := by
  induction n with
  | zero => simp [fracMulPow_zero, fracEval_constFrac hσ]
  | succ n ih => rw [fracMulPow_succ, fracEval_fracMul, ih, pow_succ]

theorem toLower_fracMulPow {σ₁ σ₂ : ℝ} (hσ₁ : 1 / 2 < σ₁) (h : σ₁ ≤ σ₂)
    (u : RealFracSobolev (Fin 1) σ₂) (n : ℕ) :
    RealFracSobolev.toLower h (fracMulPow (hσ₁.trans_le h) u n) =
      fracMulPow hσ₁ (RealFracSobolev.toLower h u) n := by
  refine fracEval_injective hσ₁ (funext fun x ↦ ?_); simp

/-- Growth bound `‖fracMulPow hσ u n‖ ≤ C * (1 + ‖u‖) ^ n` (`1 / 2 < σ`). -/
theorem exists_const_norm_fracMulPow_le {σ : ℝ} (hσ : 1 / 2 < σ) (n : ℕ) :
    ∃ C > 0, ∀ u : RealFracSobolev (Fin 1) σ, ‖fracMulPow hσ u n‖ ≤ C * (1 + ‖u‖) ^ n := by
  obtain ⟨Cₘ, hCₘ, hmul⟩ := exists_const_norm_fracMul_le hσ
  have hpos1 : 0 < max ‖constFrac σ 1‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpos2 : 0 < max Cₘ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max ‖constFrac σ 1‖ 1 * (max Cₘ 1) ^ n, mul_pos hpos1 (pow_pos hpos2 n), fun u ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fracMulPow_succ]
    calc ‖fracMul hσ (fracMulPow hσ u n) u‖
        ≤ Cₘ * ‖fracMulPow hσ u n‖ * ‖u‖ := hmul _ _
      _ ≤ max Cₘ 1 * (max ‖constFrac σ 1‖ 1 * (max Cₘ 1) ^ n * (1 + ‖u‖) ^ n) * (1 + ‖u‖) := by
          gcongr
          · exact le_max_left _ _
          · linarith
      _ = max ‖constFrac σ 1‖ 1 * (max Cₘ 1) ^ (n + 1) * (1 + ‖u‖) ^ (n + 1) := by ring

/-- Local Lipschitz estimate for `fracMulPow` on `‖u‖, ‖v‖ ≤ M` (`1 / 2 < σ`). -/
theorem exists_const_norm_fracMulPow_sub_le {σ : ℝ} (hσ : 1 / 2 < σ) (n : ℕ) (M : ℝ)
    (hM : 0 ≤ M) :
    ∃ C > 0, ∀ u v : RealFracSobolev (Fin 1) σ, ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖fracMulPow hσ u n - fracMulPow hσ v n‖ ≤ C * ‖u - v‖ := by
  obtain ⟨Cₘ, hCₘ, hmul⟩ := exists_const_norm_fracMul_le hσ
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun u v _ _ ↦ ?_⟩
    simp [fracMulPow_zero]
  | succ n ih =>
    obtain ⟨Cₚ, hCₚ, hpow⟩ := exists_const_norm_fracMulPow_le hσ n
    obtain ⟨Cₙ, hCₙ, hsub⟩ := ih
    refine ⟨Cₘ * (Cₙ * M + Cₚ * (1 + M) ^ n) + 1, by positivity, fun u v hu hv ↦ ?_⟩
    have hid : fracMulPow hσ u (n + 1) - fracMulPow hσ v (n + 1) =
        fracMul hσ (fracMulPow hσ u n - fracMulPow hσ v n) u +
          fracMul hσ (fracMulPow hσ v n) (u - v) := by
      rw [fracMulPow_succ, fracMulPow_succ, sub_fracMul hσ, fracMul_sub hσ]; abel
    rw [hid]
    have h1 : ‖fracMul hσ (fracMulPow hσ u n - fracMulPow hσ v n) u‖ ≤
        Cₘ * (Cₙ * ‖u - v‖) * M := by
      calc ‖fracMul hσ (fracMulPow hσ u n - fracMulPow hσ v n) u‖
          ≤ Cₘ * ‖fracMulPow hσ u n - fracMulPow hσ v n‖ * ‖u‖ := hmul _ _
        _ ≤ Cₘ * (Cₙ * ‖u - v‖) * M := by
            gcongr
            exact hsub u v hu hv
    have h2 : ‖fracMul hσ (fracMulPow hσ v n) (u - v)‖ ≤ Cₘ * (Cₚ * (1 + M) ^ n) * ‖u - v‖ := by
      calc ‖fracMul hσ (fracMulPow hσ v n) (u - v)‖
          ≤ Cₘ * ‖fracMulPow hσ v n‖ * ‖u - v‖ := hmul _ _
        _ ≤ Cₘ * (Cₚ * (1 + M) ^ n) * ‖u - v‖ := by
            gcongr
            exact (hpow v).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith [norm_nonneg v]) (by linarith) n) hCₚ.le)
    calc ‖fracMul hσ (fracMulPow hσ u n - fracMulPow hσ v n) u +
            fracMul hσ (fracMulPow hσ v n) (u - v)‖
        ≤ ‖fracMul hσ (fracMulPow hσ u n - fracMulPow hσ v n) u‖ +
            ‖fracMul hσ (fracMulPow hσ v n) (u - v)‖ := norm_add_le _ _
      _ ≤ Cₘ * (Cₙ * ‖u - v‖) * M + Cₘ * (Cₚ * (1 + M) ^ n) * ‖u - v‖ := add_le_add h1 h2
      _ ≤ (Cₘ * (Cₙ * M + Cₚ * (1 + M) ^ n) + 1) * ‖u - v‖ := by
          nlinarith [norm_nonneg (u - v)]

end MultiplicationAlgebra

/-! ### 4. Helmholtz Evaluation Bridges -/

section HelmholtzBridges

/-- Evaluation bridge for `RealFracSobolev.helmholtzInvL` at any `1 / 2 < σ`. -/
theorem fracEval_helmholtzInvL {σ : ℝ} (hσ : 1 / 2 < σ) (h : RealFracSobolev (Fin 1) σ) (x : ℝ) :
    fracEval (σ + 2) (RealFracSobolev.helmholtzInvL σ h) x =
      Fourier.unitHelmholtzConv (fracEval σ h) x := by
  have hc_h : Continuous (fracEval σ h) := continuous_fracEval hσ h
  have hp_h : Function.Periodic (fracEval σ h) 1 := periodic_fracEval σ h
  have hc_G : Continuous (Fourier.unitCircleLift
      (Fourier.periodic_unitHelmholtzConv (fracEval σ h))) :=
    Fourier.continuous_unitCircleLift
      (Fourier.contDiff_two_unitHelmholtzConv hc_h hp_h).continuous _
  let G_lp : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    ContinuousMap.toLp 2 volume ℝ ⟨_, hc_G⟩
  let F₁ : RealFracSobolev (Fin 1) 0 :=
    RealFracSobolev.toLower (by linarith : (0 : ℝ) ≤ σ + 2) (RealFracSobolev.helmholtzInvL σ h)
  let F₂ : RealFracSobolev (Fin 1) 0 := ⟨G_lp, memRealFracSobolev_zero_order G_lp⟩
  have heq_0 : F₁ = F₂ := by
    refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
    dsimp only [F₁, F₂]
    rw [RealFracSobolev.toFracSobolev_toLower, FracSobolev.val_toLower,
      RealFracSobolev.mFourierCoeff_helmholtzInvL]
    simp_rw [RealFracSobolev.val_toFracSobolev, mFourierCoeff_ofRealLp]
    have hae_G : (G_lp : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        Fourier.unitCircleLift (Fourier.periodic_unitHelmholtzConv (fracEval σ h)) :=
      ContinuousMap.coeFn_toAEEqFun volume ⟨_, hc_G⟩
    have hae_h : (h.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        Fourier.unitCircleLift hp_h := by
      filter_upwards [realSobolevRep_ae_eq (by simpa using hσ) h.mem] with z hz
      rw [hz]
      have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
      rw [hz0, Fourier.unitCircleLift_coe, fracEval_apply]
    rw [torusCosCoeff_congr_ae hae_G k, torusSinCoeff_congr_ae hae_G k,
      Fourier.torusCosCoeff_unitHelmholtzConv hc_h hp_h k,
      Fourier.torusSinCoeff_unitHelmholtzConv hc_h hp_h k,
      ← torusCosCoeff_congr_ae hae_h k, ← torusSinCoeff_congr_ae hae_h k]
    push_cast; ring
  have hval : (RealFracSobolev.helmholtzInvL σ h).val = G_lp := by
    simpa only [F₁, F₂, RealFracSobolev.val_toLower] using congrArg RealFracSobolev.val heq_0
  have hae_fin : (realSobolevRep (RealFracSobolev.helmholtzInvL σ h).val :
      UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      Fourier.unitCircleLift (Fourier.periodic_unitHelmholtzConv (fracEval σ h)) := by
    have h1 := realSobolevRep_ae_eq (by simpa using (by linarith : 1 / 2 < σ + 2))
      (RealFracSobolev.helmholtzInvL σ h).mem
    have h2 : (G_lp : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
        Fourier.unitCircleLift (Fourier.periodic_unitHelmholtzConv (fracEval σ h)) :=
      ContinuousMap.coeFn_toAEEqFun volume ⟨_, hc_G⟩
    rw [hval] at h1 ⊢
    filter_upwards [h1, h2] with z hz1 hz2
    exact hz1.symm.trans hz2
  have heq_fn := ((continuous_realSobolevRep (by simpa using (by linarith : 1 / 2 < σ + 2))
    (RealFracSobolev.helmholtzInvL σ h).mem).ae_eq_iff_eq volume hc_G).mp hae_fin
  simpa only [fracEval_apply, Fourier.unitCircleLift_coe] using
    congrFun heq_fn (fun _ ↦ (x : UnitAddCircle))

/-- Evaluation bridge for `RealFracSobolev.helmholtzInvDerivL` at any `1 / 2 < σ`. -/
theorem fracEval_helmholtzInvDerivL {σ : ℝ} (hσ : 1 / 2 < σ) (h : RealFracSobolev (Fin 1) σ)
    (x : ℝ) :
    fracEval (σ + 1) (RealFracSobolev.helmholtzInvDerivL σ h) x =
      Fourier.unitHelmholtzDerivConv (fracEval σ h) x := by
  let H := RealFracSobolev.toLower (by linarith : (σ + 1) + 1 ≤ σ + 2)
    (RealFracSobolev.helmholtzInvL σ h)
  have hderiv_eq : RealFracSobolev.derivL (by linarith : 0 ≤ σ + 1) H =
      RealFracSobolev.helmholtzInvDerivL σ h := by
    refine RealFracSobolev.eq_of_mFourierCoeff_eq fun k ↦ ?_
    dsimp only [H]
    rw [RealFracSobolev.mFourierCoeff_derivL, RealFracSobolev.toFracSobolev_toLower,
      FracSobolev.val_toLower, RealFracSobolev.mFourierCoeff_helmholtzInvL,
      RealFracSobolev.mFourierCoeff_helmholtzInvDerivL]
    ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ fracEval (σ + 2) (RealFracSobolev.helmholtzInvL σ h) t)
      (fracEval (σ + 1) (RealFracSobolev.helmholtzInvDerivL σ h) x) x := by
    have hrep := RealFracSobolev.hasDerivAt_realSobolevRep (by linarith : 1 / 2 < σ + 1) H x
    rw [hderiv_eq] at hrep
    dsimp only [H] at hrep
    rw [RealFracSobolev.val_toLower] at hrep
    simpa only [fracEval_apply] using hrep
  have hd2 : HasDerivAt (Fourier.unitHelmholtzConv (fracEval σ h))
      (Fourier.unitHelmholtzDerivConv (fracEval σ h) x) x :=
    Fourier.hasDerivAt_unitHelmholtzConv
      ((continuous_fracEval hσ h).intervalIntegrable 0 1) x
  have hfun : (fun t : ℝ ↦ fracEval (σ + 2) (RealFracSobolev.helmholtzInvL σ h) t) =
      Fourier.unitHelmholtzConv (fracEval σ h) :=
    funext (fracEval_helmholtzInvL hσ h)
  rw [hfun] at hd1
  exact hd1.unique hd2

end HelmholtzBridges

end Papers.arxiv_2202_07110
