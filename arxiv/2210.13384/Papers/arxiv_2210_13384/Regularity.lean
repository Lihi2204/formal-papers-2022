module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13384.SobolevRegularity
public import Papers.arxiv_2210_13384.ResonantSummability

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Quantitative $C^m \to C^q$, Spacetime, and $C^\infty$ Regularity of the Poincaré Problem

Formalization of Section 3.3
of Sally Zhu (under the direction of Zhenhao Li), *On the Smoothness and Regularity of the Chess
Billiard Flow and the Poincaré Problem* (`arXiv:2210.13384v1`,
`paper.tex`, lines 197–206 and 376–392):

- Sharp 1D-resonant weighted Fourier summability for $C^m$ forcing (`q < m - β - 1/2`), obtained
  by pairing $H^m(\mathbb{T}^2)$ Fourier decay with
  `summable_torusBracketSq_rpow_mul_inv_poincareSymbol_sq`;
- Quantitative $C^m \to C^q$ spatial regularity for both the
  synthesized Fourier series solution `poincareIVPSolution` and any classical solution `u`, for all
  `q < m - β - 1/2` (and hence for all integer orders `q ≤ m - 1 - β`, matching Theorem 3.1's
  regularity order $C^{m - 1 - \beta}$);
- Joint spacetime $C^N$ and $C^\infty$ regularity, existence
  of classical solutions for finite-$C^m$ forcing (`4 < m - β - 1/2`) and smooth forcing,
  zero-mean classical uniqueness, and a concrete intended-domain non-vacuity witness.

## Main declarations

- `Papers.arxiv_2210_13384.summable_one_add_norm_pow_mul_inv_poincareSymbol_of_contDiff`: weighted
  Fourier-symbol summability for $C^m(\mathbb{T}^2)$ forcing when $q < m - \beta - 1/2$.
- `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_of_contDiff`,
  `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_sharp_of_contDiff`,
  `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_of_lt_sub_half`,
  `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_of_le_sub_one`,
  `Papers.arxiv_2210_13384.exists_contDiff_eq_of_isClassicalPoincareSolution`,
  `Papers.arxiv_2210_13384.contDiff_of_isClassicalPoincareSolution_of_lt_sub_half`,
  `Papers.arxiv_2210_13384.contDiff_of_isClassicalPoincareSolution_of_le_sub_one`: quantitative
  $C^m \to C^q$ regularity.
- `Papers.arxiv_2210_13384.contDiff_spacetime_poincareIVPSolution_of_contDiff`,
  `Papers.arxiv_2210_13384.contDiff_infty_poincareIVPSolution_of_smooth`,
  `Papers.arxiv_2210_13384.contDiff_infty_spacetime_poincareIVPSolution_of_smooth`,
  `Papers.arxiv_2210_13384.contDiff_infty_of_isClassicalPoincareSolution_of_smooth`: finite-$C^N$
  and $C^\infty$ spatial and spacetime regularity.
- `Papers.arxiv_2210_13384.isClassicalPoincareSolution_poincareIVPSolution_of_contDiff`,
  `Papers.arxiv_2210_13384.isClassicalPoincareSolution_poincareIVPSolution`,
  `Papers.arxiv_2210_13384.eq_poincareIVPSolution_of_isClassicalPoincareSolution`,
  `Papers.arxiv_2210_13384.exists_smooth_diophantine_classicalPoincareSolution`: classical
  solution existence, zero-mean uniqueness, and joint non-vacuity.

## Source correspondence

- `paper.tex` (`\label{theorem:bigtheorem}`, lines 202–204,
  378–380): `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_of_contDiff`,
  `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_sharp_of_contDiff`,
  `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_of_lt_sub_half`,
  `Papers.arxiv_2210_13384.contDiff_poincareIVPSolution_of_le_sub_one`,
  `Papers.arxiv_2210_13384.exists_contDiff_eq_of_isClassicalPoincareSolution`,
  `Papers.arxiv_2210_13384.contDiff_of_isClassicalPoincareSolution_of_lt_sub_half`,
  `Papers.arxiv_2210_13384.contDiff_of_isClassicalPoincareSolution_of_le_sub_one`.
- `paper.tex` (`\label{corollary:smoothcorollary}`, lines 384–389):
  `Papers.arxiv_2210_13384.contDiff_infty_poincareIVPSolution_of_smooth`,
  `Papers.arxiv_2210_13384.contDiff_infty_spacetime_poincareIVPSolution_of_smooth`,
  `Papers.arxiv_2210_13384.contDiff_infty_of_isClassicalPoincareSolution_of_smooth`,
  `Papers.arxiv_2210_13384.isClassicalPoincareSolution_poincareIVPSolution_of_contDiff`,
  `Papers.arxiv_2210_13384.isClassicalPoincareSolution_poincareIVPSolution`,
  `Papers.arxiv_2210_13384.eq_poincareIVPSolution_of_isClassicalPoincareSolution`,
  `Papers.arxiv_2210_13384.exists_smooth_diophantine_classicalPoincareSolution`.

## Formalization Notes

1. Theorem 3.1 (`\label{theorem:bigtheorem}`, `paper.tex` lines 202–204, 378–380) states that
   $f \in C^s$ implies $u(t) \in C^{s - 1 - \beta}$. Combining Lemma 3.4 ($f \in H^m \implies
   u(t) \in H^{m - 1 - \beta}$) with 2D Sobolev embedding yields $u(t) \in C^q$ for
   $q < m - 2 - \beta$ (`contDiff_poincareIVPSolution_of_contDiff`), while the 1D-resonant
   diamond summability bound (`summable_torusBracketSq_rpow_mul_inv_poincareSymbol_sq`) yields
   $u(t) \in C^q$ for all $q \in \mathbb{N}$ with $q < m - \beta - 1/2$
   (`contDiff_poincareIVPSolution_of_lt_sub_half`), which covers every integer order
   $q \le m - 1 - \beta$ (`contDiff_poincareIVPSolution_of_le_sub_one`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_13384

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff Real

/-! ### 1. Sharp 1D-Resonant Summability and Quantitative $C^m \to C^q$ Regularity -/

section MainRegularity

/-- Sharp 1D-resonant weighted Fourier-symbol summability for $C^m(\mathbb{T}^2)$ forcing:
when $0 < \lambda < 1$, $r(\lambda)$ is $\beta$-Diophantine, $f$ has $C^m$ periodic lift, and
$q < m - \beta - 1 / 2$, the sequence
$(1 + \|k\|)^q |\hat{f}(k)|\,|P(\lambda; k_1, k_2)|^{-1}$ is summable over $k \in \mathbb{Z}^2$. -/
theorem summable_one_add_norm_pow_mul_inv_poincareSymbol_of_contDiff
    {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ} {lam β : ℝ}
    (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hq : (q : ℝ) < (m : ℝ) - β - 1 / 2) :
    Summable fun k : Fin 2 → ℤ ↦
      (1 + ‖k‖) ^ q * (‖mFourierCoeff f k‖ * |(poincareSymbol lam (k 0) (k 1))⁻¹|) := by
  have hf_cont : Continuous f := UnitAddTorus.continuous_of_contDiff_lift hf
  let fC : C(UnitAddTorus (Fin 2), ℂ) := ⟨f, hf_cont⟩
  set F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ fC
  have hF_mem : UnitAddTorus.MemFracSobolev (m : ℝ) F :=
    UnitAddTorus.memFracSobolev_nat_of_contDiff hf_cont hf
  have hcoeff_F : ∀ k : Fin 2 → ℤ, mFourierCoeff F k = mFourierCoeff f k := fun k ↦
    mFourierCoeff_congr_ae_finTwo
      (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) fC) k
  have hF_sum : Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f k‖ ^ 2 := by
    refine ((UnitAddTorus.memFracSobolev_iff (m : ℝ) F).1 hF_mem).congr fun k ↦ ?_
    rw [hcoeff_F]
  have hinv_sum : Summable fun k : Fin 2 → ℤ ↦
      UnitAddTorus.torusBracketSq k ^ ((q : ℝ) - (m : ℝ)) *
        |(poincareSymbol lam (k 0) (k 1))⁻¹| ^ 2 :=
    summable_torusBracketSq_rpow_mul_inv_poincareSymbol_sq h0 h1 hD (by linarith)
  have hdom_sum : Summable fun k : Fin 2 → ℤ ↦
      (2 : ℝ) ^ ((q : ℝ) / 2) / 2 *
        (UnitAddTorus.torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f k‖ ^ 2 +
          UnitAddTorus.torusBracketSq k ^ ((q : ℝ) - (m : ℝ)) *
            |(poincareSymbol lam (k 0) (k 1))⁻¹| ^ 2) :=
    (hF_sum.add hinv_sum).mul_left ((2 : ℝ) ^ ((q : ℝ) / 2) / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom_sum
  have hsq_le : (1 + ‖k‖) ^ 2 ≤ 2 * UnitAddTorus.torusBracketSq k := by
    have h1' : (1 + ‖k‖) ^ 2 ≤ 2 * (1 + ‖k‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖k‖)]
    have h2' := UnitAddTorus.one_add_norm_sq_le_torusBracketSq k
    linarith
  have hpow_le : (1 + ‖k‖) ^ q ≤
      (2 : ℝ) ^ ((q : ℝ) / 2) * UnitAddTorus.torusBracketSq k ^ ((q : ℝ) / 2) := by
    have h1r : ((1 + ‖k‖) ^ 2) ^ ((q : ℝ) / 2) ≤
        (2 * UnitAddTorus.torusBracketSq k) ^ ((q : ℝ) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity)
    rw [← Real.rpow_natCast (1 + ‖k‖) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (2 : ℝ) * ((q : ℝ) / 2) = (q : ℝ) by ring, Real.rpow_natCast,
      Real.mul_rpow zero_le_two (UnitAddTorus.torusBracketSq_pos k).le] at h1r
    exact h1r
  have hsplit : UnitAddTorus.torusBracketSq k ^ ((q : ℝ) / 2) =
      UnitAddTorus.torusBracketSq k ^ ((m : ℝ) / 2) *
        UnitAddTorus.torusBracketSq k ^ (((q : ℝ) - (m : ℝ)) / 2) := by
    rw [← UnitAddTorus.torusBracketSq_rpow_add]
    congr 1
    ring
  set a : ℝ := UnitAddTorus.torusBracketSq k ^ ((m : ℝ) / 2) * ‖mFourierCoeff f k‖
  set b : ℝ :=
    UnitAddTorus.torusBracketSq k ^ (((q : ℝ) - (m : ℝ)) / 2) *
      |(poincareSymbol lam (k 0) (k 1))⁻¹|
  have hamgm : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = UnitAddTorus.torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f k‖ ^ 2 := by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (UnitAddTorus.torusBracketSq_pos k).le]
    congr 2
    ring
  have hb2 : b ^ 2 =
      UnitAddTorus.torusBracketSq k ^ ((q : ℝ) - (m : ℝ)) *
        |(poincareSymbol lam (k 0) (k 1))⁻¹| ^ 2 := by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (UnitAddTorus.torusBracketSq_pos k).le]
    congr 2
    ring
  calc (1 + ‖k‖) ^ q * (‖mFourierCoeff f k‖ * |(poincareSymbol lam (k 0) (k 1))⁻¹|)
      ≤ ((2 : ℝ) ^ ((q : ℝ) / 2) * UnitAddTorus.torusBracketSq k ^ ((q : ℝ) / 2)) *
          (‖mFourierCoeff f k‖ * |(poincareSymbol lam (k 0) (k 1))⁻¹|) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (2 : ℝ) ^ ((q : ℝ) / 2) * (a * b) := by
        rw [hsplit]
        dsimp only [a, b]
        ring
    _ ≤ (2 : ℝ) ^ ((q : ℝ) / 2) * ((a ^ 2 + b ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = (2 : ℝ) ^ ((q : ℝ) / 2) / 2 *
          (UnitAddTorus.torusBracketSq k ^ (m : ℝ) * ‖mFourierCoeff f k‖ ^ 2 +
            UnitAddTorus.torusBracketSq k ^ ((q : ℝ) - (m : ℝ)) *
              |(poincareSymbol lam (k 0) (k 1))⁻¹| ^ 2) := by
        rw [ha2, hb2]
        ring

private lemma contDiff_and_mFourierCoeff_tsum {c : (Fin 2 → ℤ) → ℂ} {q : ℕ}
    (hc : Summable fun k : Fin 2 → ℤ ↦ (1 + ‖k‖) ^ q * ‖c k‖) :
    (ContDiff ℝ q fun x : Fin 2 → ℝ ↦
      ∑' k : Fin 2 → ℤ, c k * mFourier k fun j ↦ (x j : UnitAddCircle)) ∧
      ∀ k : Fin 2 → ℤ,
        mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦ ∑' n : Fin 2 → ℤ, c n * mFourier n z) k =
          c k := by
  have hc_norm : Summable fun k : Fin 2 → ℤ ↦ ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc
    have hp : (1 : ℝ) ≤ (1 + ‖k‖) ^ q := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg k))
    calc ‖c k‖ = 1 * ‖c k‖ := (one_mul _).symm
      _ ≤ (1 + ‖k‖) ^ q * ‖c k‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · refine contDiff_tsum (N := (q : ℕ∞))
      (fun k ↦ ((TauCeti.UnitAddTorus.contDiff_mFourier_coe k).const_smul (c k)).of_le
        (mod_cast le_top))
      (v := fun j k ↦ (2 * Real.pi * 3) ^ j * ((1 + ‖k‖) ^ q * ‖c k‖))
      (fun j _ ↦ hc.mul_left _) ?_
    intro j k x hj
    have hj_nat : j ≤ q := by exact_mod_cast hj
    have hsmul : (fun y : Fin 2 → ℝ ↦ c k * mFourier k fun i ↦ (y i : UnitAddCircle)) =
        c k • fun y : Fin 2 → ℝ ↦ mFourier k fun i ↦ (y i : UnitAddCircle) :=
      funext fun _ ↦ smul_eq_mul _ _
    rw [hsmul, iteratedFDeriv_const_smul_apply
      ((TauCeti.UnitAddTorus.contDiff_mFourier_coe k).contDiffAt.of_le (mod_cast le_top)),
      norm_smul]
    have hsum_abs : ∑ idx : Fin 2, |(k idx : ℝ)| ≤ 3 * (1 + ‖k‖) := by
      rw [Fin.sum_univ_two]
      have hk0 : |(k 0 : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k 0
      have hk1 : |(k 1 : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k 1
      linarith [norm_nonneg k]
    have hderiv : ‖iteratedFDeriv ℝ j
        (fun y : Fin 2 → ℝ ↦ mFourier k fun i ↦ (y i : UnitAddCircle)) x‖ ≤
        (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ q := by
      refine (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le k j x).trans ?_
      calc (2 * Real.pi * ∑ idx : Fin 2, |(k idx : ℝ)|) ^ j
          ≤ (2 * Real.pi * (3 * (1 + ‖k‖))) ^ j :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) _
        _ = (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ j := by rw [← mul_assoc, mul_pow]
        _ ≤ (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ q :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k)) hj_nat)
              (by positivity)
    calc ‖c k‖ * ‖iteratedFDeriv ℝ j
          (fun y : Fin 2 → ℝ ↦ mFourier k fun i ↦ (y i : UnitAddCircle)) x‖
        ≤ ‖c k‖ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ q) :=
          mul_le_mul_of_nonneg_left hderiv (norm_nonneg _)
      _ = (2 * Real.pi * 3) ^ j * ((1 + ‖k‖) ^ q * ‖c k‖) := by ring
  · intro k
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hpoint : (fun z : UnitAddTorus (Fin 2) ↦
        mFourier (-k) z • ∑' n : Fin 2 → ℤ, c n * mFourier n z) =
        fun z ↦ ∑' n : Fin 2 → ℤ, mFourier (-k) z • (c n * mFourier n z) :=
      funext fun z ↦ by simp only [smul_eq_mul, tsum_mul_left]
    rw [hpoint]
    have hint_n : ∀ n : Fin 2 → ℤ,
        Integrable (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-k) z • (c n * mFourier n z))
          volume := fun n ↦
      ((mFourier (-k)).continuous.smul
        (continuous_const.mul (mFourier n).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hsum_int : Summable fun n : Fin 2 → ℤ ↦
        ∫ z : UnitAddTorus (Fin 2), ‖mFourier (-k) z • (c n * mFourier n z)‖ := by
      have hnorm_eq : ∀ (n : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)),
          ‖mFourier (-k) z • (c n * mFourier n z)‖ = ‖c n‖ := fun n z ↦ by
        rw [norm_smul, norm_mul, UnitAddTorus.norm_mFourier_apply,
          UnitAddTorus.norm_mFourier_apply, one_mul, mul_one]
      simp_rw [hnorm_eq, integral_const, smul_eq_mul]
      exact hc_norm.mul_left (volume.real Set.univ)
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_n hsum_int]
    have hterm_eq : ∀ n : Fin 2 → ℤ,
        (∫ z : UnitAddTorus (Fin 2), mFourier (-k) z • (c n * mFourier n z)) =
          c n * (Pi.single n (1 : ℂ) : (Fin 2 → ℤ) → ℂ) k := fun n ↦ by
      have hfn : (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-k) z • (c n * mFourier n z)) =
          fun z ↦ mFourier (-k) z • ((c n • (mFourier n : UnitAddTorus (Fin 2) → ℂ)) z) :=
        funext fun z ↦ by simp [smul_eq_mul]
      rw [hfn, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, smul_eq_mul]
    simp_rw [hterm_eq]
    rw [tsum_eq_single k]
    · simp
    · intro n hn
      simp [Pi.single_eq_of_ne hn.symm]

/-- Sharp 1D-resonant $C^m \to C^q$ regularity: if
$f : \mathbb{T}^2 \to \mathbb{C}$ has $C^m$ periodic lift ($m \in \mathbb{N}$), $0 < \lambda < 1$,
and $r(\lambda)$ is $\beta$-Diophantine, then for every time $t \in \mathbb{R}$ and every
$q \in \mathbb{N}$ with $q < m - \beta - 1/2$, the periodic lift of `poincareIVPSolution f lam t`
belongs to $C^q(\mathbb{R}^2; \mathbb{C})$. -/
theorem contDiff_poincareIVPSolution_of_lt_sub_half {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ}
    {lam β : ℝ} (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hq : (q : ℝ) < (m : ℝ) - β - 1 / 2) (t : ℝ) :
    ContDiff ℝ q
      fun x : Fin 2 → ℝ ↦ poincareIVPSolution f lam t fun j ↦ (x j : UnitAddCircle) := by
  have hsum_sym := summable_one_add_norm_pow_mul_inv_poincareSymbol_of_contDiff hf h0 h1 hD hq
  have hsum_coeff : Summable fun k : Fin 2 → ℤ ↦
      (1 + ‖k‖) ^ q * ‖poincareIVPMode (mFourierCoeff f k) lam k t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum_sym.mul_left (1 / (2 * Real.pi ^ 2)))
    calc (1 + ‖k‖) ^ q * ‖poincareIVPMode (mFourierCoeff f k) lam k t‖
        ≤ (1 + ‖k‖) ^ q *
            (‖mFourierCoeff f k‖ * (1 / (2 * Real.pi ^ 2)) *
              |(poincareSymbol lam (k 0) (k 1))⁻¹|) :=
          mul_le_mul_of_nonneg_left (norm_poincareIVPMode_le_inv_symbol _ lam k t) (by positivity)
      _ = 1 / (2 * Real.pi ^ 2) *
            ((1 + ‖k‖) ^ q *
              (‖mFourierCoeff f k‖ * |(poincareSymbol lam (k 0) (k 1))⁻¹|)) := by ring
  simpa only [poincareIVPSolution_apply] using (contDiff_and_mFourierCoeff_tsum hsum_coeff).1

/-- Integer-order Theorem 3.1 (`\label{theorem:bigtheorem}`, $C^m \to C^{m - 1 - \beta}$): if
$f : \mathbb{T}^2 \to \mathbb{C}$ has $C^m$ periodic lift, $0 < \lambda < 1$, and $r(\lambda)$ is
$\beta$-Diophantine, then for every time $t \in \mathbb{R}$ and every $q \in \mathbb{N}$ with
$q \le m - 1 - \beta$, the periodic lift of `poincareIVPSolution f lam t` belongs to
$C^q(\mathbb{R}^2; \mathbb{C})$. -/
theorem contDiff_poincareIVPSolution_of_le_sub_one {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ}
    {lam β : ℝ} (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hq : (q : ℝ) ≤ (m : ℝ) - 1 - β) (t : ℝ) :
    ContDiff ℝ q
      fun x : Fin 2 → ℝ ↦ poincareIVPSolution f lam t fun j ↦ (x j : UnitAddCircle) :=
  contDiff_poincareIVPSolution_of_lt_sub_half hf h0 h1 hD (by linarith) t

/-- Theorem 3.1 (`\label{theorem:bigtheorem}`, via Lemma 3.4's $H^{m - 1 - \beta}$ bound): if
$f : \mathbb{T}^2 \to \mathbb{C}$ has $C^m$ periodic lift ($m \in \mathbb{N}$), $0 < \lambda < 1$,
and $r(\lambda)$ is $\beta$-Diophantine, then for every time $t \in \mathbb{R}$ and every
$q \in \mathbb{N}$ with $q < m - 2 - \beta$, the periodic lift of `poincareIVPSolution f lam t`
belongs to $C^q(\mathbb{R}^2; \mathbb{C})$. -/
theorem contDiff_poincareIVPSolution_of_contDiff {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ}
    {lam β : ℝ} (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hq : (q : ℝ) < (m : ℝ) - 2 - β) (t : ℝ) :
    ContDiff ℝ q
      fun x : Fin 2 → ℝ ↦ poincareIVPSolution f lam t fun j ↦ (x j : UnitAddCircle) :=
  contDiff_poincareIVPSolution_of_lt_sub_half hf h0 h1 hD (by linarith) t

/-- Sharp form of Theorem 3.1 (`\label{theorem:bigtheorem}`, for $q < m - 1 - \beta$): under the
same hypotheses, the spatial periodic lift of `poincareIVPSolution f lam t` belongs to
$C^q(\mathbb{R}^2; \mathbb{C})$ for every $q \in \mathbb{N}$ with $q < m - 1 - \beta$. -/
theorem contDiff_poincareIVPSolution_sharp_of_contDiff {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ}
    {lam β : ℝ} (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hq : (q : ℝ) < (m : ℝ) - 1 - β) (t : ℝ) :
    ContDiff ℝ q
      fun x : Fin 2 → ℝ ↦ poincareIVPSolution f lam t fun j ↦ (x j : UnitAddCircle) :=
  contDiff_poincareIVPSolution_of_lt_sub_half hf h0 h1 hD (by linarith) t

private lemma eq_of_continuous_of_ae_eq_finTwo {g₁ g₂ : UnitAddTorus (Fin 2) → ℂ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hae : g₁ =ᵐ[volume] g₂) : g₁ = g₂ :=
  (hg₁.ae_eq_iff_eq volume hg₂).1 hae

private lemma eq_zero_of_continuous_of_mFourierCoeff_eq_zero {g : UnitAddTorus (Fin 2) → ℂ}
    (hg : Continuous g) (hcoeff : ∀ k : Fin 2 → ℤ, mFourierCoeff g k = 0) : g = 0 := by
  let gC : C(UnitAddTorus (Fin 2), ℂ) := ⟨g, hg⟩
  set G : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ gC
  have hG_coeff : ∀ k : Fin 2 → ℤ, mFourierCoeff G k = 0 := fun k ↦
    (mFourierCoeff_congr_ae_finTwo
      (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) gC) k).trans (hcoeff k)
  have hG_mem : UnitAddTorus.MemFracSobolev 2 G := by
    rw [UnitAddTorus.memFracSobolev_iff]
    simp [hG_coeff, summable_zero]
  have hcard : (Fintype.card (Fin 2) : ℝ) / 2 < 2 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  have hrep_zero : UnitAddTorus.sobolevRep G = 0 := by
    funext z
    rw [UnitAddTorus.sobolevRep_apply]
    simp [hG_coeff]
  have hae : (0 : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] g := by
    rw [← hrep_zero]
    exact (Filter.EventuallyEq.symm (UnitAddTorus.sobolevRep_ae_eq hcard hG_mem)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) gC)
  exact (eq_of_continuous_of_ae_eq_finTwo continuous_zero hg hae).symm

/-- Sharp $C^m \to C^q$ regularity (`q < m - β - 1/2`) for any classical solution `u` of the
Poincaré problem with $C^m$ forcing $f$ and $\beta$-Diophantine square rotation number. -/
theorem contDiff_of_isClassicalPoincareSolution_of_lt_sub_half
    {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ} {lam β : ℝ}
    {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hu : IsClassicalPoincareSolution f lam u)
    (hq : (q : ℝ) < (m : ℝ) - β - 1 / 2) (t : ℝ) :
    ContDiff ℝ q fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) := by
  have hsum_sym := summable_one_add_norm_pow_mul_inv_poincareSymbol_of_contDiff hf h0 h1 hD hq
  have hsum_maj : Summable fun k : Fin 2 → ℤ ↦
      (1 + ‖k‖) ^ q *
        (‖mFourierCoeff f k‖ * (1 / (2 * Real.pi ^ 2)) *
          |(poincareSymbol lam (k 0) (k 1))⁻¹|) := by
    refine (hsum_sym.mul_left (1 / (2 * Real.pi ^ 2))).congr fun k ↦ ?_
    ring
  have hcompl_maj : Summable
      (fun x : {k : Fin 2 → ℤ // k ∉ ({0} : Finset (Fin 2 → ℤ))} ↦
        (1 + ‖x.1‖) ^ q *
          (‖mFourierCoeff f x.1‖ * (1 / (2 * Real.pi ^ 2)) *
            |(poincareSymbol lam (x.1 0) (x.1 1))⁻¹|)) :=
    (Finset.summable_compl_iff ({0} : Finset (Fin 2 → ℤ))).2 hsum_maj
  have hcompl_u : Summable
      (fun x : {k : Fin 2 → ℤ // k ∉ ({0} : Finset (Fin 2 → ℤ))} ↦
        (1 + ‖x.1‖) ^ q * ‖mFourierCoeff (u t) x.1‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) hcompl_maj
    have hx : x.1 ≠ 0 := by simpa using x.2
    rw [eq_poincareIVPMode_of_isModewisePoincareIVP h0 h1 hD.irrational
      hu.isModewisePoincareIVP hx t]
    exact mul_le_mul_of_nonneg_left
      (norm_poincareIVPMode_le_inv_symbol _ lam x.1 t) (by positivity)
  have hsum_u : Summable fun k : Fin 2 → ℤ ↦ (1 + ‖k‖) ^ q * ‖mFourierCoeff (u t) k‖ :=
    (Finset.summable_compl_iff ({0} : Finset (Fin 2 → ℤ))).1 hcompl_u
  obtain ⟨hv_cd, hv_coeff⟩ := contDiff_and_mFourierCoeff_tsum hsum_u
  let v : UnitAddTorus (Fin 2) → ℂ :=
    fun z ↦ ∑' k : Fin 2 → ℤ, mFourierCoeff (u t) k * mFourier k z
  have hv_cont : Continuous v := UnitAddTorus.continuous_of_contDiff_lift hv_cd
  have hu_cont : Continuous (u t) :=
    hu.continuous_u.comp (continuous_const.prodMk continuous_id)
  have hdiff_zero : v - u t = 0 := by
    refine eq_zero_of_continuous_of_mFourierCoeff_eq_zero (hv_cont.sub hu_cont) fun k ↦ ?_
    have hv_int : Integrable v volume :=
      hv_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hu_int : Integrable (u t) volume :=
      hu_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub_eq : v - u t = v + (-1 : ℂ) • u t := funext fun z ↦ by simp [sub_eq_add_neg]
    rw [hsub_eq, UnitAddTorus.mFourierCoeff_add hv_int (hu_int.smul _) k,
      UnitAddTorus.mFourierCoeff_smul, hv_coeff k]
    ring
  have heq_u : u t = v := (sub_eq_zero.1 hdiff_zero).symm
  have hfun : (fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle)) =
      fun x : Fin 2 → ℝ ↦ v fun j ↦ (x j : UnitAddCircle) :=
    funext fun x ↦ congrFun heq_u _
  rw [hfun]
  exact hv_cd

/-- Integer-order Theorem 3.1 (`q ≤ m - 1 - β`) for any classical solution `u` of the Poincaré
problem with $C^m$ forcing $f$ and $\beta$-Diophantine square rotation number. -/
theorem contDiff_of_isClassicalPoincareSolution_of_le_sub_one
    {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ} {lam β : ℝ}
    {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hu : IsClassicalPoincareSolution f lam u)
    (hq : (q : ℝ) ≤ (m : ℝ) - 1 - β) (t : ℝ) :
    ContDiff ℝ q fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) :=
  contDiff_of_isClassicalPoincareSolution_of_lt_sub_half hf h0 h1 hD hu (by linarith) t

/-- Any classical solution `u` of the Poincaré problem with $C^m$ forcing $f$ and
$\beta$-Diophantine square rotation number satisfies $u(t) \in C^q(\mathbb{T}^2)$ for every
$q \in \mathbb{N}$ with $q < m - 1 - \beta$ (and in particular for $q < m - 2 - \beta$). -/
theorem exists_contDiff_eq_of_isClassicalPoincareSolution {f : UnitAddTorus (Fin 2) → ℂ} {m q : ℕ}
    {lam β : ℝ} {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hu : IsClassicalPoincareSolution f lam u) (hq : (q : ℝ) < (m : ℝ) - 1 - β) (t : ℝ) :
    ContDiff ℝ q fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) :=
  contDiff_of_isClassicalPoincareSolution_of_lt_sub_half hf h0 h1 hD hu (by linarith) t

end MainRegularity

/-! ### 2. Spacetime Regularity, Smoothness (Corollary 3.2), Classical Solutions, and Uniqueness -/

section SmoothRegularity

/-- Corollary 3.2: if $f : \mathbb{T}^2 \to \mathbb{C}$ is
smooth ($C^\infty$ periodic lift), $0 < \lambda < 1$, and $r(\lambda)$ is $\beta$-Diophantine, then
for every time $t \in \mathbb{R}$, `poincareIVPSolution f lam t` is smooth ($C^\infty$ periodic
lift). -/
theorem contDiff_infty_poincareIVPSolution_of_smooth {f : UnitAddTorus (Fin 2) → ℂ} {lam β : ℝ}
    (hf : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam)) (t : ℝ) :
    ContDiff ℝ ∞
      fun x : Fin 2 → ℝ ↦ poincareIVPSolution f lam t fun j ↦ (x j : UnitAddCircle) := by
  rw [contDiff_infty]
  intro q
  let m : ℕ := Nat.ceil ((q : ℝ) + 2 + max β 0)
  have hm : (q : ℝ) < (m : ℝ) - β - 1 / 2 := by
    have hceil : (q : ℝ) + 2 + max β 0 ≤ (m : ℝ) := Nat.le_ceil _
    linarith [le_max_left β 0]
  exact contDiff_poincareIVPSolution_of_lt_sub_half
    (hf.of_le (mod_cast le_top)) h0 h1 hD hm t

/-- Smoothness (`C^∞`) of any classical solution `u(t)` when the forcing $f$ is smooth and
$r(\lambda)$ is $\beta$-Diophantine. -/
theorem contDiff_infty_of_isClassicalPoincareSolution_of_smooth
    {f : UnitAddTorus (Fin 2) → ℂ} {lam β : ℝ} {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hf : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hu : IsClassicalPoincareSolution f lam u) (t : ℝ) :
    ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) := by
  rw [contDiff_infty]
  intro q
  let m : ℕ := Nat.ceil ((q : ℝ) + 2 + max β 0)
  have hm : (q : ℝ) < (m : ℝ) - β - 1 / 2 := by
    have hceil : (q : ℝ) + 2 + max β 0 ≤ (m : ℝ) := Nat.le_ceil _
    linarith [le_max_left β 0]
  exact contDiff_of_isClassicalPoincareSolution_of_lt_sub_half
    (hf.of_le (mod_cast le_top)) h0 h1 hD hu hm t

private lemma norm_iteratedFDeriv_cos_mul_add_le {freq : ℝ} (hfreq : |freq| ≤ 1)
    (j : ℕ) (a t : ℝ) :
    ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (freq * s + a)) t‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  induction j generalizing a t with
  | zero =>
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using Real.abs_cos_le_one (freq * t + a)
  | succ n ih =>
    have hd : iteratedDeriv (n + 1) (fun s : ℝ ↦ Real.cos (freq * s + a)) t =
        iteratedDeriv n (fun s : ℝ ↦ freq * Real.cos (freq * s + (a + Real.pi / 2))) t := by
      rw [iteratedDeriv_succ']
      congr 1
      funext s
      have h1 : HasDerivAt (fun r : ℝ ↦ freq * r + a) freq s := by
        have hmul : HasDerivAt (fun r : ℝ ↦ freq * r) freq s := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul freq
        exact hmul.add_const a
      have hc := (Real.hasDerivAt_cos (freq * s + a)).comp s h1
      have hphase : -Real.sin (freq * s + a) * freq =
          freq * Real.cos (freq * s + (a + Real.pi / 2)) := by
        rw [← add_assoc, Real.cos_add_pi_div_two]
        ring
      exact (hc.congr_deriv hphase).deriv
    rw [hd, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs]
    calc |freq| * ‖iteratedDeriv n (fun s : ℝ ↦ Real.cos (freq * s + (a + Real.pi / 2))) t‖
        ≤ 1 * 1 := mul_le_mul hfreq (ih (a + Real.pi / 2) t) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma norm_iteratedFDeriv_poincareIVPMode_le (c : ℂ) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (k : Fin 2 → ℤ) (j : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ j (poincareIVPMode c lam k) t‖ ≤
      2 * (‖c‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|) := by
  set freq : ℝ := poincareFreq (k 0) (k 1)
  set D : ℝ := 4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1)
  set a : ℂ := c / (D : ℂ)
  have hlam : |lam| ≤ 1 := by rw [abs_of_pos h0]; exact h1.le
  have hfreq : |freq| ≤ 1 := by
    rw [abs_of_nonneg (poincareFreq_nonneg _ _)]
    exact poincareFreq_le_one _ _
  have hcos1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (lam * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hcos2 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (freq * s)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsub_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hcos1.sub hcos2)
  have hfun : poincareIVPMode c lam k =
      fun s : ℝ ↦ a • ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ) := by
    funext s
    rw [poincareIVPMode_def, smul_eq_mul]
    dsimp only [a, D, freq]
    ring
  rw [hfun]
  have hsmul : iteratedFDeriv ℝ j
      (fun s : ℝ ↦ a • ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) t =
      a • iteratedFDeriv ℝ j
        (fun s : ℝ ↦ ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) t := by
    change iteratedFDeriv ℝ j
      (a • fun s : ℝ ↦ ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) t = _
    exact iteratedFDeriv_const_smul_apply (hsub_cd.contDiffAt.of_le (mod_cast le_top))
  rw [hsmul, norm_smul]
  have hofReal : iteratedFDeriv ℝ j
      (fun s : ℝ ↦ ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) t =
      Complex.ofRealCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (lam * s) - Real.cos (freq * s)) t) :=
    Complex.ofRealCLM.iteratedFDeriv_comp_left
      ((hcos1.sub hcos2).contDiffAt.of_le (mod_cast le_top)) (WithTop.coe_le_coe.2 le_top)
  have hsub_deriv : iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (lam * s) - Real.cos (freq * s)) t =
      iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (lam * s)) t -
        iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (freq * s)) t :=
    iteratedFDeriv_sub_apply (hcos1.contDiffAt.of_le (mod_cast le_top))
      (hcos2.contDiffAt.of_le (mod_cast le_top))
  have hcos1_b : ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (lam * s)) t‖ ≤ 1 := by
    simpa only [add_zero] using norm_iteratedFDeriv_cos_mul_add_le hlam j 0 t
  have hcos2_b : ‖iteratedFDeriv ℝ j (fun s : ℝ ↦ Real.cos (freq * s)) t‖ ≤ 1 := by
    simpa only [add_zero] using norm_iteratedFDeriv_cos_mul_add_le hfreq j 0 t
  have hsub_b : ‖iteratedFDeriv ℝ j
      (fun s : ℝ ↦ ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) t‖ ≤ 2 := by
    rw [hofReal]
    have hclm : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul]
    refine ((Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_right hclm (norm_nonneg _))).trans ?_
    rw [one_mul, hsub_deriv]
    exact (norm_sub_le _ _).trans (by linarith)
  have ha_norm : ‖a‖ = ‖c‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹| := by
    dsimp only [a, D]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2), div_eq_mul_inv, mul_inv, ← abs_inv,
      div_eq_mul_inv]
    ring
  calc ‖a‖ * ‖iteratedFDeriv ℝ j
        (fun s : ℝ ↦ ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ)) t‖
      ≤ ‖a‖ * 2 := mul_le_mul_of_nonneg_left hsub_b (norm_nonneg _)
    _ = 2 * (‖c‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|) := by
        rw [ha_norm]; ring

private lemma norm_iteratedFDeriv_spacetime_mode_le (c : ℂ) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (k : Fin 2 → ℤ) {j N : ℕ} (hj : j ≤ N) (p : ℝ × (Fin 2 → ℝ)) :
    ‖iteratedFDeriv ℝ j
      (fun q : ℝ × (Fin 2 → ℝ) ↦
        poincareIVPMode c lam k q.1 * mFourier k fun i ↦ (q.2 i : UnitAddCircle)) p‖ ≤
      2 ^ (j + 1) * (2 * Real.pi * 3) ^ j *
        (‖c‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|) *
        (1 + ‖k‖) ^ N := by
  let φ : ℝ → ℂ := poincareIVPMode c lam k
  let ψ : (Fin 2 → ℝ) → ℂ := fun x ↦ mFourier k fun i ↦ (x i : UnitAddCircle)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    set freq : ℝ := poincareFreq (k 0) (k 1)
    set D : ℂ := ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ)
    have hcos1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (lam * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hcos2 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (freq * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hfun : φ = fun s : ℝ ↦
        (c / D) • ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ) := by
      funext s; dsimp only [φ]; rw [poincareIVPMode_def, smul_eq_mul]; dsimp only [D, freq]; ring
    rw [hfun]
    exact (Complex.ofRealCLM.contDiff.comp (hcos1.sub hcos2)).const_smul _
  have hψ_cd : ContDiff ℝ ∞ ψ := TauCeti.UnitAddTorus.contDiff_mFourier_coe k
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j)
    (hφ_cd.comp contDiff_fst) (hψ_cd.comp contDiff_snd) p (mod_cast le_top)
  refine hleib.trans ?_
  set M₀ : ℝ := 2 * (‖c‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q : ℝ × (Fin 2 → ℝ) ↦ φ q.1) p‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun q : ℝ × (Fin 2 → ℝ) ↦ ψ q.2) p‖ ≤
      (j.choose i : ℝ) * (M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N)) := by
    intro i hi
    have hi_le : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1' : ‖iteratedFDeriv ℝ i (φ ∘ Prod.fst) p‖ ≤ M₀ := by
      change ‖iteratedFDeriv ℝ i (φ ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ))) p‖ ≤ M₀
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ))
        hφ_cd p (mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
          simpa using norm_fst_le q
      have hp1 : ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hfst
      calc ‖iteratedFDeriv ℝ i φ (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) p)‖ *
            ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)‖
          ≤ M₀ * 1 := mul_le_mul (norm_iteratedFDeriv_poincareIVPMode_le c h0 h1 k i p.1) hp1
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = M₀ := mul_one M₀
    have h2' : ‖iteratedFDeriv ℝ (j - i) (ψ ∘ Prod.snd) p‖ ≤
        (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N := by
      change ‖iteratedFDeriv ℝ (j - i) (ψ ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))) p‖ ≤ _
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
        hψ_cd p (WithTop.coe_le_coe.2 le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
          simpa using norm_snd_le q
      have hp2 : ∏ _ : Fin (j - i), ‖ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hsnd
      have hsum_abs : ∑ idx : Fin 2, |(k idx : ℝ)| ≤ 3 * (1 + ‖k‖) := by
        rw [Fin.sum_univ_two]
        have hk0 : |(k 0 : ℝ)| ≤ ‖k‖ := by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm k 0
        have hk1 : |(k 1 : ℝ)| ≤ ‖k‖ := by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm k 1
        linarith [norm_nonneg k]
      have hψ_deriv : ‖iteratedFDeriv ℝ (j - i) ψ p.2‖ ≤
          (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N := by
        refine (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le k (j - i) p.2).trans ?_
        calc (2 * Real.pi * ∑ idx : Fin 2, |(k idx : ℝ)|) ^ (j - i)
            ≤ (2 * Real.pi * (3 * (1 + ‖k‖))) ^ (j - i) :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) _
          _ = (2 * Real.pi * 3) ^ (j - i) * (1 + ‖k‖) ^ (j - i) := by
              rw [← mul_assoc, mul_pow]
          _ ≤ (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N := by
              have hbase1 : 1 ≤ 2 * Real.pi * 3 := by nlinarith [Real.two_le_pi]
              have hbase2 : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg k)
              exact mul_le_mul (pow_le_pow_right₀ hbase1 (Nat.sub_le j i))
                (pow_le_pow_right₀ hbase2 ((Nat.sub_le j i).trans hj))
                (by positivity) (by positivity)
      calc ‖iteratedFDeriv ℝ (j - i) ψ (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ) p)‖ *
            ∏ _ : Fin (j - i), ‖ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)‖
          ≤ ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N) * 1 :=
            mul_le_mul hψ_deriv hp2
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ = (2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N := mul_one _
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ ∘ Prod.fst) p‖ *
          ‖iteratedFDeriv ℝ (j - i) (ψ ∘ Prod.snd) p‖
        ≤ (j.choose i : ℝ) * M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N) := by
          gcongr
      _ = (j.choose i : ℝ) * (M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N)) := by ring
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ ∘ Prod.fst) p‖ *
          ‖iteratedFDeriv ℝ (j - i) (ψ ∘ Prod.snd) p‖
      ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
          (M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N)) := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ j * (M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N)) := by
        have hsum_choose : (∑ i ∈ Finset.range (j + 1), j.choose i) = 2 ^ j :=
          Nat.sum_range_choose j
        exact_mod_cast congrArg
          (fun n : ℕ ↦ (n : ℝ) * (M₀ * ((2 * Real.pi * 3) ^ j * (1 + ‖k‖) ^ N))) hsum_choose
    _ = 2 ^ (j + 1) * (2 * Real.pi * 3) ^ j *
          (‖c‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|) *
          (1 + ‖k‖) ^ N := by
        dsimp only [M₀]
        rw [pow_succ]
        ring

/-- Finite-$C^N$ joint spacetime regularity: if $f : \mathbb{T}^2 \to \mathbb{C}$ has $C^m$
periodic lift, $0 < \lambda < 1$, $r(\lambda)$ is $\beta$-Diophantine, and
$N < m - \beta - 1/2$, then `(t, x) ↦ poincareIVPSolution f lam t (x mod ℤ²)` belongs to
$C^N(\mathbb{R} \times \mathbb{R}^2; \mathbb{C})$. -/
theorem contDiff_spacetime_poincareIVPSolution_of_contDiff {f : UnitAddTorus (Fin 2) → ℂ}
    {m N : ℕ} {lam β : ℝ}
    (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam))
    (hN : (N : ℝ) < (m : ℝ) - β - 1 / 2) :
    ContDiff ℝ N fun p : ℝ × (Fin 2 → ℝ) ↦
      poincareIVPSolution f lam p.1 fun j ↦ (p.2 j : UnitAddCircle) := by
  have hsum_sym := summable_one_add_norm_pow_mul_inv_poincareSymbol_of_contDiff hf h0 h1 hD hN
  have hsum_term : Summable fun k : Fin 2 → ℤ ↦
      (‖mFourierCoeff f k‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|) *
        (1 + ‖k‖) ^ N := by
    refine (hsum_sym.mul_left (4 * Real.pi ^ 2)⁻¹).congr fun k ↦ ?_
    ring
  have hterm_cd : ∀ k : Fin 2 → ℤ,
      ContDiff ℝ N fun p : ℝ × (Fin 2 → ℝ) ↦
        poincareIVPMode (mFourierCoeff f k) lam k p.1 *
          mFourier k fun i ↦ (p.2 i : UnitAddCircle) := by
    intro k
    set freq : ℝ := poincareFreq (k 0) (k 1)
    set D : ℂ := ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ)
    have hcos1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (lam * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hcos2 : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.cos (freq * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hφ : ContDiff ℝ ∞ (poincareIVPMode (mFourierCoeff f k) lam k) := by
      have hfun : poincareIVPMode (mFourierCoeff f k) lam k = fun s : ℝ ↦
          (mFourierCoeff f k / D) • ((Real.cos (lam * s) - Real.cos (freq * s) : ℝ) : ℂ) := by
        funext s; rw [poincareIVPMode_def, smul_eq_mul]; dsimp only [D, freq]; ring
      rw [hfun]
      exact (Complex.ofRealCLM.contDiff.comp (hcos1.sub hcos2)).const_smul _
    have hψ : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ mFourier k fun i ↦ (x i : UnitAddCircle) :=
      TauCeti.UnitAddTorus.contDiff_mFourier_coe k
    exact ((hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)).of_le (mod_cast le_top)
  simp_rw [poincareIVPSolution_apply]
  refine contDiff_tsum hterm_cd
    (v := fun j k ↦ 2 ^ (j + 1) * (2 * Real.pi * 3) ^ j *
      ((‖mFourierCoeff f k‖ / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|) *
        (1 + ‖k‖) ^ N))
    (fun j _ ↦ hsum_term.mul_left _) ?_
  intro j k p hj
  have hle := norm_iteratedFDeriv_spacetime_mode_le (mFourierCoeff f k) h0 h1 k
    (by exact_mod_cast hj) p
  linarith

/-- Joint spacetime smoothness: if $f : \mathbb{T}^2 \to \mathbb{C}$ is smooth ($C^\infty$
periodic lift), $0 < \lambda < 1$, and $r(\lambda)$ is $\beta$-Diophantine, then
`(t, x) ↦ poincareIVPSolution f lam t (x mod ℤ²)` belongs to $C^\infty(\mathbb{R} \times
\mathbb{R}^2; \mathbb{C})$. -/
theorem contDiff_infty_spacetime_poincareIVPSolution_of_smooth {f : UnitAddTorus (Fin 2) → ℂ}
    {lam β : ℝ} (hf : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (h0 : 0 < lam) (h1 : lam < 1) (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin 2 → ℝ) ↦
      poincareIVPSolution f lam p.1 fun j ↦ (p.2 j : UnitAddCircle) := by
  rw [contDiff_infty]
  intro N
  let m : ℕ := Nat.ceil ((N : ℝ) + 2 + max β 0)
  have hm : (N : ℝ) < (m : ℝ) - β - 1 / 2 := by
    have hceil : (N : ℝ) + 2 + max β 0 ≤ (m : ℝ) := Nat.le_ceil _
    linarith [le_max_left β 0]
  exact contDiff_spacetime_poincareIVPSolution_of_contDiff
    (hf.of_le (mod_cast le_top)) h0 h1 hD hm

private lemma continuous_of_continuous_spacetime_lift {v : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hv : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ v p.1 fun j ↦ (p.2 j : UnitAddCircle)) :
    Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ v p.1 p.2 := by
  have hq : IsOpenQuotientMap
      (Prod.map id fun x : Fin 2 → ℝ ↦ fun j : Fin 2 ↦ (x j : UnitAddCircle)) :=
    (IsOpenQuotientMap.id (X := ℝ)).prodMap TauCeti.UnitAddTorus.isOpenQuotientMap_coe
  exact hq.isQuotientMap.continuous_iff.2 hv

private lemma time_deriv_of_spacetime_contDiff {v : ℝ → UnitAddTorus (Fin 2) → ℂ} {n : ℕ}
    {Ψ : ℝ × (Fin 2 → ℝ) → ℂ} (hΨ : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) Ψ)
    (hΨ_eq : ∀ (t : ℝ) (x : Fin 2 → ℝ), Ψ (t, x) = v t fun j ↦ (x j : UnitAddCircle)) :
    (Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ v p.1 p.2) ∧
      (∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), DifferentiableAt ℝ (fun s ↦ v s z) t) ∧
      (Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ v s p.2) p.1) ∧
      ∃ Ψ' : ℝ × (Fin 2 → ℝ) → ℂ, ContDiff ℝ (n : ℕ∞) Ψ' ∧
        ∀ (t : ℝ) (x : Fin 2 → ℝ),
          Ψ' (t, x) = deriv (fun s ↦ v s fun j ↦ (x j : UnitAddCircle)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine continuous_of_continuous_spacetime_lift (v := v) ?_
    have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ v p.1 fun j ↦ (p.2 j : UnitAddCircle)) = Ψ :=
      funext fun p ↦ (hΨ_eq p.1 p.2).symm
    rw [heq]
    exact hΨ.continuous
  · intro t z
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    have heq : (fun s : ℝ ↦ v s fun j ↦ (x j : UnitAddCircle)) = fun s ↦ Ψ (s, x) :=
      funext fun s ↦ (hΨ_eq s x).symm
    rw [heq]
    exact ((hΨ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t
  · let Ψ' : ℝ × (Fin 2 → ℝ) → ℂ := fun p ↦ fderiv ℝ Ψ p (1, 0)
    have hΨ' : ContDiff ℝ (n : ℕ∞) Ψ' :=
      (hΨ.fderiv_right (m := (n : ℕ∞)) le_rfl).clm_apply contDiff_const
    refine continuous_of_continuous_spacetime_lift (v := fun t z ↦ deriv (fun s ↦ v s z) t) ?_
    have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦
        deriv (fun s ↦ v s fun j ↦ (p.2 j : UnitAddCircle)) p.1) = Ψ' := by
      funext p
      have hline : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have heq1 : (fun s : ℝ ↦ v s fun j ↦ (p.2 j : UnitAddCircle)) = fun s ↦ Ψ (s, p.2) :=
        funext fun s ↦ (hΨ_eq s p.2).symm
      rw [heq1]
      exact ((hΨ.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    rw [heq]
    exact hΨ'.continuous
  · let Ψ' : ℝ × (Fin 2 → ℝ) → ℂ := fun p ↦ fderiv ℝ Ψ p (1, 0)
    refine ⟨Ψ', (hΨ.fderiv_right (m := (n : ℕ∞)) le_rfl).clm_apply contDiff_const, fun t x ↦ ?_⟩
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have heq1 : (fun s : ℝ ↦ v s fun j ↦ (x j : UnitAddCircle)) = fun s ↦ Ψ (s, x) :=
      funext fun s ↦ (hΨ_eq s x).symm
    rw [heq1]
    exact (((hΨ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hline).deriv).symm

private lemma mFourierCoeff_deriv_time {v : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hv_cont : Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ v p.1 p.2)
    (hv_dt : Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ v s p.2) p.1)
    (hv_diff : ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), DifferentiableAt ℝ (fun s ↦ v s z) t)
    (t : ℝ) (k : Fin 2 → ℤ) :
    mFourierCoeff (fun z ↦ deriv (fun s ↦ v s z) t) k =
      deriv (fun s : ℝ ↦ mFourierCoeff (v s) k) t := by
  let K : Set (ℝ × UnitAddTorus (Fin 2)) :=
    Metric.closedBall t 1 ×ˢ (Set.univ : Set (UnitAddTorus (Fin 2)))
  have hK_c : IsCompact K := (isCompact_closedBall t 1).prod isCompact_univ
  have hK_ne : K.Nonempty := ⟨(t, 0), Metric.mem_closedBall_self zero_le_one, Set.mem_univ _⟩
  obtain ⟨⟨tM, zM⟩, -, hM⟩ := hK_c.exists_isMaxOn hK_ne hv_dt.norm.continuousOn
  set M := ‖deriv (fun s ↦ v s zM) tM‖
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (s : ℝ) (z : UnitAddTorus (Fin 2)) ↦ mFourier (-k) z • v s z)
    (F' := fun (s : ℝ) (z : UnitAddTorus (Fin 2)) ↦
      mFourier (-k) z • deriv (fun r ↦ v r z) s)
    (bound := fun _ ↦ M) (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦ ((mFourier (-k)).continuous.smul
      (hv_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (((mFourier (-k)).continuous.smul
      (hv_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((mFourier (-k)).continuous.smul
      (hv_dt.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs ↦ by
      rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
      have hs' : s ∈ Metric.closedBall t 1 := Metric.ball_subset_closedBall (x := t) (ε := 1) hs
      exact hM (a := (s, z)) ⟨hs', Set.mem_univ z⟩)
    (integrable_const M)
    (Eventually.of_forall fun z s _ ↦ (hv_diff s z).hasDerivAt.const_smul (mFourier (-k) z))
  simpa only [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using hdom.2.deriv.symm

private lemma laplacian_of_spacetime_contDiff {u : ℝ → UnitAddTorus (Fin 2) → ℂ} {n : ℕ}
    {Φ : ℝ × (Fin 2 → ℝ) → ℂ} (hΦ : ContDiff ℝ ((n + 2 : ℕ) : ℕ∞) Φ)
    (hΦ_eq : ∀ (t : ℝ) (x : Fin 2 → ℝ), Φ (t, x) = u t fun j ↦ (x j : UnitAddCircle)) :
    (∀ t : ℝ, ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle)) ∧
      ∃ Φ_lap : ℝ × (Fin 2 → ℝ) → ℂ, ContDiff ℝ (n : ℕ∞) Φ_lap ∧
        ∀ (t : ℝ) (x : Fin 2 → ℝ),
          Φ_lap (t, x) = torusLaplacian (u t) fun j ↦ (x j : UnitAddCircle) := by
  have hspatial : ∀ t : ℝ,
      ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) := by
    intro t
    have heq : (fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle)) = fun x ↦ Φ (t, x) :=
      funext fun x ↦ (hΦ_eq t x).symm
    rw [heq]
    exact (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le
      (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_add_left 2 n))
  refine ⟨hspatial, ?_⟩
  let Φ_dx (i : Fin 2) : ℝ × (Fin 2 → ℝ) → ℂ := fun p ↦ fderiv ℝ Φ p (0, Pi.single i 1)
  have hΦ_dx : ∀ i : Fin 2, ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) (Φ_dx i) := fun i ↦
    (hΦ.fderiv_right (m := ((n + 1 : ℕ) : ℕ∞)) le_rfl).clm_apply contDiff_const
  let Φ_dxx (i : Fin 2) : ℝ × (Fin 2 → ℝ) → ℂ := fun p ↦ fderiv ℝ (Φ_dx i) p (0, Pi.single i 1)
  have hΦ_dxx : ∀ i : Fin 2, ContDiff ℝ (n : ℕ∞) (Φ_dxx i) := fun i ↦
    ((hΦ_dx i).fderiv_right (m := (n : ℕ∞)) le_rfl).clm_apply contDiff_const
  have hps_coe : ∀ (i : Fin 2) (t : ℝ) (x : Fin 2 → ℝ),
      Φ_dxx i (t, x) = torusPartialSq i (u t) (fun j ↦ (x j : UnitAddCircle)) := by
    intro i t x
    have hp1 : ∀ y : Fin 2 → ℝ,
        (torusPartial i (u t) fun j ↦ (y j : UnitAddCircle)) = Φ_dx i (t, y) := by
      intro y
      rw [torusPartial_coe i y ((hspatial t).differentiable (by norm_cast) y)]
      have hline : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (t, w))
          (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)) y :=
        (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      have hcomp := ((hΦ.differentiable (by simp) (t, y)).hasFDerivAt.comp y hline).fderiv
      have heq1 : (fun w : Fin 2 → ℝ ↦ u t fun j ↦ (w j : UnitAddCircle)) = Φ ∘ Prod.mk t :=
        funext fun w ↦ (hΦ_eq t w).symm
      rw [heq1, hcomp]
      rfl
    rw [torusPartialSq_def, torusPartial_coe i x (contDiff_torusPartial_lift i (m := 1)
      (hspatial t) |>.differentiable one_ne_zero x)]
    have heq2 : (fun y : Fin 2 → ℝ ↦ torusPartial i (u t) fun j ↦ (y j : UnitAddCircle)) =
        Φ_dx i ∘ Prod.mk t := funext hp1
    rw [heq2]
    have hline : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (t, w))
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := (((hΦ_dx i).differentiable (by simp) (t, x)).hasFDerivAt.comp x hline).fderiv
    rw [hcomp]
    rfl
  refine ⟨fun p ↦ Φ_dxx 0 p + Φ_dxx 1 p, (hΦ_dxx 0).add (hΦ_dxx 1), fun t x ↦ ?_⟩
  dsimp only
  rw [torusLaplacian_def, Pi.add_apply, hps_coe 0 t x, hps_coe 1 t x]

/-- Classical solution existence for finite-$C^m$ forcing: whenever
$f : \mathbb{T}^2 \to \mathbb{C}$ has $C^m$ periodic lift with $4 < m - \beta - 1/2$, zero
spatial mean $\hat{f}(0, 0) = 0$, $0 < \lambda < 1$, and $r(\lambda)$ is $\beta$-Diophantine,
`poincareIVPSolution f lam` is a classical solution
(`IsClassicalPoincareSolution f lam (poincareIVPSolution f lam)`). -/
theorem isClassicalPoincareSolution_poincareIVPSolution_of_contDiff
    {f : UnitAddTorus (Fin 2) → ℂ} {m : ℕ} {lam β : ℝ}
    (hm : (4 : ℝ) < (m : ℝ) - β - 1 / 2)
    (hf : ContDiff ℝ m fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (hf0 : mFourierCoeff f 0 = 0) (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    IsClassicalPoincareSolution f lam (poincareIVPSolution f lam) := by
  let u := poincareIVPSolution f lam
  have hΦ : ContDiff ℝ 4 fun p : ℝ × (Fin 2 → ℝ) ↦ u p.1 fun j ↦ (p.2 j : UnitAddCircle) :=
    contDiff_spacetime_poincareIVPSolution_of_contDiff hf h0 h1 hD hm
  have hf_cont : Continuous f := UnitAddTorus.continuous_of_contDiff_lift hf
  obtain ⟨hcont_u, hdiff_t, hcont_dt, Φ_dt, hΦ_dt, hΦ_dt_eq⟩ :=
    time_deriv_of_spacetime_contDiff (v := u) (n := 3) hΦ (fun _ _ ↦ rfl)
  obtain ⟨_, hdiff_dt_t, hcont_dtt, _⟩ :=
    time_deriv_of_spacetime_contDiff
      (v := fun t z ↦ deriv (fun s ↦ u s z) t) (n := 2) hΦ_dt hΦ_dt_eq
  obtain ⟨hcont_spatial, Φ_lap, hΦ_lap, hΦ_lap_eq⟩ :=
    laplacian_of_spacetime_contDiff (u := u) (n := 2) hΦ (fun _ _ ↦ rfl)
  obtain ⟨hcont_lap, hdiff_lap_t, hcont_dt_lap, Φ_dt_lap, hΦ_dt_lap, hΦ_dt_lap_eq⟩ :=
    time_deriv_of_spacetime_contDiff
      (v := fun t z ↦ torusLaplacian (u t) z) (n := 1) hΦ_lap hΦ_lap_eq
  obtain ⟨_, hdiff_dt_lap_t, hcont_dtt_lap, _⟩ :=
    time_deriv_of_spacetime_contDiff
      (v := fun t z ↦ deriv (fun r ↦ torusLaplacian (u r) z) t) (n := 0) hΦ_dt_lap hΦ_dt_lap_eq
  have hinit0 : ∀ z : UnitAddTorus (Fin 2), u 0 z = 0 := fun z ↦ by
    dsimp only [u]
    rw [poincareIVPSolution_apply]
    simp only [poincareIVPMode_def, mul_zero, Real.cos_zero, sub_self, Complex.ofReal_zero,
      zero_div, zero_mul, tsum_zero]
  have hsum_sym := summable_one_add_norm_pow_mul_inv_poincareSymbol_of_contDiff
    (q := 0) hf h0 h1 hD (by linarith)
  have hm_u : ∀ (t : ℝ) (k : Fin 2 → ℤ),
      mFourierCoeff (u t) k = poincareIVPMode (mFourierCoeff f k) lam k t := by
    intro t k
    have hsum_c : Summable fun n : Fin 2 → ℤ ↦
        (1 + ‖n‖) ^ (0 : ℕ) * ‖poincareIVPMode (mFourierCoeff f n) lam n t‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (hsum_sym.mul_left (1 / (2 * Real.pi ^ 2)))
      calc (1 + ‖n‖) ^ (0 : ℕ) * ‖poincareIVPMode (mFourierCoeff f n) lam n t‖
          ≤ (1 + ‖n‖) ^ (0 : ℕ) *
              (‖mFourierCoeff f n‖ * (1 / (2 * Real.pi ^ 2)) *
                |(poincareSymbol lam (n 0) (n 1))⁻¹|) :=
            mul_le_mul_of_nonneg_left (norm_poincareIVPMode_le_inv_symbol _ lam n t) (by positivity)
        _ = 1 / (2 * Real.pi ^ 2) *
              ((1 + ‖n‖) ^ (0 : ℕ) *
                (‖mFourierCoeff f n‖ * |(poincareSymbol lam (n 0) (n 1))⁻¹|)) := by ring
    exact (contDiff_and_mFourierCoeff_tsum hsum_c).2 k
  have hinit1 : ∀ z : UnitAddTorus (Fin 2), deriv (fun s ↦ u s z) 0 = 0 := by
    have hcont_g : Continuous fun z : UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ u s z) 0 :=
      hcont_dt.comp (continuous_const.prodMk continuous_id)
    have hg_zero : (fun z : UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ u s z) 0) = 0 := by
      refine eq_zero_of_continuous_of_mFourierCoeff_eq_zero hcont_g fun k ↦ ?_
      rw [mFourierCoeff_deriv_time hcont_u hcont_dt hdiff_t 0 k]
      have hfun : (fun s : ℝ ↦ mFourierCoeff (u s) k) =
          poincareIVPMode (mFourierCoeff f k) lam k := funext fun s ↦ hm_u s k
      rw [hfun]
      by_cases hk : k = 0
      · subst hk
        have hzero : poincareIVPMode (mFourierCoeff f 0) lam 0 = fun _ ↦ 0 :=
          funext fun s ↦ poincareIVPMode_zero_mode (mFourierCoeff f 0) lam s
        rw [hzero, deriv_const']
      · exact (poincareIVPMode_solves_ode (mFourierCoeff f k)
          (poincareSymbol_ne_zero_of_irrational h0 h1 hD.irrational hk)).2.2.2.1
    exact fun z ↦ congrFun hg_zero z
  have hpde : ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)),
      deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t +
          torusPartialSq 1 (u t) z =
        f z * (Real.cos (lam * t) : ℂ) := by
    intro t
    let res : UnitAddTorus (Fin 2) → ℂ := fun z ↦
      deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t +
        torusPartialSq 1 (u t) z - f z * (Real.cos (lam * t) : ℂ)
    have hcont_res : Continuous res :=
      ((hcont_dtt_lap.comp (continuous_const.prodMk continuous_id)).add
        (continuous_torusPartialSq 1 (hcont_spatial t))).sub
        (hf_cont.mul continuous_const)
    have hres_zero : res = 0 := by
      refine eq_zero_of_continuous_of_mFourierCoeff_eq_zero hcont_res fun k ↦ ?_
      have hd2_lap :
          mFourierCoeff (fun z ↦ deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) k =
            deriv (deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) t := by
        rw [mFourierCoeff_deriv_time hcont_dt_lap hcont_dtt_lap hdiff_dt_lap_t t k]
        have hfun1 :
            (fun s : ℝ ↦ mFourierCoeff (fun z ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) k) =
              deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k :=
          funext fun s ↦ mFourierCoeff_deriv_time hcont_lap hcont_dt_lap hdiff_lap_t s k
        rw [hfun1]
      have h0_int : Integrable (fun z : UnitAddTorus (Fin 2) ↦
          deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) volume :=
        (hcont_dtt_lap.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have h1_int : Integrable (torusPartialSq 1 (u t)) volume :=
        (continuous_torusPartialSq 1 (hcont_spatial t)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have h2_int : Integrable (fun z : UnitAddTorus (Fin 2) ↦
          f z * (Real.cos (lam * t) : ℂ)) volume :=
        (hf_cont.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
      have h2_neg : Integrable (fun z : UnitAddTorus (Fin 2) ↦
          -(f z * (Real.cos (lam * t) : ℂ))) volume := h2_int.neg
      change mFourierCoeff (((fun z ↦ deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) +
        torusPartialSq 1 (u t)) + fun z ↦ -(f z * (Real.cos (lam * t) : ℂ))) k = 0
      rw [UnitAddTorus.mFourierCoeff_add (h0_int.add h1_int) h2_neg k,
        UnitAddTorus.mFourierCoeff_add h0_int h1_int k, hd2_lap,
        mFourierCoeff_torusPartialSq 1 (hcont_spatial t) k]
      have hrhs_eq : mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦
          -(f z * (Real.cos (lam * t) : ℂ))) k =
          -(mFourierCoeff f k * (Real.cos (lam * t) : ℂ)) := by
        have hsm : (fun z : UnitAddTorus (Fin 2) ↦ -(f z * (Real.cos (lam * t) : ℂ))) =
            (-(Real.cos (lam * t) : ℂ)) • f := funext fun z ↦ by simp [smul_eq_mul, mul_comm]
        rw [hsm, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
        ring
      rw [hrhs_eq]
      set c_k : ℂ := -4 * (Real.pi : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2)
      have hlap_mode : (fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) =
          fun s ↦ c_k * poincareIVPMode (mFourierCoeff f k) lam k s := funext fun s ↦ by
        rw [mFourierCoeff_torusLaplacian (hcont_spatial s) k, hm_u s k]
      by_cases hk : k = 0
      · subst hk
        simp [c_k, hlap_mode, hf0]
      · obtain ⟨hd1_m, hd2_m, _, _, hode_m⟩ := poincareIVPMode_solves_ode (mFourierCoeff f k)
          (poincareSymbol_ne_zero_of_irrational h0 h1 hD.irrational hk)
        have hdd_lap : deriv (deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) t =
            c_k * deriv (deriv (poincareIVPMode (mFourierCoeff f k) lam k)) t := by
          rw [hlap_mode]
          have hd1_s : (deriv fun s : ℝ ↦ c_k * poincareIVPMode (mFourierCoeff f k) lam k s) =
              fun s ↦ c_k * deriv (poincareIVPMode (mFourierCoeff f k) lam k) s := funext fun s ↦
            ((hd1_m s).hasDerivAt.const_mul c_k).deriv
          rw [hd1_s]
          exact ((hd2_m t).hasDerivAt.const_mul c_k).deriv
        rw [hdd_lap, hm_u t k]
        have hcomb : c_k * deriv (deriv (poincareIVPMode (mFourierCoeff f k) lam k)) t +
            -4 * (Real.pi : ℂ) ^ 2 * (k 1 : ℂ) ^ 2 * poincareIVPMode (mFourierCoeff f k) lam k t =
              mFourierCoeff f k * (Real.cos (lam * t) : ℂ) := by
          rw [← hode_m t]
          dsimp only [c_k]
          ring
        rw [hcomb, add_neg_cancel]
    exact fun z ↦ sub_eq_zero.1 (congrFun hres_zero z)
  exact ⟨hcont_spatial, hcont_u, hdiff_t, hcont_dt, hdiff_dt_t, hcont_dtt, hcont_lap,
    hdiff_lap_t, hcont_dt_lap, hdiff_dt_lap_t, hcont_dtt_lap, hpde, hinit0, hinit1⟩

/-- Existence of a genuine classical solution to the Poincaré problem (`\ref{eq:1}`): whenever
$f \in C^\infty(\mathbb{T}^2; \mathbb{C})$ has zero spatial mean $\hat{f}(0, 0) = 0$,
$0 < \lambda < 1$, and $r(\lambda)$ is $\beta$-Diophantine, `poincareIVPSolution f lam` is a
classical solution (`IsClassicalPoincareSolution f lam (poincareIVPSolution f lam)`). -/
theorem isClassicalPoincareSolution_poincareIVPSolution {f : UnitAddTorus (Fin 2) → ℂ}
    {lam β : ℝ} (hf : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle))
    (hf0 : mFourierCoeff f 0 = 0) (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    IsClassicalPoincareSolution f lam (poincareIVPSolution f lam) := by
  let m : ℕ := Nat.ceil (5 + max β 0)
  have hm : (4 : ℝ) < (m : ℝ) - β - 1 / 2 := by
    have hceil : 5 + max β 0 ≤ (m : ℝ) := Nat.le_ceil _
    linarith [le_max_left β 0]
  exact isClassicalPoincareSolution_poincareIVPSolution_of_contDiff
    hm (hf.of_le (mod_cast le_top)) hf0 h0 h1 hD

/-- Zero-mean classical uniqueness: if $0 < \lambda < 1$, $r(\lambda)$ is irrational, and `u` is
any classical solution of the Poincaré problem with zero spatial mean $\hat{u}(t, 0) = 0$ for all
$t \in \mathbb{R}$, then `u` coincides pointwise with `poincareIVPSolution f lam`. -/
theorem eq_poincareIVPSolution_of_isClassicalPoincareSolution
    {f : UnitAddTorus (Fin 2) → ℂ} {lam : ℝ} {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hu : IsClassicalPoincareSolution f lam u) (h0 : 0 < lam) (h1 : lam < 1)
    (hirr : Irrational (squareRotNumber lam))
    (hu0 : ∀ t : ℝ, mFourierCoeff (u t) 0 = 0) :
    ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), u t z = poincareIVPSolution f lam t z := by
  intro t z
  have hcoeff_all : ∀ k : Fin 2 → ℤ,
      mFourierCoeff (u t) k = poincareIVPMode (mFourierCoeff f k) lam k t := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [hu0 t, poincareIVPMode_zero_mode]
    · exact eq_poincareIVPMode_of_isModewisePoincareIVP h0 h1 hirr hu.isModewisePoincareIVP hk t
  have hu_cd := hu.contDiff_spatial t
  have hu_cont : Continuous (u t) := UnitAddTorus.continuous_of_contDiff_lift hu_cd
  let uC : C(UnitAddTorus (Fin 2), ℂ) := ⟨u t, hu_cont⟩
  set Ut : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin 2))) ℂ uC
  have hUt_mem : UnitAddTorus.MemFracSobolev (2 : ℝ) Ut :=
    UnitAddTorus.memFracSobolev_nat_of_contDiff hu_cont hu_cd
  have hcard : ((0 : ℕ) : ℝ) + (Fintype.card (Fin 2) : ℝ) / 2 < (2 : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_zero, Nat.cast_ofNat]
    norm_num
  have hsum_u : Summable fun k : Fin 2 → ℤ ↦
      (1 + ‖k‖) ^ (0 : ℕ) * ‖mFourierCoeff (u t) k‖ := by
    refine (UnitAddTorus.summable_one_add_norm_pow_mul_norm_mFourierCoeff
      (k := 0) hcard hUt_mem).congr fun k ↦ ?_
    rw [mFourierCoeff_congr_ae_finTwo
      (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) uC) k]
    rfl
  obtain ⟨hv_cd, hv_coeff⟩ := contDiff_and_mFourierCoeff_tsum hsum_u
  let v : UnitAddTorus (Fin 2) → ℂ :=
    fun w ↦ ∑' k : Fin 2 → ℤ, mFourierCoeff (u t) k * mFourier k w
  have hv_cont : Continuous v := UnitAddTorus.continuous_of_contDiff_lift hv_cd
  have hdiff_zero : v - u t = 0 := by
    refine eq_zero_of_continuous_of_mFourierCoeff_eq_zero (hv_cont.sub hu_cont) fun k ↦ ?_
    have hv_int : Integrable v volume :=
      hv_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hu_int : Integrable (u t) volume :=
      hu_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hsub_eq : v - u t = v + (-1 : ℂ) • u t := funext fun z ↦ by simp [sub_eq_add_neg]
    rw [hsub_eq, UnitAddTorus.mFourierCoeff_add hv_int (hu_int.smul _) k,
      UnitAddTorus.mFourierCoeff_smul, hv_coeff k]
    ring
  have heq_u : u t = v := (sub_eq_zero.1 hdiff_zero).symm
  rw [congrFun heq_u z]
  dsimp only [v]
  rw [poincareIVPSolution_apply]
  refine tsum_congr fun k ↦ ?_
  rw [hcoeff_all k]

/-- Joint intended-domain non-vacuity witness: for $\lambda = 1 / \sqrt{3} \in (0, 1)$,
$\beta = 0$, and the smooth zero-mean forcing $f(x_1, x_2) = e^{2\pi i(x_1 + x_2)}$, $r(\lambda) =
\sqrt{2} - 1$ is $0$-Diophantine, $u = \text{poincareIVPSolution } f\,\lambda$ is a nontrivial
classical solution (`IsClassicalPoincareSolution f lam u` with $u(\pi\sqrt{3}, 0) \ne 0$), and
$u(t) \in C^\infty(\mathbb{T}^2)$ for every $t \in \mathbb{R}$. -/
theorem exists_smooth_diophantine_classicalPoincareSolution :
    let lam : ℝ := 1 / Real.sqrt 3
    let f : UnitAddTorus (Fin 2) → ℂ := ⇑(mFourier (![1, 1] : Fin 2 → ℤ))
    let u := poincareIVPSolution f lam
    0 < lam ∧ lam < 1 ∧
      IsBetaDiophantine 0 (squareRotNumber lam) ∧
      (ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle)) ∧
      mFourierCoeff f 0 = 0 ∧
      IsClassicalPoincareSolution f lam u ∧
      u (Real.pi * Real.sqrt 3) 0 ≠ 0 ∧
      ∀ t : ℝ, ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) := by
  intro lam f u
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h0 : 0 < lam := by dsimp only [lam]; positivity
  have h1 : lam < 1 := by dsimp only [lam]; exact (div_lt_one hs3_pos).2 hs3_gt
  have hD : IsBetaDiophantine 0 (squareRotNumber lam) := by
    refine ⟨2 / 7, ?_⟩
    dsimp only [lam]
    rw [squareRotNumber_one_div_sqrt_three]
    exact isBetaDiophantineWith_sqrt_two_sub_one le_rfl
  have hf_cd : ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ f fun j ↦ (x j : UnitAddCircle) :=
    TauCeti.UnitAddTorus.contDiff_mFourier_coe (![1, 1] : Fin 2 → ℤ)
  have hf_coeff : ∀ k : Fin 2 → ℤ,
      mFourierCoeff f k = (Pi.single (![1, 1] : Fin 2 → ℤ) (1 : ℂ) : (Fin 2 → ℤ) → ℂ) k := by
    intro k
    dsimp only [f]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  have hf0 : mFourierCoeff f 0 = 0 := by
    rw [hf_coeff]
    refine Pi.single_eq_of_ne (fun h ↦ ?_) _
    have h0' : (0 : Fin 2 → ℤ) 0 = (![1, 1] : Fin 2 → ℤ) 0 := congrFun h 0
    simp at h0'
  have hclass : IsClassicalPoincareSolution f lam u :=
    isClassicalPoincareSolution_poincareIVPSolution hf_cd hf0 h0 h1 hD
  have hsmooth : ∀ t : ℝ, ContDiff ℝ ∞ fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle) :=
    contDiff_infty_poincareIVPSolution_of_smooth hf_cd h0 h1 hD
  have hu_at : u (Real.pi * Real.sqrt 3) 0 =
      poincareIVPMode 1 lam (![1, 1] : Fin 2 → ℤ) (Real.pi * Real.sqrt 3) := by
    dsimp only [u]
    rw [poincareIVPSolution_apply, tsum_eq_single (![1, 1] : Fin 2 → ℤ)]
    · have hzero_eq : (0 : UnitAddTorus (Fin 2)) = fun _ : Fin 2 ↦ ((0 : ℝ) : UnitAddCircle) :=
        funext fun _ ↦ rfl
      rw [hf_coeff, Pi.single_eq_same, hzero_eq, TauCeti.UnitAddTorus.mFourier_coe_apply]
      simp
    · intro k hk
      rw [hf_coeff, Pi.single_eq_of_ne hk, poincareIVPMode_zero_coeff, zero_mul]
  have hu_ne : u (Real.pi * Real.sqrt 3) 0 ≠ 0 := by
    rw [hu_at]
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlam_sq : lam ^ 2 = 1 / 3 := by
      dsimp only [lam]; rw [one_div, inv_pow, hs3_sq, one_div]
    have hsym_val : poincareSymbol lam ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) =
        -(1 / 3 : ℝ) := by
      rw [poincareSymbol_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_pow, one_mul]
      rw [hlam_sq]; norm_num
    have hlam_t : Real.cos (lam * (Real.pi * Real.sqrt 3)) = -1 := by
      have hmul : lam * (Real.pi * Real.sqrt 3) = Real.pi := by
        dsimp only [lam]; field_simp [hs3_pos.ne']
      rw [hmul, Real.cos_pi]
    have hω_val : poincareFreq ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) =
        1 / Real.sqrt 2 := by
      rw [poincareFreq_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, abs_one, one_pow]
      norm_num
    have hcos_lt : Real.cos
        (poincareFreq ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) *
          (Real.pi * Real.sqrt 3)) > -1 := by
      set θ : ℝ := Real.pi -
        poincareFreq ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) * (Real.pi * Real.sqrt 3)
      have hratio : poincareFreq ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) *
          (Real.pi * Real.sqrt 3) = Real.pi * Real.sqrt (3 / 2 : ℝ) := by
        rw [hω_val, Real.sqrt_div (by norm_num)]; ring
      have hs3_lt_2 : Real.sqrt (3 / 2 : ℝ) < 4 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hs3_gt_1 : 1 < Real.sqrt (3 / 2 : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hθ_lo : -(Real.pi / 3) < θ := by dsimp only [θ]; rw [hratio]; nlinarith [Real.pi_pos]
      have hθ_hi : θ < 0 := by dsimp only [θ]; rw [hratio]; nlinarith [Real.pi_pos]
      have hcos_eq : Real.cos (poincareFreq ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) *
          (Real.pi * Real.sqrt 3)) = -Real.cos θ := by
        have harg : poincareFreq ((![1, 1] : Fin 2 → ℤ) 0) ((![1, 1] : Fin 2 → ℤ) 1) *
            (Real.pi * Real.sqrt 3) = Real.pi - θ := by dsimp only [θ]; ring
        rw [harg, Real.cos_pi_sub]
      rw [hcos_eq]
      have hcos_θ : Real.cos θ < 1 := by
        by_contra hge
        have h1_cos : Real.cos θ = 1 := le_antisymm (Real.cos_le_one θ) (not_lt.1 hge)
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 h1_cos
        rcases le_or_gt n (-1) with hle | hgt
        · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hle
          nlinarith [Real.pi_pos]
        · have hge0 : (0 : ℤ) ≤ n := Int.lt_iff_add_one_le.1 hgt
          have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge0
          nlinarith [Real.pi_pos]
      linarith
    rw [poincareIVPMode_def, one_mul, hlam_t, hsym_val]
    intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.div_ofReal_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hden_ne : (4 * Real.pi ^ 2 * -(1 / 3 : ℝ)) ≠ 0 := by
      have : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      linarith
    have hnum := (div_eq_zero_iff.1 hre).resolve_right hden_ne
    linarith
  exact ⟨h0, h1, hD, hf_cd, hf0, hclass, hu_ne, hsmooth⟩

end SmoothRegularity

end Papers.arxiv_2210_13384
