module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import Papers.arxiv_2207_00923.BilinearEstimate

import PaperLib.NumberTheory.ExponentialSum.BourgainExponentPair
import PaperLib.NumberTheory.ExponentialSum.Monomial.ExponentPairProcess
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 1.1 and Remark 1: Fractional Sums of the $k$-Fold Divisor Function

This module completes the proof of Theorem 1.1 (`\label{th2}`, lines 165--175) and all three
parts of Remark 1 (lines 176--195) of Wei Zhang, *On fractional sums of the divisor functions*,
`arXiv:2207.00923v1`.

Combining the hyperbola sawtooth reduction (`HyperbolaReduction`), the dyadic shell
decomposition (`abs_sum_Ioc_le_sum_dyadic_shells`), and the uniform dyadic shell estimate
(`exists_abs_sum_Ioc_divisorCount_sawtooth_shell_le`), we prove:
1. **Remark 1(a)** (`isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair`):
   for every $k \in \mathbb{N}$, every finite-jet exponent pair $(\kappa, \lambda)$, and every
   $\varepsilon > 0$,
   $$S_{\tau_k}(x) = C_{\tau_k} x + O\!\left(x^{\frac{2\kappa + \lambda + 3}{4\kappa + \lambda + 7}
     + \varepsilon}\right).$$
2. **Theorem 1.1** (`isBigO_fractionalSum_divisorCount_sub`,
   `isBigO_fractionalSum_divisorCount_sub_complex`): specializing to the unconditionally proved
   exponent pair $(\kappa, \lambda) = (1/2, 1/2)$ (`CircleMethod.isFiniteJetExponentPair_half_half`)
   yields
   $$S_{\tau_k}(x) = C_{\tau_k} x + O\!\left(x^{9/19 + \varepsilon}\right),$$
   strictly improving Liu--Wu--Yang's exponent $\theta(k) = (5k - 1)/(10k - 1)$ for all $k \ge 3$
   (and matching $9/19$ at $k = 2$).
3. **Remark 1(b)** (`vanDerCorputB_iterate_five_bourgain`,
   `exponentPairTheta_bourgain_BA5`, `bourgain_BA5_lt_nine_div_nineteen`,
   `isFiniteJetExponentPair_bourgain_BA5`,
   `isBigO_fractionalSum_divisorCount_sub_of_bourgain_BA5`): the exact van der Corput $BA^5$
   computation $BA^5(13/84, 55/84) = (1653/3494, 1760/3494)$ giving $\theta = 7774/16415 < 9/19$,
   together with the $BA^5$ finite-jet pair $(1653/3494 + \delta', 1760/3494 + \delta')$ and
   $O(x^{7774/16415 + \varepsilon})$ asymptotic derived from Bourgain's (2017) Theorem 6
   exponent-pair megatheorem (`CircleMethod.isGKExponentPair_bourgain`) and the proved van der
   Corput $BA^5$ process.
4. **Remark 1(c)** (`isBigO_fractionalSum_divisorCount_sub_of_conjecture`): assuming the
   exponent-pair conjecture (`CircleMethod.FiniteJetExponentPairConjecture`),
   $$S_{\tau_k}(x) = C_{\tau_k} x + O\!\left(x^{7/15 + \varepsilon}\right).$$

## Main declarations

- `Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair`:
  general exponent-pair asymptotic formula (Remark 1(a)).
- `Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub`: real-valued Theorem 1.1.
- `Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub_complex`: complex-valued
  Theorem 1.1.
- `Papers.arxiv_2207_00923.nine_div_nineteen_le_lwy_exponent` and
  `Papers.arxiv_2207_00923.nine_div_nineteen_lt_lwy_exponent`: comparison with
  $\theta(k) = (5k - 1)/(10k - 1)$.
- `Papers.arxiv_2207_00923.vanDerCorputA`, `Papers.arxiv_2207_00923.vanDerCorputB`,
  `Papers.arxiv_2207_00923.vanDerCorputB_iterate_five_bourgain`,
  `Papers.arxiv_2207_00923.exponentPairTheta_bourgain_BA5`,
  `Papers.arxiv_2207_00923.isFiniteJetExponentPair_bourgain_BA5`, and
  `Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub_of_bourgain_BA5`: Remark 1(b).
- `Papers.arxiv_2207_00923.isBigO_fractionalSum_divisorCount_sub_of_conjecture`: Remark 1(c).

## Source correspondence

`main.tex` (`arXiv:2207.00923v1`), Section 1 (lines 160--195) and
Section 2 (lines 281--298, 419--424).

## Formalization Notes

None (uses the repaired Lemma 2.2 from `Lemmas.lean`; see
`Papers/arxiv_2207_00923/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_00923

/-! ### 1. Remark 1(a): General Exponent-Pair Asymptotic Formula -/

section GeneralExponentPair

private lemma log_le_inv_mul_rpow_main {u η : ℝ} (hu : 1 ≤ u) (hη : 0 < η) :
    Real.log u ≤ η⁻¹ * u ^ η := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : η * Real.log u = Real.log (u ^ η) := (Real.log_rpow hu_pos η).symm
  have h2 : Real.log (u ^ η) ≤ u ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos η)
  rw [← div_eq_inv_mul, le_div_iff₀ hη]
  linarith

private lemma natLog_two_le_log_div_main {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (hnu : (n : ℝ) ≤ u) :
    (Nat.log 2 n : ℝ) ≤ Real.log u / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.log_zero_right, Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg hu) hlog2.le
  · have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ u :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hn0 : (2 : ℝ) ^ Nat.log 2 n ≤ n).trans hnu
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2).mpr hlog

private lemma exponentPairTheta_add_le {κ lam δ : ℝ} (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) :
    exponentPairTheta (κ + δ) (lam + δ) ≤ exponentPairTheta κ lam + δ := by
  rw [exponentPairTheta_def, exponentPairTheta_def]
  have hden1 : 0 < 4 * κ + lam + 7 := by linarith
  have hden2 : 0 < 4 * (κ + δ) + (lam + δ) + 7 := by linarith
  have h1 : (2 * (κ + δ) + (lam + δ) + 3) / (4 * (κ + δ) + (lam + δ) + 7) ≤
      (2 * κ + lam + 3 + 3 * δ) / (4 * κ + lam + 7) := by
    rw [show 2 * (κ + δ) + (lam + δ) + 3 = 2 * κ + lam + 3 + 3 * δ by ring]
    exact div_le_div_of_nonneg_left (by linarith) hden1 (by linarith)
  have h2 : (2 * κ + lam + 3 + 3 * δ) / (4 * κ + lam + 7) =
      (2 * κ + lam + 3) / (4 * κ + lam + 7) + (3 / (4 * κ + lam + 7)) * δ := by
    field_simp [hden1.ne']
  have h3 : (3 / (4 * κ + lam + 7)) * δ ≤ δ := by
    have hfrac : 3 / (4 * κ + lam + 7) ≤ 1 := (div_le_one hden1).mpr (by linarith)
    exact mul_le_of_le_one_left hδ hfrac
  linarith

/-- **Remark 1(a)** (`main.tex`, lines 177--183): for every $k \in \mathbb{N}$, every finite-jet
exponent pair $(\kappa, \lambda)$, and every $\varepsilon > 0$,
$$S_{\tau_k}(x) = \sum_{n \le x} \tau_k(\lfloor x / n \rfloor) =
  \sum_{n = 1}^{\infty} \frac{\tau_k(n)}{n(n + 1)}\, x +
  O\!\left(x^{\frac{2\kappa + \lambda + 3}{4\kappa + \lambda + 7} + \varepsilon}\right).$$ -/
theorem isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair (k : ℕ)
    {κ lam ε : ℝ} (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    (fun x : ℝ ↦
      fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) * x)
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ (exponentPairTheta κ lam + ε)) := by
  obtain ⟨hκ0, _, hlam0, hlam1, _⟩ := CircleMethod.isFiniteJetExponentPair_iff.mp hpair
  set θ : ℝ := exponentPairTheta κ lam
  have hθ_lo : (7 : ℝ) / 15 ≤ θ := seven_div_fifteen_le_exponentPairTheta hκ0 hlam0
  have hθ_hi : θ ≤ 1 / 2 := exponentPairTheta_le_half hκ0 hlam0 hlam1
  have hθ_pos : 0 < θ := by linarith
  rcases lt_or_ge k 2 with hk2 | hk
  · -- Base cases k = 0 and k = 1 have uniform O(1) error
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hpow_ge1 : 1 ≤ x ^ (θ + ε) := Real.one_le_rpow hx (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    have herr : |fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) * x| ≤ 2 := by
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact abs_fractionalSum_divisorCount_zero_sub_le hx
      · exact abs_fractionalSum_divisorCount_one_sub_le hx
    linarith
  · -- Main case k ≥ 2 via hyperbola sawtooth reduction + dyadic shells
    set η : ℝ := min (ε / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hη_le_half : η ≤ ε / 2 := min_le_left _ _
    obtain ⟨C_red, hCred_pos, hred⟩ :=
      exists_abs_fractionalSum_divisorCount_sub_le_sawtooth k hη_pos hη_lt1
    obtain ⟨X_s, hXs_ge4, C_s, hCs_pos, hshell⟩ :=
      exists_abs_sum_Ioc_divisorCount_sawtooth_shell_le hk hpair hη_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set C_log : ℝ := (Real.log 2)⁻¹ * η⁻¹ + 1
    have hClog_pos : 0 < C_log := by positivity
    set C : ℝ := C_red + 2 * C_s * C_log
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_atTop.mpr ⟨max X_s 8, fun x hx ↦ ?_⟩⟩
    have hx_Xs : X_s ≤ x := (le_max_left _ _).trans hx
    have hx_ge8 : 8 ≤ x := (le_max_right _ _).trans hx
    have hx_ge1 : 1 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    set N : ℝ := x ^ θ
    have hN_ge2 : 2 ≤ N := by
      have h8 : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
        have : ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 2 := by
          rw [← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
        simpa [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using this.symm
      calc (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := h8
        _ ≤ (8 : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ x ^ θ := Real.rpow_le_rpow (by norm_num) hx_ge8 hθ_pos.le
    have hN_ge1 : 1 ≤ N := by linarith
    have hN_sq : N ^ 2 ≤ x := by
      dsimp [N]
      rw [← Real.rpow_natCast (x ^ θ) 2, ← Real.rpow_mul hx_pos.le]
      exact (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by push_cast; linarith)).trans_eq
        (Real.rpow_one x)
    have hmaster := hred (x := x) (N := N) hN_ge2 hN_sq
    set D_top : ℕ := ⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊ - 1
    have hDtop_le_x : (D_top : ℝ) ≤ x := by
      have h1 : D_top ≤ ⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊ := Nat.sub_le _ 1
      have h2 : (D_top : ℝ) ≤ x / ((⌊N⌋₊ + 1 : ℕ) : ℝ) :=
        (by exact_mod_cast h1 : (D_top : ℝ) ≤ ⌊x / ((⌊N⌋₊ + 1 : ℕ) : ℝ)⌋₊).trans
          (Nat.floor_le (by positivity))
      exact h2.trans (div_le_self hx_pos.le (by exact_mod_cast (by omega : 1 ≤ ⌊N⌋₊ + 1)))
    have hcount_le : ((Nat.log 2 D_top + 1 : ℕ) : ℝ) ≤ C_log * x ^ η := by
      have h1 := natLog_two_le_log_div_main hx_ge1 hDtop_le_x
      have h2 := log_le_inv_mul_rpow_main hx_ge1 hη_pos
      have hxη : 1 ≤ x ^ η := Real.one_le_rpow hx_ge1 hη_pos.le
      have h3 : Real.log x / Real.log 2 ≤ (Real.log 2)⁻¹ * η⁻¹ * x ^ η := by
        rw [div_eq_inv_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlog2.le)
      push_cast; dsimp [C_log]; linarith
    -- Bound both sawtooth sums (δ = 0 and δ = 1) via dyadic shell decomposition
    have hsaw_bound : ∀ δ : ℕ, δ ≤ 1 →
        |∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top,
            (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ))| ≤
          C_s * C_log * x ^ (θ + ε) := fun δ hδ ↦ by
      have hdyad := abs_sum_Ioc_le_sum_dyadic_shells
        (fun d ↦ (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ)))
        hN_ge1 D_top
      have hper : ∀ r ∈ Finset.range (Nat.log 2 D_top + 1),
          |∑ d ∈ Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊ (min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊),
              (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ))| ≤
            C_s * x ^ (θ + η) := fun r _ ↦ by
        by_cases hne : (Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊
            (min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊)).Nonempty
        · have hmem := dyadicShellScale_mem_Icc hx_pos.le hN_ge1 hne
          exact hshell hx_Xs hmem.1 hmem.2 (min_le_right _ _) hδ
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
          positivity
      calc |∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top,
              (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ))|
          ≤ ∑ r ∈ Finset.range (Nat.log 2 D_top + 1),
              |∑ d ∈ Finset.Ioc ⌊(2 : ℝ) ^ r * N⌋₊ (min D_top ⌊2 * ((2 : ℝ) ^ r * N)⌋₊),
                (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ))| := hdyad
        _ ≤ ∑ _r ∈ Finset.range (Nat.log 2 D_top + 1), C_s * x ^ (θ + η) :=
            Finset.sum_le_sum hper
        _ = ((Nat.log 2 D_top + 1 : ℕ) : ℝ) * (C_s * x ^ (θ + η)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (C_log * x ^ η) * (C_s * x ^ (θ + η)) :=
            mul_le_mul_of_nonneg_right hcount_le (by positivity)
        _ = C_s * C_log * x ^ (θ + 2 * η) := by
            have hpow : x ^ η * x ^ (θ + η) = x ^ (θ + 2 * η) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
            rw [show (C_log * x ^ η) * (C_s * x ^ (θ + η)) =
                C_s * C_log * (x ^ η * x ^ (θ + η)) by ring, hpow]
        _ ≤ C_s * C_log * x ^ (θ + ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) (by positivity)
    have hsaw0 : |∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top,
        (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / (d : ℝ))| ≤
        C_s * C_log * x ^ (θ + ε) := by
      simpa using hsaw_bound 0 (by omega)
    have hsaw1 : |∑ d ∈ Finset.Ioc ⌊N⌋₊ D_top,
        (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + 1 : ℕ) : ℝ))| ≤
        C_s * C_log * x ^ (θ + ε) := hsaw_bound 1 le_rfl
    have hfirst : C_red * N * x ^ η ≤ C_red * x ^ (θ + ε) := by
      dsimp [N]
      rw [mul_assoc, ← Real.rpow_add hx_pos]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) hCred_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    dsimp [C]
    linarith

/-- Complex-valued form of Remark 1(a) (`main.tex`, lines 177--183). -/
theorem isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair_complex (k : ℕ)
    {κ lam ε : ℝ} (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    (fun x : ℝ ↦
      fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℂ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℂ)) * (x : ℂ))
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ (exponentPairTheta κ lam + ε)) := by
  have hreal := isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair k hpair hε
  rw [Asymptotics.isBigO_iff] at hreal ⊢
  obtain ⟨C, hC⟩ := hreal
  refine ⟨C, hC.mono fun x hx ↦ ?_⟩
  have hsum : fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℂ)) x =
      ((fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x : ℝ) : ℂ) := by
    rw [fractionalSum_def, fractionalSum_def, Complex.ofReal_sum]
    simp
  have hconst : fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℂ)) =
      ((fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) : ℝ) : ℂ) := by
    rw [fractionalConst_def, fractionalConst_def, Complex.ofReal_tsum]
    congr 1; ext n; push_cast; rfl
  rw [hsum, hconst, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]
  exact hx

end GeneralExponentPair

/-! ### 2. Theorem 1.1 and Comparison with Liu--Wu--Yang -/

section MainTheorem

/-- **Theorem 1.1 (`\label{th2}`, `main.tex`, lines 165--175)**: for every $k \in \mathbb{N}$
and every $\varepsilon > 0$,
$$S_{\tau_k}(x) = \sum_{n \le x} \tau_k(\lfloor x / n \rfloor) =
  \sum_{n = 1}^{\infty} \frac{\tau_k(n)}{n(n + 1)}\, x +
  O\!\left(x^{9/19 + \varepsilon}\right).$$ -/
theorem isBigO_fractionalSum_divisorCount_sub (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦
      fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) * x)
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ ((9 : ℝ) / 19 + ε)) := by
  have h :=
    isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair k
      CircleMethod.isFiniteJetExponentPair_half_half hε
  rwa [exponentPairTheta_half_half] at h

/-- **Complex-valued Theorem 1.1 (`\label{th2}`, `main.tex`, lines 165--175)**. -/
theorem isBigO_fractionalSum_divisorCount_sub_complex (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦
      fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℂ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℂ)) * (x : ℂ))
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ ((9 : ℝ) / 19 + ε)) := by
  have h :=
    isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair_complex k
      CircleMethod.isFiniteJetExponentPair_half_half hε
  rwa [exponentPairTheta_half_half] at h

/-- **Improvement over Liu--Wu--Yang (`main.tex`, lines 161--164)**: for every $k \ge 2$,
$9 / 19 \le (5k - 1) / (10k - 1)$, with equality at $k = 2$. -/
theorem nine_div_nineteen_le_lwy_exponent {k : ℕ} (hk : 2 ≤ k) :
    (9 : ℝ) / 19 ≤ (5 * (k : ℝ) - 1) / (10 * (k : ℝ) - 1) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Strict improvement over Liu--Wu--Yang for $k \ge 3$ (`main.tex`, lines 161--164)**:
$9 / 19 < (5k - 1) / (10k - 1)$ for all $k \ge 3$. -/
theorem nine_div_nineteen_lt_lwy_exponent {k : ℕ} (hk : 3 ≤ k) :
    (9 : ℝ) / 19 < (5 * (k : ℝ) - 1) / (10 * (k : ℝ) - 1) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

end MainTheorem

/-! ### 3. Remark 1(b) and Remark 1(c): Bourgain's $BA^5$ Pair and Exponent-Pair Conjecture -/

section Remarks

/-- The van der Corput $A$-process on exponent pairs:
$A(\kappa, \lambda) = (\kappa / (2\kappa + 2), (\kappa + \lambda + 1) / (2\kappa + 2))$. -/
noncomputable def vanDerCorputA (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (2 * p.1 + 2), (p.1 + p.2 + 1) / (2 * p.1 + 2))

/-- Definitional unfolding of `vanDerCorputA`. -/
@[simp]
theorem vanDerCorputA_apply (κ lam : ℝ) :
    vanDerCorputA (κ, lam) = (κ / (2 * κ + 2), (κ + lam + 1) / (2 * κ + 2)) := by rfl

/-- The van der Corput $B$-process on exponent pairs:
$B(\kappa, \lambda) = (\lambda - 1/2, \kappa + 1/2)$. -/
noncomputable def vanDerCorputB (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - 1 / 2, p.1 + 1 / 2)

/-- Definitional unfolding of `vanDerCorputB`. -/
@[simp]
theorem vanDerCorputB_apply (κ lam : ℝ) :
    vanDerCorputB (κ, lam) = (lam - 1 / 2, κ + 1 / 2) := by rfl

/-- **Remark 1(b) (`main.tex`, lines 184--186)**: exact van der Corput process computation
$$B A^5\!\left(\frac{13}{84}, \frac{55}{84}\right) = \left(\frac{1653}{3494},
  \frac{1760}{3494}\right).$$ -/
theorem vanDerCorputB_iterate_five_bourgain :
    vanDerCorputB (vanDerCorputA^[5] ((13 : ℝ) / 84, (55 : ℝ) / 84)) =
      ((1653 : ℝ) / 3494, (1760 : ℝ) / 3494) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    vanDerCorputA_apply, vanDerCorputB_apply, Prod.mk.injEq]
  norm_num

/-- **Remark 1(b)**: exact balanced exponent at Bourgain's $BA^5$ pair:
$\theta(1653/3494, 1760/3494) = 7774 / 16415 \approx 0.473591$. -/
theorem exponentPairTheta_bourgain_BA5 :
    exponentPairTheta ((1653 : ℝ) / 3494) ((1760 : ℝ) / 3494) = (7774 : ℝ) / 16415 := by
  rw [exponentPairTheta_def]; norm_num

/-- **Remark 1(b)**: Bourgain's $BA^5$ exponent strictly improves $9 / 19$:
$7774 / 16415 < 9 / 19$. -/
theorem bourgain_BA5_lt_nine_div_nineteen : (7774 : ℝ) / 16415 < (9 : ℝ) / 19 := by
  norm_num

private lemma vanDerCorputA_iterate_five_bourgain :
    vanDerCorputA^[5] ((13 : ℝ) / 84, (55 : ℝ) / 84) = ((13 : ℝ) / 3494, (3400 : ℝ) / 3494) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    vanDerCorputA_apply, Prod.mk.injEq]
  norm_num

private lemma continuousAt_vanDerCorputA {p : ℝ × ℝ} (hp : 2 * p.1 + 2 ≠ 0) :
    ContinuousAt vanDerCorputA p := by
  have hfun : vanDerCorputA = fun q : ℝ × ℝ ↦
      (q.1 / (2 * q.1 + 2), (q.1 + q.2 + 1) / (2 * q.1 + 2)) := rfl
  rw [hfun]
  fun_prop (disch := exact hp)

private lemma continuousAt_vanDerCorputA_iterate_five :
    ContinuousAt (vanDerCorputA^[5]) ((13 : ℝ) / 84, (55 : ℝ) / 84) := by
  have hc0 : ContinuousAt vanDerCorputA ((13 : ℝ) / 84, (55 : ℝ) / 84) :=
    continuousAt_vanDerCorputA (by norm_num)
  have hc1 : ContinuousAt vanDerCorputA (vanDerCorputA ((13 : ℝ) / 84, (55 : ℝ) / 84)) :=
    continuousAt_vanDerCorputA (by simp only [vanDerCorputA_apply]; norm_num)
  have hc2 : ContinuousAt vanDerCorputA (vanDerCorputA^[2] ((13 : ℝ) / 84, (55 : ℝ) / 84)) :=
    continuousAt_vanDerCorputA (by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, vanDerCorputA_apply]
      norm_num)
  have hc3 : ContinuousAt vanDerCorputA (vanDerCorputA^[3] ((13 : ℝ) / 84, (55 : ℝ) / 84)) :=
    continuousAt_vanDerCorputA (by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, vanDerCorputA_apply]
      norm_num)
  have hc4 : ContinuousAt vanDerCorputA (vanDerCorputA^[4] ((13 : ℝ) / 84, (55 : ℝ) / 84)) :=
    continuousAt_vanDerCorputA (by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, vanDerCorputA_apply]
      norm_num)
  have h2 : ContinuousAt (vanDerCorputA^[2]) ((13 : ℝ) / 84, (55 : ℝ) / 84) :=
    ContinuousAt.comp (f := vanDerCorputA) hc1 hc0
  have h3 : ContinuousAt (vanDerCorputA^[3]) ((13 : ℝ) / 84, (55 : ℝ) / 84) :=
    ContinuousAt.comp (f := vanDerCorputA^[2]) hc2 h2
  have h4 : ContinuousAt (vanDerCorputA^[4]) ((13 : ℝ) / 84, (55 : ℝ) / 84) :=
    ContinuousAt.comp (f := vanDerCorputA^[3]) hc3 h3
  exact ContinuousAt.comp (f := vanDerCorputA^[4]) hc4 h4

private lemma continuousAt_vanDerCorputB_comp_iterate_five :
    ContinuousAt (vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84, (55 : ℝ) / 84) := by
  have hb : ContinuousAt vanDerCorputB (vanDerCorputA^[5] ((13 : ℝ) / 84, (55 : ℝ) / 84)) := by
    have hfun : vanDerCorputB = fun q : ℝ × ℝ ↦ (q.2 - 1 / 2, q.1 + 1 / 2) := rfl
    rw [hfun]
    fun_prop
  exact hb.comp continuousAt_vanDerCorputA_iterate_five

private lemma isFiniteJetExponentPair_vanDerCorputA_iterate {n : ℕ} {p : ℝ × ℝ}
    (hpair : CircleMethod.IsFiniteJetExponentPair p.1 p.2) :
    CircleMethod.IsFiniteJetExponentPair (vanDerCorputA^[n] p).1 (vanDerCorputA^[n] p).2 := by
  induction n with
  | zero => exact hpair
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.aProcess

/-- **Remark 1(b) van der Corput $BA^5$ pair (`main.tex`, lines 184--187)**: from Bourgain's
(2017, Theorem 6) exponent pair and the proved van der Corput $BA^5$ process,
$(1653/3494 + \delta', 1760/3494 + \delta')$ is a finite-jet exponent pair for every
$\delta' \in (0, 47/1747]$. -/
theorem isFiniteJetExponentPair_bourgain_BA5 {δ' : ℝ}
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ (47 : ℝ) / 1747) :
    CircleMethod.IsFiniteJetExponentPair ((1653 : ℝ) / 3494 + δ') ((1760 : ℝ) / 3494 + δ') := by
  have hshift : ContinuousAt (fun δ : ℝ ↦ ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)) 0 := by
    fun_prop
  have ha5_cont :
      ContinuousAt (fun δ : ℝ ↦ (vanDerCorputA^[5] ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2) 0 :=
    (continuousAt_vanDerCorputA_iterate_five.comp_of_eq hshift (by norm_num)).snd
  have hba5_cont :
      ContinuousAt
        (fun δ : ℝ ↦
          (vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)) 0 :=
    continuousAt_vanDerCorputB_comp_iterate_five.comp_of_eq hshift (by norm_num)
  have h_lam_tend :
      Filter.Tendsto
        (fun δ : ℝ ↦ (vanDerCorputA^[5] ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2)
        (nhds 0) (nhds ((3400 : ℝ) / 3494)) := by
    have ht := ha5_cont.tendsto
    simp only [add_zero, vanDerCorputA_iterate_five_bourgain] at ht
    exact ht
  have h_ba5_1_tend :
      Filter.Tendsto
        (fun δ : ℝ ↦
          ((vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).1)
        (nhds 0) (nhds ((1653 : ℝ) / 3494)) := by
    have ht := hba5_cont.fst.tendsto
    simp only [Function.comp_apply, add_zero, vanDerCorputB_iterate_five_bourgain] at ht
    exact ht
  have h_ba5_2_tend :
      Filter.Tendsto
        (fun δ : ℝ ↦
          ((vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2)
        (nhds 0) (nhds ((1760 : ℝ) / 3494)) := by
    have ht := hba5_cont.snd.tendsto
    simp only [Function.comp_apply, add_zero, vanDerCorputB_iterate_five_bourgain] at ht
    exact ht
  have hev1 :
      ∀ᶠ δ : ℝ in nhds 0,
        (1 : ℝ) / 2 < (vanDerCorputA^[5] ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2 :=
    h_lam_tend.eventually (Ioi_mem_nhds (by norm_num))
  have hev2 :
      ∀ᶠ δ : ℝ in nhds 0,
        ((vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).1 <
          (1653 : ℝ) / 3494 + δ' :=
    h_ba5_1_tend.eventually (Iio_mem_nhds (by linarith))
  have hev3 :
      ∀ᶠ δ : ℝ in nhds 0,
        ((vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2 <
          (1760 : ℝ) / 3494 + δ' :=
    h_ba5_2_tend.eventually (Iio_mem_nhds (by linarith))
  rcases Metric.mem_nhds_iff.mp (hev1.and (hev2.and hev3)) with ⟨r, hr0, hr⟩
  set δ : ℝ := min (r / 2) ((29 : ℝ) / 84)
  have hδ_pos : 0 < δ := lt_min (half_pos hr0) (by norm_num)
  have hδ_le : δ ≤ (29 : ℝ) / 84 := min_le_right _ _
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr0)
  obtain ⟨hlam, hκ_lt, hlam_lt⟩ := hr hδ_ball
  have hpair_a5 : CircleMethod.IsFiniteJetExponentPair
      (vanDerCorputA^[5] ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).1
      (vanDerCorputA^[5] ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2 :=
    isFiniteJetExponentPair_vanDerCorputA_iterate
      (CircleMethod.isGKExponentPair_bourgain hδ_pos hδ_le).isFiniteJetExponentPair
  have hpair_ba5 : CircleMethod.IsFiniteJetExponentPair
      ((vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).1
      ((vanDerCorputB ∘ vanDerCorputA^[5]) ((13 : ℝ) / 84 + δ, (55 : ℝ) / 84 + δ)).2 :=
    hpair_a5.bProcess (Or.inl hlam)
  exact hpair_ba5.mono hκ_lt.le (by linarith) hlam_lt.le (by linarith)

/-- **Remark 1(b) (`main.tex`, lines 184--187)**: deriving the $O(x^{7774/16415 + \varepsilon})$
asymptotic via the $BA^5$ reduction from Bourgain's (2017) Theorem 6 exponent pair
(`CircleMethod.isGKExponentPair_bourgain`):
$$S_{\tau_k}(x) = C_{\tau_k} x + O\!\left(x^{7774/16415 + \varepsilon}\right)$$
for every $k \in \mathbb{N}$ and $\varepsilon > 0$. -/
theorem isBigO_fractionalSum_divisorCount_sub_of_bourgain_BA5 (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦
      fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) * x)
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ ((7774 : ℝ) / 16415 + ε)) := by
  set δ' : ℝ := min (ε / 2) ((47 : ℝ) / 1747)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hε) (by norm_num)
  have hδ'_le_bound : δ' ≤ (47 : ℝ) / 1747 := min_le_right _ _
  have hδ'_le_eps : δ' ≤ ε / 2 := min_le_left _ _
  have hpair := isFiniteJetExponentPair_bourgain_BA5 hδ'_pos hδ'_le_bound
  have hbase := isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair k hpair
    (half_pos hε)
  have hexp_le :
      exponentPairTheta ((1653 : ℝ) / 3494 + δ') ((1760 : ℝ) / 3494 + δ') + ε / 2 ≤
        (7774 : ℝ) / 16415 + ε := by
    have h1 := exponentPairTheta_add_le (by norm_num : (0 : ℝ) ≤ 1653 / 3494)
      (by norm_num : (0 : ℝ) ≤ 1760 / 3494) hδ'_pos.le
    rw [exponentPairTheta_bourgain_BA5] at h1
    linarith
  refine hbase.trans (Asymptotics.isBigO_iff.mpr
    ⟨1, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hx hexp_le

/-- **Remark 1(c) (`main.tex`, lines 188--194)**: assuming the finite-jet exponent-pair
conjecture (`CircleMethod.FiniteJetExponentPairConjecture`), for every $k \in \mathbb{N}$
and every $\varepsilon > 0$,
$$S_{\tau_k}(x) = \sum_{n \le x} \tau_k(\lfloor x / n \rfloor) =
  \sum_{n = 1}^{\infty} \frac{\tau_k(n)}{n(n + 1)}\, x +
  O\!\left(x^{7/15 + \varepsilon}\right).$$ -/
theorem isBigO_fractionalSum_divisorCount_sub_of_conjecture (k : ℕ)
    (hconj : CircleMethod.FiniteJetExponentPairConjecture) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ ↦
      fractionalSum (fun n : ℕ ↦ (divisorCount k n : ℝ)) x -
        fractionalConst (fun n : ℕ ↦ (divisorCount k n : ℝ)) * x)
      =O[Filter.atTop]
    (fun x : ℝ ↦ x ^ ((7 : ℝ) / 15 + ε)) := by
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hpair := (CircleMethod.finiteJetExponentPairConjecture_iff.mp hconj) δ hδ_pos hδ_le_half
  have hbase := isBigO_fractionalSum_divisorCount_sub_of_isFiniteJetExponentPair k hpair
    (half_pos hε)
  have hexp_le : exponentPairTheta δ (1 / 2 + δ) + ε / 2 ≤ (7 : ℝ) / 15 + ε := by
    have h1 := exponentPairTheta_add_le (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ_pos.le
    rw [zero_add, exponentPairTheta_zero_half] at h1
    linarith
  refine hbase.trans (Asymptotics.isBigO_iff.mpr
    ⟨1, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hx hexp_le

end Remarks

end Papers.arxiv_2207_00923
