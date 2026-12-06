module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v1),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumberTheory.Analytic.ErdosTuran
public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.Analytic.PrimeExpSum
import PaperLib.NumberTheory.Analytic.VaalerApproximation
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Shifted Beatty von Mangoldt Exponential Sums and Vaaler Sawtooth Bounds

This module proves the finite-type irrational exponential-sum and periodic Bernoulli bounds
underlying the shifted Beatty von Mangoldt asymptotic in Section 5 of Yong-Gao Chen and Yuchen
Ding, *Quantitative results of the Romanov type representation functions* (`arXiv:2204.12287`),
inside `Papers.arxiv_2204_12287.Beatty`:

- `Beatty.norm_sum_Ico_modEq_vonMangoldt_stdExp_le`: uniform Vinogradov/Dirichlet exponential-sum
  estimate for $\sum_{m \equiv a_1 \pmod{q_1}} \Lambda(q_2 m + a_2) e(k m / \beta)$ when
  $0 < \beta$ has finite irrationality type $t \ge 1$ and $1 \le q_1, q_2 \le N^{\kappa_1}$,
  $1 \le |k| \le N^{2 \kappa_1}$ with $\kappa_1 = 1 / (30 (t + 1))$.
- `Beatty.abs_sum_Ico_modEq_vonMangoldt_mul_periodicBernoulli_le`: Vaaler trigonometric
  approximation estimate for
  $\sum_{m \equiv a_1 \pmod{q_1}} \Lambda(q_2 m + a_2) \tilde{B}_1(m / \beta + c)$,
  deduced unconditionally under standard Lean axioms via `CircleMethod.vaalerSawtooth` and
  `CircleMethod.vaalerError`.

## Main declarations

- `Beatty.norm_sum_Ico_modEq_vonMangoldt_stdExp_le`: exponential-sum bound for von Mangoldt along
  linear forms in residue classes with irrational slope.
- `Beatty.abs_sum_Ico_modEq_vonMangoldt_mul_periodicBernoulli_le`: sawtooth discrepancy sum bound
  for von Mangoldt along linear forms in residue classes.

## Source correspondence

- `main.tex`, Section 5 (proof ingredient for Lemma `\ref{le5-2}`,
  Lemma `\ref{le5-3}`, and Theorem `\ref{th5}`, lines 1046–1069):
  `Beatty.norm_sum_Ico_modEq_vonMangoldt_stdExp_le`,
  `Beatty.abs_sum_Ico_modEq_vonMangoldt_mul_periodicBernoulli_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287

namespace Beatty

open scoped ArithmeticFunction

/-! ### 1. Harmonic, Finite-Type Irrationality, and Log-Power Helpers -/

private lemma sum_Icc_one_div_le_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => simp
  | succ t ih =>
    have hins : Finset.Icc 1 (1 + (t + 1)) = insert (1 + t + 1) (Finset.Icc 1 (1 + t)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    set u : ℕ := 1 + t
    have hu_pos : (0 : ℝ) < u := by positivity
    have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((u + 1 : ℕ) : ℝ) ≤ Real.log ((u + 1 : ℕ) : ℝ) - Real.log u := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hu1_pos)
      rw [Real.log_div hu_pos.ne' hu1_pos.ne'] at hlog
      have hsub : (u : ℝ) / ((u + 1 : ℕ) : ℝ) - 1 = -(1 / ((u + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hu1_pos.ne']; ring
      linarith
    have ih' := ih (by omega)
    rw [show 1 + (t + 1) = u + 1 by omega]
    linarith

private lemma sum_Icc_one_div_le (R : ℕ) :
    ∑ k ∈ Finset.Icc 1 R, (1 / (k : ℝ)) ≤ 1 + Real.log (max (R : ℝ) 1) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
  rw [max_eq_left (Nat.one_le_cast.mpr hR1)]
  exact sum_Icc_one_div_le_of_one_le hR1

private lemma exists_irrationalType_lower_bound {β t : ℝ} (hβ : Real.IsIrrationalOfType β t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c / (q : ℝ) ^ (t + 3 / 2) ≤ |β - (p : ℝ) / q| := by
  have hirr := hβ.irrational
  have ht1 : 1 ≤ t := hβ.one_le
  obtain ⟨Q₀, hQ₀_pos, hQ₀⟩ := hβ.hasIrrationalityExponentBound (1 / 2) (by norm_num)
  let S : Finset ℕ := Finset.Ico 1 ⌈Q₀⌉₊
  let M : ℝ := ∑ q ∈ S, (Real.distInt ((q : ℝ) * β))⁻¹
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Real.distInt_nonneg _)
  let c : ℝ := min 1 (1 / (1 + M))
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨c, hc_pos, min_le_left _ _, fun p q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  rcases le_or_gt Q₀ (q : ℝ) with hbig | hsmall
  · have hne : (p : ℝ) / ((q : ℤ) : ℝ) ≠ β := by
      have := hirr.ne_rat ((p : ℚ) / (q : ℚ))
      push_cast at this ⊢
      exact this.symm
    have hlow := hQ₀ p (q : ℤ) hbig hne
    rw [Int.cast_natCast, show -(t + 1) - 1 / 2 = -(t + 3 / 2) by ring,
      Real.rpow_neg hq_pos.le, ← one_div] at hlow
    have hle : c / (q : ℝ) ^ (t + 3 / 2) ≤ 1 / (q : ℝ) ^ (t + 3 / 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    exact hle.trans hlow.le
  · have hq_mem : q ∈ S := Finset.mem_Ico.mpr ⟨hq, Nat.lt_ceil.mpr hsmall⟩
    have hdist_pos : 0 < Real.distInt ((q : ℝ) * β) := by
      refine lt_of_le_of_ne (Real.distInt_nonneg _) fun h0 ↦ ?_
      obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0.symm
      exact hirr.ne_rat ((m : ℚ) / (q : ℚ))
        (by push_cast; exact (eq_div_iff hq_pos.ne').mpr (by rw [mul_comm]; exact hm))
    have hterm_le : (Real.distInt ((q : ℝ) * β))⁻¹ ≤ M :=
      Finset.single_le_sum (f := fun x : ℕ ↦ (Real.distInt ((x : ℝ) * β))⁻¹)
        (fun x _ ↦ inv_nonneg.mpr (Real.distInt_nonneg ((x : ℝ) * β))) hq_mem
    have hc_le_dist : c ≤ Real.distInt ((q : ℝ) * β) := by
      refine (min_le_right _ _).trans ?_
      rw [one_div]
      simpa using inv_anti₀ (inv_pos.mpr hdist_pos)
        (by linarith : (Real.distInt ((q : ℝ) * β))⁻¹ ≤ 1 + M)
    have hdist_abs : Real.distInt ((q : ℝ) * β) ≤ (q : ℝ) * |β - (p : ℝ) / q| := by
      calc Real.distInt ((q : ℝ) * β)
          ≤ |(q : ℝ) * β - (p : ℝ)| := Real.distInt_le_abs_sub_int _ p
        _ = |(q : ℝ) * (β - (p : ℝ) / q)| := by congr 1; field_simp [hq_pos.ne']
        _ = (q : ℝ) * |β - (p : ℝ) / q| := by rw [abs_mul, abs_of_pos hq_pos]
    have hq_le_pow : (q : ℝ) ≤ (q : ℝ) ^ (t + 3 / 2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [ht1] : (1 : ℝ) ≤ t + 3 / 2)
    calc c / (q : ℝ) ^ (t + 3 / 2)
        ≤ c / (q : ℝ) := div_le_div_of_nonneg_left hc_pos.le hq_pos hq_le_pow
      _ ≤ Real.distInt ((q : ℝ) * β) / (q : ℝ) := div_le_div_of_nonneg_right hc_le_dist hq_pos.le
      _ ≤ ((q : ℝ) * |β - (p : ℝ) / q|) / (q : ℝ) := div_le_div_of_nonneg_right hdist_abs hq_pos.le
      _ = |β - (p : ℝ) / q| := by field_simp [hq_pos.ne']

private lemma one_add_log_le_rpow {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [Real.log_rpow hx_pos δ] at h1
    have h2 : δ * Real.log x ≤ x ^ δ := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀' hδ]
    exact h2
  have h1_le : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  linarith

private lemma one_add_log_pow_five_le {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    (1 + Real.log x) ^ 5 ≤ (1 + 5 / δ) ^ 5 * x ^ δ := by
  have h1 := one_add_log_le_rpow hx (show 0 < δ / 5 by positivity)
  have hlog_nn : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  have hpow := pow_le_pow_left₀ hlog_nn h1 5
  rw [mul_pow, ← Real.rpow_natCast (x ^ (δ / 5)) 5, ← Real.rpow_mul (zero_le_one.trans hx),
    show 1 / (δ / 5) = 5 / δ by ring, show (δ / 5) * ((5 : ℕ) : ℝ) = δ by norm_num] at hpow
  exact hpow

/-! ### 2. Congruence Reindexing and Vinogradov Exponential Sum Bound -/

private lemma sum_Ico_modEq_eq_sum_Icc_modEq {M₀ M₁ q₁ q₂ a₂ : ℕ} {a₁ : ℤ}
    (hq₂ : 1 ≤ q₂) (hM₀₁ : M₀ < M₁) (f : ℕ → ℂ) :
    ∑ m ∈ (Finset.Ico M₀ M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]), f (q₂ * m + a₂) =
      ∑ n ∈ (Finset.Icc (q₂ * M₀ + a₂) (q₂ * (M₁ - 1) + a₂)).filter
          (fun n : ℕ ↦ (n : ℤ) ≡ (q₂ : ℤ) * a₁ + (a₂ : ℤ) [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]),
        f n := by
  refine Finset.sum_nbij (fun m ↦ q₂ * m + a₂) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    obtain ⟨hm_Ico, hm_mod⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_Ico] at hm_Ico
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by
      have : m ≤ M₁ - 1 := by omega
      nlinarith⟩, ?_⟩
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hm_mod
    refine Int.modEq_iff_dvd.mpr ⟨c, ?_⟩
    push_cast
    linear_combination (q₂ : ℤ) * hc
  · intro m₁ _ m₂ _ h
    dsimp only at h
    exact mul_left_cancel₀ (by omega : q₂ ≠ 0) (by omega)
  · intro n hn
    obtain ⟨hn_Icc, hn_mod⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Icc] at hn_Icc
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hn_mod
    have hdvd : (q₂ : ℤ) ∣ ((q₂ : ℤ) * a₁ + (a₂ : ℤ) - (n : ℤ)) := by
      refine ⟨(q₁ : ℤ) * c, ?_⟩
      push_cast at hc
      linear_combination hc
    have hdvd_nat : q₂ ∣ n - a₂ := by
      have h1 : (q₂ : ℤ) ∣ ((n : ℤ) - (a₂ : ℤ)) := by
        obtain ⟨d, hd⟩ := hdvd
        exact ⟨a₁ - d, by linarith⟩
      rw [← Int.natCast_dvd_natCast]
      have ha₂_le : a₂ ≤ n := by nlinarith
      rwa [Int.ofNat_sub ha₂_le]
    obtain ⟨m, hm⟩ := hdvd_nat
    have hqm : q₂ * m + a₂ = n := by
      have ha₂_le : a₂ ≤ n := by nlinarith
      omega
    have hm_Ico : m ∈ Finset.Ico M₀ M₁ := by
      rw [Finset.mem_Ico]
      have hlo : q₂ * M₀ ≤ q₂ * m := by omega
      have hhi : q₂ * m ≤ q₂ * (M₁ - 1) := by omega
      have h1 : M₀ ≤ m := Nat.le_of_mul_le_mul_left hlo (by omega)
      have h2 : m ≤ M₁ - 1 := Nat.le_of_mul_le_mul_left hhi (by omega)
      omega
    have hm_mod : (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨c, ?_⟩
      have hq₂_ne : (q₂ : ℤ) ≠ 0 := by exact_mod_cast (by omega : q₂ ≠ 0)
      apply mul_left_cancel₀ hq₂_ne
      push_cast at hc ⊢
      have hqmZ : (q₂ : ℤ) * (m : ℤ) + (a₂ : ℤ) = (n : ℤ) := by exact_mod_cast hqm
      linarith
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm_Ico, hm_mod⟩), hqm⟩

private lemma norm_primeExpSum_le_of_irrationalType {β t c_β : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) (hc_β : 0 < c_β)
    (hlow_β : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c_β / (q : ℝ) ^ (t + 3 / 2) ≤ |β - (p : ℝ) / q|)
    {N : ℝ} {q₁ q₂ j B : ℕ} {k : ℤ}
    (hN : max 2 (β ^ 2 + 1) ≤ N) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq₁_le : (q₁ : ℝ) ≤ N ^ (1 / (30 * (t + 1))))
    (hq₂_le : (q₂ : ℝ) ≤ N ^ (1 / (30 * (t + 1))))
    (hk0 : k ≠ 0) (hk_le : |(k : ℝ)| ≤ N ^ (2 * (1 / (30 * (t + 1)))))
    (hB_le : (B : ℝ) ≤ (2 * β + 2) * N ^ (1 + 1 / (30 * (t + 1))))
    (hlogB_le : 1 + Real.log (B : ℝ) ≤ 2 * (1 + Real.log (2 * β + 2)) * (1 + Real.log N)) :
    ‖CircleMethod.primeExpSum (B : ℝ) ((k : ℝ) / (β * q₂) + (j : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ≤
      75 * (2 * (1 + Real.log (2 * β + 2))) ^ 4 *
        ((2 * β + 2) * (c_β / (β * (1 + 1 / β) ^ (t + 1 / 2))) ^ (-(1 / (2 * t + 1))) +
          (2 * β + 2) ^ (4 / 5 : ℝ) + (2 * β + 2) ^ (1 / 2 : ℝ)) *
        (1 + Real.log N) ^ 4 * N ^ (1 - 3 * (1 / (30 * (t + 1)))) := by
  let κ₁ : ℝ := 1 / (30 * (t + 1))
  let K_B : ℝ := 2 * β + 2
  let C_d : ℝ := c_β / (β * (1 + 1 / β) ^ (t + 1 / 2))
  let u : ℝ := 1 / (2 * t + 1)
  have ht1 : 1 ≤ t := ht.one_le
  have hκ_pos : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ_le : κ₁ ≤ 1 / 60 := by
    dsimp [κ₁]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hK_B_gt2 : 2 < K_B := by dsimp [K_B]; linarith
  have hlogK_pos : 0 < Real.log K_B := Real.log_pos (by linarith)
  have hC_d_pos : 0 < C_d := by dsimp [C_d]; positivity
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_gt_β2 : β ^ 2 < N := by linarith [(le_max_right 2 (β ^ 2 + 1)).trans hN]
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁
  have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
  set α : ℝ := (k : ℝ) / (β * q₂) + (j : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)
  rcases lt_or_ge B 2 with hB_lt2 | hB_ge2
  · have hzero : CircleMethod.primeExpSum (B : ℝ) α = 0 := by
      rw [CircleMethod.primeExpSum_def, Nat.floor_natCast]
      rcases eq_or_ne B 0 with h0 | h1
      · simp [h0]
      · have heq : B = 1 := by omega
        simp [heq]
    rw [hzero, norm_zero]
    change 0 ≤ 75 * (2 * (1 + Real.log K_B)) ^ 4 *
      (K_B * C_d ^ (-u) + K_B ^ (4 / 5 : ℝ) + K_B ^ (1 / 2 : ℝ)) *
      (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)
    positivity
  have hB_ge2_R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge2
  set D : ℕ := ⌊N ^ (2 / 3 : ℝ)⌋₊
  have hN23_ge1 : 1 ≤ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hD_pos : 0 < D := Nat.floor_pos.mpr hN23_ge1
  obtain ⟨rat, hrat_approx, hrat_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hD_pos
  set a : ℤ := rat.num
  set d : ℕ := rat.den
  have hd1 : 1 ≤ d := rat.den_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd_le_N23 : (d : ℝ) ≤ N ^ (2 / 3 : ℝ) :=
    (Nat.cast_le.mpr hrat_den).trans (Nat.floor_le (by positivity))
  have hN23_lt_D1 : N ^ (2 / 3 : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  have happrox_N23 : |α - (a : ℝ) / d| ≤ 1 / (N ^ (2 / 3 : ℝ) * (d : ℝ)) := by
    rw [← Rat.cast_def]
    refine hrat_approx.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_right hN23_lt_D1.le hd_pos.le
  have happrox_sq : |α - (a : ℝ) / d| ≤ 1 / (d : ℝ) ^ 2 := by
    refine happrox_N23.trans (one_div_le_one_div_of_le (sq_pos_of_pos hd_pos) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hd_le_N23 hd_pos.le
  have hcop : IsCoprime a (d : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_natCast] using rat.reduced
  have hd_mul_approx : |(d : ℝ) * α - (a : ℝ)| ≤ 1 / N ^ (2 / 3 : ℝ) := by
    have heq : (d : ℝ) * α - (a : ℝ) = (d : ℝ) * (α - (a : ℝ) / d) := by field_simp [hd_pos.ne']
    rw [heq, abs_mul, abs_of_pos hd_pos]
    calc (d : ℝ) * |α - (a : ℝ) / d|
        ≤ (d : ℝ) * (1 / (N ^ (2 / 3 : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left happrox_N23 hd_pos.le
      _ = 1 / N ^ (2 / 3 : ℝ) := by field_simp [hd_pos.ne']
  set b₀ : ℤ := (d : ℤ) * k * (q₁ : ℤ)
  set m₀ : ℤ := a * (q₁ : ℤ) * (q₂ : ℤ) - (d : ℤ) * (j : ℤ)
  have hb₀_ne : b₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : d ≠ 0)) hk0)
      (by exact_mod_cast (by omega : q₁ ≠ 0))
  have hq₁₂_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ N ^ (2 * κ₁) := by
    calc (q₁ : ℝ) * (q₂ : ℝ) ≤ N ^ κ₁ * N ^ κ₁ :=
          mul_le_mul hq₁_le hq₂_le (by positivity) (by positivity)
      _ = N ^ (2 * κ₁) := by rw [← Real.rpow_add hN_pos, two_mul]
  have hlin_id : (m₀ : ℝ) * β - (b₀ : ℝ) = (β * (q₁ : ℝ) * (q₂ : ℝ)) * ((a : ℝ) - (d : ℝ) * α) := by
    dsimp [m₀, b₀, α]
    push_cast
    field_simp [hβ.ne', hq₁_pos.ne', hq₂_pos.ne']
    ring
  have hlin_bd : |(m₀ : ℝ) * β - (b₀ : ℝ)| ≤ β * N ^ (2 * κ₁) / N ^ (2 / 3 : ℝ) := by
    rw [hlin_id, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    calc β * (q₁ : ℝ) * (q₂ : ℝ) * |(d : ℝ) * α - (a : ℝ)|
        ≤ (β * N ^ (2 * κ₁)) * (1 / N ^ (2 / 3 : ℝ)) := by
          refine mul_le_mul ?_ hd_mul_approx (abs_nonneg _) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hq₁₂_le hβ.le
      _ = β * N ^ (2 * κ₁) / N ^ (2 / 3 : ℝ) := by ring
  have hm₀_ne : m₀ ≠ 0 := by
    intro hm₀0
    have hb1 : (1 : ℝ) ≤ |(b₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hb₀_ne
    have hbd1 : |(b₀ : ℝ)| ≤ β * N ^ (2 * κ₁) / N ^ (2 / 3 : ℝ) := by simpa [hm₀0] using hlin_bd
    have hN_half_le : N ^ (1 / 2 : ℝ) ≤ N ^ (2 / 3 - 2 * κ₁) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hlt1 : β * N ^ (2 * κ₁) / N ^ (2 / 3 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      have h1 : β < N ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.lt_sqrt_of_sq_lt hN_gt_β2
      calc β * N ^ (2 * κ₁) < N ^ (1 / 2 : ℝ) * N ^ (2 * κ₁) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ N ^ (2 / 3 - 2 * κ₁) * N ^ (2 * κ₁) :=
            mul_le_mul_of_nonneg_right hN_half_le (by positivity)
        _ = N ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hN_pos]; ring_nf
    linarith
  have hm₀_id : (m₀ : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * ((a : ℝ) - (d : ℝ) * α) +
      (d : ℝ) * (k : ℝ) * (q₁ : ℝ) / β := by
    dsimp [m₀, α]
    push_cast
    field_simp [hβ.ne', hq₁_pos.ne', hq₂_pos.ne']
    ring
  have hm₀_abs_le : |(m₀ : ℝ)| ≤ (1 + 1 / β) * (d : ℝ) * N ^ (3 * κ₁) := by
    have hq₁₂_div : (q₁ : ℝ) * (q₂ : ℝ) * |(a : ℝ) - (d : ℝ) * α| ≤ 1 := by
      rw [abs_sub_comm]
      have h2 : N ^ (2 * κ₁) ≤ N ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc (q₁ : ℝ) * (q₂ : ℝ) * |(d : ℝ) * α - (a : ℝ)|
          ≤ N ^ (2 / 3 : ℝ) * (1 / N ^ (2 / 3 : ℝ)) :=
            mul_le_mul (hq₁₂_le.trans h2) hd_mul_approx (abs_nonneg _) (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hdkq : |(d : ℝ) * (k : ℝ) * (q₁ : ℝ) / β| ≤ (1 / β) * (d : ℝ) * N ^ (3 * κ₁) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos hq₁_pos, abs_of_pos hβ]
      have hk_q₁ : |(k : ℝ)| * (q₁ : ℝ) ≤ N ^ (3 * κ₁) := by
        calc |(k : ℝ)| * (q₁ : ℝ) ≤ N ^ (2 * κ₁) * N ^ κ₁ :=
              mul_le_mul hk_le hq₁_le (by positivity) (by positivity)
          _ = N ^ (3 * κ₁) := by rw [← Real.rpow_add hN_pos]; ring_nf
      calc (d : ℝ) * |(k : ℝ)| * (q₁ : ℝ) / β
          = (1 / β) * (d : ℝ) * (|(k : ℝ)| * (q₁ : ℝ)) := by ring
        _ ≤ (1 / β) * (d : ℝ) * N ^ (3 * κ₁) := by gcongr
    have h1_le_dkq : (1 : ℝ) ≤ (d : ℝ) * N ^ (3 * κ₁) := by
      have hd1R : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
      have hN3 : (1 : ℝ) ≤ N ^ (3 * κ₁) := Real.one_le_rpow hN1 (by positivity)
      nlinarith
    calc |(m₀ : ℝ)|
        = |(q₁ : ℝ) * (q₂ : ℝ) * ((a : ℝ) - (d : ℝ) * α) +
            (d : ℝ) * (k : ℝ) * (q₁ : ℝ) / β| := by rw [hm₀_id]
      _ ≤ |(q₁ : ℝ) * (q₂ : ℝ) * ((a : ℝ) - (d : ℝ) * α)| +
            |(d : ℝ) * (k : ℝ) * (q₁ : ℝ) / β| := abs_add_le _ _
      _ = (q₁ : ℝ) * (q₂ : ℝ) * |(a : ℝ) - (d : ℝ) * α| +
            |(d : ℝ) * (k : ℝ) * (q₁ : ℝ) / β| := by
          rw [abs_mul, abs_mul, abs_of_pos hq₁_pos, abs_of_pos hq₂_pos]
      _ ≤ 1 + (1 / β) * (d : ℝ) * N ^ (3 * κ₁) := add_le_add hq₁₂_div hdkq
      _ ≤ (d : ℝ) * N ^ (3 * κ₁) + (1 / β) * (d : ℝ) * N ^ (3 * κ₁) :=
          add_le_add h1_le_dkq le_rfl
      _ = (1 + 1 / β) * (d : ℝ) * N ^ (3 * κ₁) := by ring
  set q_m : ℕ := m₀.natAbs
  have hqm_pos : 1 ≤ q_m := Int.natAbs_pos.mpr hm₀_ne
  have hqm_cast : (q_m : ℝ) = |(m₀ : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  set p_m : ℤ := if 0 ≤ m₀ then b₀ else -b₀
  have hdiv_eq : (p_m : ℝ) / (q_m : ℝ) = (b₀ : ℝ) / (m₀ : ℝ) := by
    by_cases hm_nn : 0 ≤ m₀
    · have hqm_eq : (q_m : ℝ) = (m₀ : ℝ) := by
        rw [hqm_cast, abs_of_nonneg (by exact_mod_cast hm_nn)]
      simp [p_m, hm_nn, hqm_eq]
    · have hm_neg : m₀ < 0 := not_le.mp hm_nn
      have hqm_eq : (q_m : ℝ) = -(m₀ : ℝ) := by
        rw [hqm_cast, abs_of_neg (by exact_mod_cast hm_neg)]
      simp [p_m, hm_nn, hqm_eq, div_neg, neg_div]
  have hirr_low := hlow_β p_m q_m hqm_pos
  rw [hdiv_eq] at hirr_low
  have hm₀_posR : (0 : ℝ) < (q_m : ℝ) := Nat.cast_pos.mpr hqm_pos
  have hrat_up : |β - (b₀ : ℝ) / (m₀ : ℝ)| ≤ β * N ^ (2 * κ₁) / ((q_m : ℝ) * N ^ (2 / 3 : ℝ)) := by
    have heq : |β - (b₀ : ℝ) / (m₀ : ℝ)| = |(m₀ : ℝ) * β - (b₀ : ℝ)| / (q_m : ℝ) := by
      rw [hqm_cast, ← abs_div]
      congr 1
      have hm₀R_ne : (m₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₀_ne
      field_simp [hm₀R_ne]
    rw [heq]
    refine (div_le_div_of_nonneg_right hlin_bd hm₀_posR.le).trans_eq ?_
    ring
  have hc_comb : c_β ≤ β * N ^ (2 * κ₁ - 2 / 3) * (q_m : ℝ) ^ (t + 1 / 2) := by
    have hle := hirr_low.trans hrat_up
    have hqpow : (q_m : ℝ) ^ (t + 3 / 2) = (q_m : ℝ) * (q_m : ℝ) ^ (t + 1 / 2) := by
      rw [show t + 3 / 2 = (t + 1 / 2) + 1 by ring, Real.rpow_add_one hm₀_posR.ne', mul_comm]
    have h1 := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (q_m : ℝ) ^ (t + 3 / 2))
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    refine h1.trans_eq ?_
    rw [hqpow, Real.rpow_sub hN_pos]
    field_simp [hm₀_posR.ne', (by positivity : N ^ (2 / 3 : ℝ) ≠ 0)]
  have hqm_pow_le : (q_m : ℝ) ^ (t + 1 / 2) ≤
      (1 + 1 / β) ^ (t + 1 / 2) * (d : ℝ) ^ (t + 1 / 2) * N ^ (3 * κ₁ * (t + 1 / 2)) := by
    have hbase := hqm_cast ▸ hm₀_abs_le
    have hpow := Real.rpow_le_rpow hm₀_posR.le hbase (by positivity : 0 ≤ t + 1 / 2)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le]
  have hC_d_low : C_d * N ^ (8 * κ₁ * (t + 1 / 2)) ≤ (d : ℝ) ^ (t + 1 / 2) := by
    set e_N : ℝ := 2 / 3 - (2 * κ₁ + 3 * κ₁ * (t + 1 / 2))
    have he_ge : 8 * κ₁ * (t + 1 / 2) ≤ e_N := by
      dsimp [e_N]
      have h11 : 11 * t + 15 / 2 ≤ 11 * (t + 1) := by linarith
      have hprod : ((3 * t + 7 / 2) + 8 * (t + 1 / 2)) * κ₁ ≤ 11 / 30 := by
        calc ((3 * t + 7 / 2) + 8 * (t + 1 / 2)) * κ₁
            = (11 * t + 15 / 2) / (30 * (t + 1)) := by dsimp [κ₁]; ring
          _ ≤ (11 * (t + 1)) / (30 * (t + 1)) := div_le_div_of_nonneg_right h11 (by positivity)
          _ = 11 / 30 := by
              have ht_ne : t + 1 ≠ 0 := by linarith
              field_simp [ht_ne]
      linarith
    have hc_pow : c_β ≤ (β * (1 + 1 / β) ^ (t + 1 / 2)) * N ^ (-e_N) * (d : ℝ) ^ (t + 1 / 2) := by
      refine hc_comb.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hqm_pow_le
        (by positivity : 0 ≤ β * N ^ (2 * κ₁ - 2 / 3))
      refine hmul.trans_eq ?_
      have hexp_eq : 2 * κ₁ - 2 / 3 + 3 * κ₁ * (t + 1 / 2) = -e_N := by dsimp [e_N]; ring
      calc β * N ^ (2 * κ₁ - 2 / 3) *
              ((1 + 1 / β) ^ (t + 1 / 2) * (d : ℝ) ^ (t + 1 / 2) * N ^ (3 * κ₁ * (t + 1 / 2)))
          = (β * (1 + 1 / β) ^ (t + 1 / 2)) * (N ^ (2 * κ₁ - 2 / 3) * N ^ (3 * κ₁ * (t + 1 / 2))) *
              (d : ℝ) ^ (t + 1 / 2) := by ring
        _ = (β * (1 + 1 / β) ^ (t + 1 / 2)) * N ^ (-e_N) * (d : ℝ) ^ (t + 1 / 2) := by
            rw [← Real.rpow_add hN_pos, hexp_eq]
    have hC_d_eN : C_d * N ^ e_N ≤ (d : ℝ) ^ (t + 1 / 2) := by
      dsimp [C_d]
      rw [Real.rpow_neg hN_pos.le, mul_assoc] at hc_pow
      have hmul := mul_le_mul_of_nonneg_right hc_pow (by positivity : 0 ≤ N ^ e_N)
      have heq :
          (β * (1 + 1 / β) ^ (t + 1 / 2)) * ((N ^ e_N)⁻¹ * (d : ℝ) ^ (t + 1 / 2)) * N ^ e_N =
            (β * (1 + 1 / β) ^ (t + 1 / 2)) * (d : ℝ) ^ (t + 1 / 2) := by
        calc (β * (1 + 1 / β) ^ (t + 1 / 2)) * ((N ^ e_N)⁻¹ * (d : ℝ) ^ (t + 1 / 2)) * N ^ e_N
            = (β * (1 + 1 / β) ^ (t + 1 / 2)) * (d : ℝ) ^ (t + 1 / 2) *
                ((N ^ e_N)⁻¹ * N ^ e_N) := by ring
          _ = (β * (1 + 1 / β) ^ (t + 1 / 2)) * (d : ℝ) ^ (t + 1 / 2) := by
                rw [inv_mul_cancel₀ (by positivity), mul_one]
      rw [heq] at hmul
      rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
      exact hmul
    have hpow_le : N ^ (8 * κ₁ * (t + 1 / 2)) ≤ N ^ e_N :=
      Real.rpow_le_rpow_of_exponent_le hN1 he_ge
    exact (mul_le_mul_of_nonneg_left hpow_le hC_d_pos.le).trans hC_d_eN
  have hd_inv_half : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_d ^ (-u) * N ^ (-4 * κ₁) := by
    have hpow_u := Real.rpow_le_rpow (by positivity) hC_d_low hu_pos.le
    rw [Real.mul_rpow hC_d_pos.le (by positivity), ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_mul hd_pos.le] at hpow_u
    have hexp1 : (t + 1 / 2) * u = 1 / 2 := by
      dsimp [u]
      have hne : 2 * t + 1 ≠ 0 := by linarith
      field_simp [hne]
    have hexp2 : 8 * κ₁ * (t + 1 / 2) * u = 4 * κ₁ := by rw [mul_assoc, hexp1]; ring
    rw [hexp1, hexp2] at hpow_u
    have hinv := inv_anti₀ (by positivity) hpow_u
    rw [mul_inv, ← Real.rpow_neg hC_d_pos.le, ← Real.rpow_neg hN_pos.le,
      ← Real.rpow_neg hd_pos.le] at hinv
    simpa [neg_mul] using hinv
  have hvino := CircleMethod.norm_primeExpSum_le_of_rat_approx hB_ge2_R hd1 hcop happrox_sq
  have hterm1 : (B : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (K_B * C_d ^ (-u)) * N ^ (1 - 3 * κ₁) := by
    calc (B : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (K_B * N ^ (1 + κ₁)) * (C_d ^ (-u) * N ^ (-4 * κ₁)) :=
          mul_le_mul hB_le hd_inv_half (by positivity) (by positivity)
      _ = (K_B * C_d ^ (-u)) * (N ^ (1 + κ₁) * N ^ (-4 * κ₁)) := by ring
      _ = (K_B * C_d ^ (-u)) * N ^ (1 - 3 * κ₁) := by rw [← Real.rpow_add hN_pos]; ring_nf
  have hterm2 : (B : ℝ) ^ (4 / 5 : ℝ) ≤ K_B ^ (4 / 5 : ℝ) * N ^ (1 - 3 * κ₁) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg B) hB_le (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le] at h1
    have h2 : N ^ ((1 + κ₁) * (4 / 5 : ℝ)) ≤ N ^ (1 - 3 * κ₁) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hterm3 :
      (B : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) ≤ K_B ^ (1 / 2 : ℝ) * N ^ (1 - 3 * κ₁) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg B) hB_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le] at h1
    have h2 := Real.rpow_le_rpow hd_pos.le hd_le_N23 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hN_pos.le] at h2
    have h3 : N ^ ((1 + κ₁) * (1 / 2 : ℝ) + (2 / 3 : ℝ) * (1 / 2 : ℝ)) ≤ N ^ (1 - 3 * κ₁) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc (B : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)
        ≤ (K_B ^ (1 / 2 : ℝ) * N ^ ((1 + κ₁) * (1 / 2 : ℝ))) * N ^ ((2 / 3 : ℝ) * (1 / 2 : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = K_B ^ (1 / 2 : ℝ) * N ^ ((1 + κ₁) * (1 / 2 : ℝ) + (2 / 3 : ℝ) * (1 / 2 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]
      _ ≤ K_B ^ (1 / 2 : ℝ) * N ^ (1 - 3 * κ₁) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlogB4 : (1 + Real.log (B : ℝ)) ^ 4 ≤
      (2 * (1 + Real.log K_B)) ^ 4 * (1 + Real.log N) ^ 4 := by
    have hnn : 0 ≤ 1 + Real.log (B : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (one_le_two.trans hB_ge2_R))
    simpa only [mul_pow] using pow_le_pow_left₀ hnn hlogB_le 4
  have hsum_terms :
      (B : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) + (B : ℝ) ^ (4 / 5 : ℝ) +
          (B : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) ≤
        (K_B * C_d ^ (-u) + K_B ^ (4 / 5 : ℝ) + K_B ^ (1 / 2 : ℝ)) * N ^ (1 - 3 * κ₁) := by
    calc (B : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) + (B : ℝ) ^ (4 / 5 : ℝ) +
            (B : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)
        ≤ (K_B * C_d ^ (-u)) * N ^ (1 - 3 * κ₁) + K_B ^ (4 / 5 : ℝ) * N ^ (1 - 3 * κ₁) +
            K_B ^ (1 / 2 : ℝ) * N ^ (1 - 3 * κ₁) := add_le_add (add_le_add hterm1 hterm2) hterm3
      _ = (K_B * C_d ^ (-u) + K_B ^ (4 / 5 : ℝ) + K_B ^ (1 / 2 : ℝ)) * N ^ (1 - 3 * κ₁) := by
          ring
  calc ‖CircleMethod.primeExpSum (B : ℝ) α‖
      ≤ 75 * (1 + Real.log (B : ℝ)) ^ 4 *
          ((B : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) + (B : ℝ) ^ (4 / 5 : ℝ) +
            (B : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) := hvino
    _ ≤ 75 * ((2 * (1 + Real.log K_B)) ^ 4 * (1 + Real.log N) ^ 4) *
          ((K_B * C_d ^ (-u) + K_B ^ (4 / 5 : ℝ) + K_B ^ (1 / 2 : ℝ)) * N ^ (1 - 3 * κ₁)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlogB4 (by norm_num)) hsum_terms
          (by positivity) (by positivity)
    _ = 75 * (2 * (1 + Real.log K_B)) ^ 4 *
          (K_B * C_d ^ (-u) + K_B ^ (4 / 5 : ℝ) + K_B ^ (1 / 2 : ℝ)) *
          (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁) := by ring

/-- **Shifted Beatty von Mangoldt exponential-sum bound**: for any positive irrational $\beta > 0$
of finite type $t \ge 1$, there exists a constant $C_{\mathrm{exp}} > 0$ depending only on $\beta$
such that uniformly for $0 \le \gamma < \beta$, $N \ge \max(2, \beta^2 + 1)$,
$1 \le q_1, q_2 \le N^{\kappa_1}$, $a_1 \in \mathbb{Z}$, $a_2 \le q_2$, and nonzero
$k \in \mathbb{Z}$ with $|k| \le N^{2 \kappa_1}$ (where $\kappa_1 = 1 / (30 (t + 1))$),
$$
  \left\| \sum_{\substack{\max(1, \lfloor \gamma \rfloor + 1) \le m < \lfloor \beta N + \gamma
      \rfloor \\ m \equiv a_1 \pmod{q_1}}}
      \Lambda(q_2 m + a_2) \, e\!\left(\frac{k m}{\beta}\right) \right\|
  \le C_{\mathrm{exp}} (1 + \log N)^4 N^{1 - 3 \kappa_1}.
$$ -/
theorem norm_sum_Ico_modEq_vonMangoldt_stdExp_le {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ C_exp : ℝ, 0 < C_exp ∧
      ∀ {γ N : ℝ} {q₁ q₂ a₂ : ℕ} {a₁ k : ℤ},
        0 ≤ γ → γ < β → max 2 (β ^ 2 + 1) ≤ N →
        1 ≤ q₁ → 1 ≤ q₂ →
        (q₁ : ℝ) ≤ N ^ (1 / (30 * (t + 1))) → (q₂ : ℝ) ≤ N ^ (1 / (30 * (t + 1))) →
        a₂ ≤ q₂ → k ≠ 0 → |(k : ℝ)| ≤ N ^ (2 * (1 / (30 * (t + 1)))) →
        ‖∑ m ∈ (Finset.Ico (max 1 (⌊γ⌋₊ + 1)) ⌊β * N + γ⌋₊).filter
            (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
            (Λ (q₂ * m + a₂) : ℂ) *
              CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖ ≤
          C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * (1 / (30 * (t + 1)))) := by
  obtain ⟨c_β, hc_β_pos, _, hlow_β⟩ := exists_irrationalType_lower_bound ht
  set κ₁ : ℝ := 1 / (30 * (t + 1))
  have ht1 : 1 ≤ t := ht.one_le
  have hκ_pos : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ_le : κ₁ ≤ 1 / 60 := by
    dsimp [κ₁]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  set K_B : ℝ := 2 * β + 2
  have hK_B_gt2 : 2 < K_B := by dsimp [K_B]; linarith
  have hlogK_pos : 0 < Real.log K_B := Real.log_pos (by linarith)
  set C_d : ℝ := c_β / (β * (1 + 1 / β) ^ (t + 1 / 2))
  have hC_d_pos : 0 < C_d := by dsimp [C_d]; positivity
  set u : ℝ := 1 / (2 * t + 1)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  set C_V : ℝ :=
    75 * (2 * (1 + Real.log K_B)) ^ 4 * (K_B * C_d ^ (-u) + K_B ^ (4 / 5 : ℝ) + K_B ^ (1 / 2 : ℝ))
  set C_exp : ℝ := C_V + ((⌊β⌋₊ + 2 : ℕ) : ℝ) * (2 * (1 + Real.log K_B))
  refine ⟨C_exp, by positivity, fun {γ N q₁ q₂ a₂ a₁ k} hγ0 hγβ hN hq₁ hq₂ hq₁_le hq₂_le ha₂ hk0
      hk_le ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL1 : 1 ≤ 1 + Real.log N := by linarith
  set M₀ : ℕ := max 1 (⌊γ⌋₊ + 1)
  set M₁ : ℕ := ⌊β * N + γ⌋₊
  rcases le_or_gt M₁ M₀ with hM_le | hM_lt
  · rw [Finset.Ico_eq_empty_of_le hM_le, Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  set A : ℕ := q₂ * M₀ + a₂
  set B : ℕ := q₂ * (M₁ - 1) + a₂
  set Q : ℕ := q₁ * q₂
  set r : ℤ := (q₂ : ℤ) * a₁ + (a₂ : ℤ)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith
  have hAB : A ≤ B := by dsimp [A, B]; nlinarith [Nat.le_sub_one_of_lt hM_lt]
  have hQ_ge1 : 1 ≤ Q := Nat.mul_pos hq₁ hq₂
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_ge1
  have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr hq₂
  let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂)))
  have hreidx :
      (∑ m ∈ (Finset.Ico M₀ M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
          (Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)) =
        CircleMethod.stdExp (-((k : ℝ) * (a₂ : ℝ)) / (β * q₂)) *
          ∑ n ∈ (Finset.Icc A B).filter (fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (Q : ℤ)]), f n := by
    have hterm (m : ℕ) :
        (Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β) =
          CircleMethod.stdExp (-((k : ℝ) * (a₂ : ℝ)) / (β * q₂)) * f (q₂ * m + a₂) := by
      dsimp [f]
      rw [mul_left_comm, ← CircleMethod.stdExp_add]
      congr 2
      push_cast
      field_simp [hβ.ne', hq₂_pos.ne']
      ring
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, ← Finset.mul_sum,
      sum_Ico_modEq_eq_sum_Icc_modEq hq₂ hM_lt f]
  have hS_n :
      (∑ n ∈ (Finset.Icc A B).filter (fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (Q : ℤ)]), f n) =
        (1 / (Q : ℂ)) * ∑ j ∈ Finset.range Q,
          CircleMethod.stdExp (-((j : ℝ) * (r : ℝ)) / Q) *
            ∑ n ∈ Finset.Icc A B,
              (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q)) := by
    have hfilt :
        (∑ n ∈ (Finset.Icc A B).filter (fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (Q : ℤ)]), f n) =
          ∑ n ∈ Finset.Icc A B, f n * (if (Q : ℤ) ∣ (n : ℤ) - r then (1 : ℂ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hdvd_iff : (n : ℤ) ≡ r [ZMOD (Q : ℤ)] ↔ (Q : ℤ) ∣ (n : ℤ) - r := by
        rw [Int.modEq_iff_dvd, dvd_sub_comm]
      by_cases hmod : (n : ℤ) ≡ r [ZMOD (Q : ℤ)]
      · simp [hmod, hdvd_iff.mp hmod]
      · simp [hmod, mt hdvd_iff.mpr hmod]
    rw [hfilt]
    have hchar (n : ℕ) :
        f n * (if (Q : ℤ) ∣ (n : ℤ) - r then (1 : ℂ) else 0) =
          (1 / (Q : ℂ)) * ∑ j ∈ Finset.range Q,
            CircleMethod.stdExp (-((j : ℝ) * (r : ℝ)) / Q) *
              ((Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q))) := by
      have hsum := CircleMethod.sum_range_stdExp_int_mul_div Q ((n : ℤ) - r)
      have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum' : ∑ j ∈ Finset.range Q, CircleMethod.stdExp ((j : ℝ) * ((n : ℝ) - (r : ℝ)) / Q) =
          if (Q : ℤ) ∣ (n : ℤ) - r then (Q : ℂ) else 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast] using hsum
      have h1 : (if (Q : ℤ) ∣ (n : ℤ) - r then (1 : ℂ) else 0) =
          (1 / (Q : ℂ)) * ∑ j ∈ Finset.range Q,
            CircleMethod.stdExp ((j : ℝ) * ((n : ℝ) - (r : ℝ)) / Q) := by
        rw [hsum']
        split_ifs <;> simp [hQ_ne]
      rw [h1, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f]
      have hexp : CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂))) *
            CircleMethod.stdExp ((j : ℝ) * ((n : ℝ) - (r : ℝ)) / Q) =
          CircleMethod.stdExp (-((j : ℝ) * (r : ℝ)) / Q) *
            CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q)) := by
        rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        congr 1
        ring
      calc (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂))) *
              CircleMethod.stdExp ((j : ℝ) * ((n : ℝ) - (r : ℝ)) / Q)
          = (Λ n : ℂ) * (CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂))) *
              CircleMethod.stdExp ((j : ℝ) * ((n : ℝ) - (r : ℝ)) / Q)) := mul_assoc _ _ _
        _ = (Λ n : ℂ) * (CircleMethod.stdExp (-((j : ℝ) * (r : ℝ)) / Q) *
              CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q))) := by rw [hexp]
        _ = CircleMethod.stdExp (-((j : ℝ) * (r : ℝ)) / Q) *
              ((Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q))) := by
            ring
    simp_rw [hchar, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have hnorm_avg :
      ‖∑ m ∈ (Finset.Ico M₀ M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
          (Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖ ≤
        (1 / (Q : ℝ)) * ∑ j ∈ Finset.range Q,
          ‖∑ n ∈ Finset.Icc A B,
            (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q))‖ := by
    rw [hreidx, norm_mul, CircleMethod.norm_stdExp, one_mul, hS_n, norm_mul, norm_div, norm_one,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      (by positivity)
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
  have hB_le : (B : ℝ) ≤ K_B * N ^ (1 + κ₁) := by
    have hM₁_le : (M₁ : ℝ) ≤ β * N + γ := Nat.floor_le (by positivity)
    have hM₁_sub : ((M₁ - 1 : ℕ) : ℝ) ≤ β * N + β := by
      have : ((M₁ - 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := Nat.cast_le.mpr (Nat.sub_le M₁ 1)
      linarith
    calc (B : ℝ) = (q₂ : ℝ) * ((M₁ - 1 : ℕ) : ℝ) + (a₂ : ℝ) := by dsimp [B]; push_cast; rfl
      _ ≤ (q₂ : ℝ) * (β * N + β) + (q₂ : ℝ) := by gcongr
      _ = (q₂ : ℝ) * (β * N + β + 1) := by ring
      _ ≤ N ^ κ₁ * (K_B * N) := by
          refine mul_le_mul hq₂_le ?_ (by positivity) (by positivity)
          dsimp [K_B]; nlinarith
      _ = K_B * N ^ (1 + κ₁) := by
          rw [mul_left_comm, add_comm 1 κ₁, Real.rpow_add hN_pos, Real.rpow_one,
            mul_comm (N ^ κ₁) N]
  have hB_le_sq : (B : ℝ) ≤ K_B * N ^ 2 := by
    refine hB_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_two N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hlogB_le : 1 + Real.log (B : ℝ) ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) := by
    rcases lt_or_ge (B : ℝ) 1 with hB1 | hB1
    · have : Real.log (B : ℝ) ≤ 0 := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg B : (0 : ℝ) ≤ B) with h0 | hpos
        · simp [← h0]
        · exact (Real.log_neg hpos hB1).le
      nlinarith [hlogK_pos, hlogN_nn]
    · have h1 := Real.log_le_log (zero_lt_one.trans_le hB1) hB_le_sq
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
      nlinarith [hlogK_pos, hlogN_nn]
  have hj_bound : ∀ j ∈ Finset.range Q,
      ‖∑ n ∈ Finset.Icc A B,
          (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q))‖ ≤
        C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁) := by
    intro j _
    set α : ℝ := (k : ℝ) / (β * q₂) + (j : ℝ) / Q
    have hsplit_sum :
        (∑ n ∈ Finset.Icc A B, (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)) =
          CircleMethod.primeExpSum (B : ℝ) α -
            CircleMethod.primeExpSum ((A - 1 : ℕ) : ℝ) α := by
      rw [CircleMethod.primeExpSum_def, CircleMethod.primeExpSum_def, Nat.floor_natCast,
        Nat.floor_natCast]
      have hunion : Finset.Icc 1 B = Finset.Icc 1 (A - 1) ∪ Finset.Icc A B := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (A - 1)) (Finset.Icc A B) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    have hA_bound :
        ‖CircleMethod.primeExpSum ((A - 1 : ℕ) : ℝ) α‖ ≤
          ((⌊β⌋₊ + 2 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) ^ 4 *
            N ^ (1 - 3 * κ₁) := by
      rcases lt_or_ge (A - 1) 2 with hA_lt2 | hA_ge2
      · have hzero : CircleMethod.primeExpSum ((A - 1 : ℕ) : ℝ) α = 0 := by
          rw [CircleMethod.primeExpSum_def, Nat.floor_natCast]
          rcases eq_or_ne (A - 1) 0 with h0 | h1
          · simp [h0]
          · have heq : A - 1 = 1 := by omega
            simp [heq]
        rw [hzero, norm_zero]
        positivity
      · have hA_pos : 1 ≤ A - 1 := by omega
        have hA_le_B : A - 1 ≤ B := (Nat.sub_le A 1).trans hAB
        have htri_A : ‖CircleMethod.primeExpSum ((A - 1 : ℕ) : ℝ) α‖ ≤
            ((A - 1 : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ) := by
          rw [CircleMethod.primeExpSum_def, Nat.floor_natCast]
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ n ∈ Finset.Icc 1 (A - 1),
              ‖(Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤ Real.log ((A - 1 : ℕ) : ℝ) := by
            intro n hn
            rw [Finset.mem_Icc] at hn
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr hn.1) (Nat.cast_le.mpr hn.2))
          refine (Finset.sum_le_sum hterm).trans ?_
          simp
        have hM₀_le : M₀ ≤ ⌊β⌋₊ + 1 := by
          have hfl : ⌊γ⌋₊ ≤ ⌊β⌋₊ := Nat.floor_mono hγβ.le
          exact max_le (by omega) (by omega)
        have hA_le_N : ((A - 1 : ℕ) : ℝ) ≤ ((⌊β⌋₊ + 2 : ℕ) : ℝ) * N ^ κ₁ := by
          have h1 : A - 1 ≤ q₂ * (⌊β⌋₊ + 2) := by
            have hmul : q₂ * M₀ ≤ q₂ * (⌊β⌋₊ + 1) := Nat.mul_le_mul_left q₂ hM₀_le
            have hadd : q₂ * M₀ + a₂ ≤ q₂ * (⌊β⌋₊ + 1) + q₂ := Nat.add_le_add hmul ha₂
            have hfac : q₂ * (⌊β⌋₊ + 1) + q₂ = q₂ * (⌊β⌋₊ + 2) := by ring
            exact (Nat.sub_le A 1).trans (hadd.trans_eq hfac)
          calc ((A - 1 : ℕ) : ℝ) ≤ ((q₂ * (⌊β⌋₊ + 2) : ℕ) : ℝ) := Nat.cast_le.mpr h1
            _ = (q₂ : ℝ) * ((⌊β⌋₊ + 2 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ N ^ κ₁ * ((⌊β⌋₊ + 2 : ℕ) : ℝ) := by gcongr
            _ = ((⌊β⌋₊ + 2 : ℕ) : ℝ) * N ^ κ₁ := mul_comm _ _
        have hlogA_le : Real.log ((A - 1 : ℕ) : ℝ) ≤
            (2 * (1 + Real.log K_B)) * (1 + Real.log N) ^ 4 := by
          have h1 : Real.log ((A - 1 : ℕ) : ℝ) ≤ 1 + Real.log (B : ℝ) := by
            have := Real.log_le_log (Nat.cast_pos.mpr hA_pos) (Nat.cast_le.mpr hA_le_B)
            linarith
          have hpow14 : 1 + Real.log N ≤ (1 + Real.log N) ^ 4 :=
            le_self_pow₀ hL1 (by norm_num : 4 ≠ 0)
          calc Real.log ((A - 1 : ℕ) : ℝ)
              ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) := h1.trans hlogB_le
            _ ≤ 2 * (1 + Real.log K_B) * (1 + Real.log N) ^ 4 := by gcongr
        have hN_κ_le : N ^ κ₁ ≤ N ^ (1 - 3 * κ₁) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        calc ‖CircleMethod.primeExpSum ((A - 1 : ℕ) : ℝ) α‖
            ≤ ((A - 1 : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ) := htri_A
          _ ≤ (((⌊β⌋₊ + 2 : ℕ) : ℝ) * N ^ κ₁) *
                ((2 * (1 + Real.log K_B)) * (1 + Real.log N) ^ 4) := by
              refine mul_le_mul hA_le_N hlogA_le
                (Real.log_nonneg (Nat.one_le_cast.mpr hA_pos)) (by positivity)
          _ ≤ (((⌊β⌋₊ + 2 : ℕ) : ℝ) * N ^ (1 - 3 * κ₁)) *
                ((2 * (1 + Real.log K_B)) * (1 + Real.log N) ^ 4) := by gcongr
          _ = ((⌊β⌋₊ + 2 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) ^ 4 *
                N ^ (1 - 3 * κ₁) := by ring
    have hB_bound := norm_primeExpSum_le_of_irrationalType hβ ht hc_β_pos hlow_β
      (j := j) hN hq₁ hq₂ hq₁_le hq₂_le hk0 hk_le hB_le hlogB_le
    calc ‖∑ n ∈ Finset.Icc A B, (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖
        ≤ ‖CircleMethod.primeExpSum (B : ℝ) α‖ +
            ‖CircleMethod.primeExpSum ((A - 1 : ℕ) : ℝ) α‖ := by
          rw [hsplit_sum]; exact norm_sub_le _ _
      _ ≤ C_V * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁) +
            ((⌊β⌋₊ + 2 : ℕ) : ℝ) * (2 * (1 + Real.log K_B)) * (1 + Real.log N) ^ 4 *
              N ^ (1 - 3 * κ₁) := add_le_add hB_bound hA_bound
      _ = C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁) := by dsimp [C_exp]; ring
  calc ‖∑ m ∈ (Finset.Ico M₀ M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
          (Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖
      ≤ (1 / (Q : ℝ)) * ∑ j ∈ Finset.range Q,
          ‖∑ n ∈ Finset.Icc A B,
            (Λ n : ℂ) * CircleMethod.stdExp ((n : ℝ) * ((k : ℝ) / (β * q₂) + (j : ℝ) / Q))‖ :=
          hnorm_avg
    _ ≤ (1 / (Q : ℝ)) * ∑ _j ∈ Finset.range Q, (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj_bound) (by positivity)
    _ = C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hQ_pos.ne', one_mul]

/-! ### 3. Vaaler Sawtooth Integration Bound -/

/-- **Beatty periodic-Bernoulli von Mangoldt bound**: for any positive irrational $\beta > 0$
of finite type $t \ge 1$, there exists a constant $C_{\mathrm{per}} > 0$ depending only on $\beta$
such that uniformly for $0 \le \gamma < \beta$, $c \in \mathbb{R}$,
$N \ge \max(2, \beta^2 + 1)$, $1 \le q_1, q_2 \le N^{\kappa_1}$, $a_1 \in \mathbb{Z}$, and
$a_2 \le q_2$ (where $\kappa_1 = 1 / (30 (t + 1))$),
$$
  \left| \sum_{\substack{\max(1, \lfloor \gamma \rfloor + 1) \le m < \lfloor \beta N + \gamma
      \rfloor \\ m \equiv a_1 \pmod{q_1}}}
      \Lambda(q_2 m + a_2) \, \tilde{B}_1\!\left(\frac{m}{\beta} + c\right) \right|
  \le C_{\mathrm{per}} N^{1 - \kappa_1}.
$$ -/
theorem abs_sum_Ico_modEq_vonMangoldt_mul_periodicBernoulli_le {β t : ℝ} (hβ : 0 < β)
    (ht : Real.IsIrrationalOfType β t) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ {γ N c : ℝ} {q₁ q₂ a₂ : ℕ} {a₁ : ℤ},
        0 ≤ γ → γ < β → max 2 (β ^ 2 + 1) ≤ N →
        1 ≤ q₁ → 1 ≤ q₂ →
        (q₁ : ℝ) ≤ N ^ (1 / (30 * (t + 1))) → (q₂ : ℝ) ≤ N ^ (1 / (30 * (t + 1))) →
        a₂ ≤ q₂ →
        |∑ m ∈ (Finset.Ico (max 1 (⌊γ⌋₊ + 1)) ⌊β * N + γ⌋₊).filter
            (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)]),
            Λ (q₂ * m + a₂) * Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + c)| ≤
          C_per * N ^ (1 - 1 / (30 * (t + 1))) := by
  set κ₁ : ℝ := 1 / (30 * (t + 1))
  have ht1 : 1 ≤ t := ht.one_le
  have hκ_pos : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ_le : κ₁ ≤ 1 / 60 := by
    dsimp [κ₁]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  obtain ⟨C_exp, hC_exp_pos, hExp⟩ := norm_sum_Ico_modEq_vonMangoldt_stdExp_le hβ ht
  set K_B : ℝ := 2 * β + 2
  have hlogK_pos : 0 < Real.log K_B := Real.log_pos (by dsimp [K_B]; linarith)
  set C_log : ℝ := (1 + 5 / κ₁) ^ 5
  have hC_log_pos : 0 < C_log := by positivity
  set C_zero : ℝ := 2 * β * (2 * (1 + Real.log K_B))
  set C_per : ℝ := 2 * ((C_zero + C_exp) * C_log) + 2 * C_exp * C_log
  refine ⟨C_per, by positivity, fun {γ N c q₁ q₂ a₂ a₁} hγ0 hγβ hN hq₁ hq₂ hq₁_le hq₂_le
      ha₂ ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hL1 : 1 ≤ 1 + Real.log N := by linarith
  set M₀ : ℕ := max 1 (⌊γ⌋₊ + 1)
  set M₁ : ℕ := ⌊β * N + γ⌋₊
  set S_m : Finset ℕ := (Finset.Ico M₀ M₁).filter (fun m : ℕ ↦ (m : ℤ) ≡ a₁ [ZMOD (q₁ : ℤ)])
  set J : ℕ := ⌊N ^ (2 * κ₁)⌋₊
  have hJ1 : 1 ≤ J := Nat.floor_pos.mpr (Real.one_le_rpow hN1 (by positivity))
  have hJ_le_N : (J : ℝ) ≤ N :=
    (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq (Real.rpow_one N))
  have hN2k_lt : N ^ (2 * κ₁) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ_inv : 1 / (2 * ((J : ℝ) + 1)) ≤ N ^ (-2 * κ₁) := by
    have h1 : N ^ (2 * κ₁) ≤ 2 * ((J : ℝ) + 1) := by linarith
    have h2 := one_div_le_one_div_of_le (by positivity) h1
    simpa only [one_div, Real.rpow_neg hN_pos.le, neg_mul] using h2
  have htri_vaaler :
      |∑ m ∈ S_m, Λ (q₂ * m + a₂) * Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + c)| ≤
        (∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerError J ((m : ℝ) / β + c)) +
          |∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c)| := by
    have hrew :
        (∑ m ∈ S_m, Λ (q₂ * m + a₂) * Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + c)) =
          (∑ m ∈ S_m, Λ (q₂ * m + a₂) *
            (Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + c) -
              CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c))) +
            ∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      (CircleMethod.abs_vaalerSawtooth_sub_periodicBernoulli_le J _)
      ArithmeticFunction.vonMangoldt_nonneg
  have hpow5_le : (1 + Real.log N) ^ 5 ≤ C_log * N ^ κ₁ := one_add_log_pow_five_le hN1 hκ_pos
  have hmode_bound : ∀ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
      ‖∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖ ≤
        C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁) := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_Icc] at hk
    have hk_abs : |(k : ℝ)| ≤ N ^ (2 * κ₁) := by
      have h1 : |(k : ℝ)| ≤ (J : ℝ) := by exact_mod_cast abs_le.mpr hk.2
      exact h1.trans (Nat.floor_le (by positivity))
    exact hExp hγ0 hγβ hN hq₁ hq₂ hq₁_le hq₂_le ha₂ hk.1 hk_abs
  have herr_bound :
      (∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerError J ((m : ℝ) / β + c)) ≤
        (C_zero + C_exp) * C_log * N ^ (1 - κ₁) := by
    have herr_nn : 0 ≤ ∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerError J ((m : ℝ) / β + c) :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (CircleMethod.vaalerError_nonneg J _)
    have hnorm_eq :
        (∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerError J ((m : ℝ) / β + c)) =
          ‖∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
            (CircleMethod.vaalerError J ((m : ℝ) / β + c) : ℂ)‖ := by
      have : (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
          (CircleMethod.vaalerError J ((m : ℝ) / β + c) : ℂ)) =
          (((∑ m ∈ S_m, Λ (q₂ * m + a₂) *
            CircleMethod.vaalerError J ((m : ℝ) / β + c)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg herr_nn]
    have hfourier :
        (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
          (CircleMethod.vaalerError J ((m : ℝ) / β + c) : ℂ)) =
          CircleMethod.vaalerErrorCoeff J 0 * (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ)) +
            ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
              CircleMethod.vaalerErrorCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
                ∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
                  CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β) := by
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hterm (m : ℕ) :
          (Λ (q₂ * m + a₂) : ℂ) * (CircleMethod.vaalerError J ((m : ℝ) / β + c) : ℂ) =
            CircleMethod.vaalerErrorCoeff J 0 * (Λ (q₂ * m + a₂) : ℂ) +
              ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
                CircleMethod.vaalerErrorCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
                  ((Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)) := by
        rw [CircleMethod.vaalerError_eq_sum_stdExp,
          ← Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) J) _ h0_mem, mul_add, Finset.mul_sum]
        simp only [Int.cast_zero, zero_mul, CircleMethod.stdExp_zero, mul_one]
        rw [mul_comm (Λ (q₂ * m + a₂) : ℂ) (CircleMethod.vaalerErrorCoeff J 0)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (k : ℝ) * ((m : ℝ) / β + c) = (k : ℝ) * c + (k : ℝ) * (m : ℝ) / β by ring,
          CircleMethod.stdExp_add]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
    have hzero_term :
        ‖CircleMethod.vaalerErrorCoeff J 0 * (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ))‖ ≤
          C_zero * C_log * N ^ (1 - κ₁) := by
      have hcoeff0 : ‖CircleMethod.vaalerErrorCoeff J 0‖ = 1 / (2 * ((J : ℝ) + 1)) := by
        rw [CircleMethod.vaalerErrorCoeff_zero]
        have : (1 / (2 * ((J : ℂ) + 1))) = (((1 / (2 * ((J : ℝ) + 1)) : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsum_bd : ‖∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ)‖ ≤
          (2 * β * N) * (2 * (1 + Real.log K_B) * (1 + Real.log N)) := by
        have hM₁_le : (M₁ : ℝ) ≤ β * N + γ := Nat.floor_le (by positivity)
        have hcard_le : (S_m.card : ℝ) ≤ 2 * β * N := by
          have h1 : S_m.card ≤ M₁ := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
          have h2 : (M₁ : ℝ) ≤ β * N + β := by linarith
          have hβ_le : β ≤ β * N := le_mul_of_one_le_right hβ.le hN1
          linarith [show (S_m.card : ℝ) ≤ M₁ from Nat.cast_le.mpr h1]
        have hlog_bd : ∀ m ∈ S_m, ‖(Λ (q₂ * m + a₂) : ℂ)‖ ≤
            2 * (1 + Real.log K_B) * (1 + Real.log N) := by
          intro m hm
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hm_lt : m < M₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
          have hqm_le : ((q₂ * m + a₂ : ℕ) : ℝ) ≤ K_B * N ^ 2 := by
            have h1 : q₂ * m + a₂ ≤ q₂ * M₁ + q₂ := by nlinarith [Nat.le_of_lt hm_lt]
            have h2 : (q₂ : ℝ) * (M₁ : ℝ) + (q₂ : ℝ) ≤ N ^ κ₁ * (β * N + β + 1) := by
              have h3 : (M₁ : ℝ) ≤ β * N + β := by linarith
              calc (q₂ : ℝ) * (M₁ : ℝ) + (q₂ : ℝ)
                  = (q₂ : ℝ) * ((M₁ : ℝ) + 1) := by ring
                _ ≤ N ^ κ₁ * (β * N + β + 1) := mul_le_mul hq₂_le (by linarith) (by positivity)
                    (by positivity)
            have h3 : N ^ κ₁ ≤ N :=
              (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq (Real.rpow_one N)
            calc ((q₂ * m + a₂ : ℕ) : ℝ) ≤ (q₂ : ℝ) * (M₁ : ℝ) + (q₂ : ℝ) := by exact_mod_cast h1
              _ ≤ N ^ κ₁ * (K_B * N) := by
                  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  dsimp [K_B]; nlinarith
              _ ≤ N * (K_B * N) := mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = K_B * N ^ 2 := by ring
          rcases eq_or_ne (q₂ * m + a₂) 0 with h0 | hpos_nat
          · rw [h0, ArithmeticFunction.map_zero]
            exact mul_nonneg (mul_nonneg zero_le_two (by linarith [hlogK_pos]))
              (by linarith [hlogN_nn])
          · have hpos : (1 : ℝ) ≤ (q₂ * m + a₂ : ℕ) :=
              Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hpos_nat)
            refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
            have h1 := Real.log_le_log (zero_lt_one.trans_le hpos) hqm_le
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
            nlinarith [hlogK_pos, hlogN_nn]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ _ hlog_bd).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have h1log5 : 1 + Real.log N ≤ (1 + Real.log N) ^ 5 :=
        le_self_pow₀ hL1 (by norm_num : 5 ≠ 0)
      have hN_mul : N * N ^ (-2 * κ₁) = N ^ (1 - 2 * κ₁) := by
        nth_rw 1 [← Real.rpow_one N]
        rw [← Real.rpow_add hN_pos, show (1 : ℝ) + -2 * κ₁ = 1 - 2 * κ₁ by ring]
      have hN_pow : N ^ κ₁ * N ^ (1 - 2 * κ₁) = N ^ (1 - κ₁) := by
        rw [← Real.rpow_add hN_pos]; ring_nf
      calc ‖CircleMethod.vaalerErrorCoeff J 0 * (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ))‖
          = (1 / (2 * ((J : ℝ) + 1))) * ‖∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ)‖ := by
            rw [norm_mul, hcoeff0]
        _ ≤ N ^ (-2 * κ₁) * ((2 * β * N) * (2 * (1 + Real.log K_B) * (1 + Real.log N))) :=
            mul_le_mul hJ_inv hsum_bd (norm_nonneg _) (by positivity)
        _ = C_zero * (1 + Real.log N) * (N * N ^ (-2 * κ₁)) := by dsimp [C_zero]; ring
        _ ≤ C_zero * (C_log * N ^ κ₁) * N ^ (1 - 2 * κ₁) := by
            rw [hN_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (h1log5.trans hpow5_le) (by positivity)) (by positivity)
        _ = C_zero * C_log * (N ^ κ₁ * N ^ (1 - 2 * κ₁)) := by ring
        _ = C_zero * C_log * N ^ (1 - κ₁) := by rw [hN_pow]
    have hnonzero_terms :
        ‖∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            CircleMethod.vaalerErrorCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
              ∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
                CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖ ≤
          C_exp * C_log * N ^ (1 - κ₁) := by
      have hcard_erase : (((Finset.Icc (-(J : ℤ)) J).erase 0).card : ℝ) ≤ 2 * (J : ℝ) := by
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
        have hcard : ((J : ℤ) + 1 - -(J : ℤ)).toNat - 1 = 2 * J := by omega
        rw [hcard]
        push_cast
        exact le_rfl
      have hterm_le : ∀ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
          ‖CircleMethod.vaalerErrorCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
              ∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
                CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖ ≤
            (1 / (2 * ((J : ℝ) + 1))) * (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) := by
        intro k hk
        rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one]
        exact mul_le_mul (CircleMethod.norm_vaalerErrorCoeff_le J k) (hmode_bound k hk)
          (norm_nonneg _) (by positivity)
      have hfrac_le1 : (2 * (J : ℝ)) * (1 / (2 * ((J : ℝ) + 1))) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      have hpow45 : (1 + Real.log N) ^ 4 ≤ (1 + Real.log N) ^ 5 :=
        pow_le_pow_right₀ hL1 (by norm_num)
      calc ‖∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, _‖
          ≤ ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, ‖_‖ := norm_sum_le _ _
        _ ≤ (((Finset.Icc (-(J : ℤ)) J).erase 0).card : ℝ) *
              ((1 / (2 * ((J : ℝ) + 1))) *
                (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁))) := by
            simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hterm_le
        _ ≤ (2 * (J : ℝ)) * ((1 / (2 * ((J : ℝ) + 1))) *
              (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁))) := by gcongr
        _ = ((2 * (J : ℝ)) * (1 / (2 * ((J : ℝ) + 1)))) *
              (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) := by ring
        _ ≤ 1 * (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) :=
            mul_le_mul_of_nonneg_right hfrac_le1 (by positivity)
        _ ≤ C_exp * (C_log * N ^ κ₁) * N ^ (1 - 3 * κ₁) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow45.trans hpow5_le) hC_exp_pos.le) (by positivity)
        _ ≤ C_exp * C_log * N ^ (1 - κ₁) := by
            have h1 : N ^ κ₁ * N ^ (1 - 3 * κ₁) ≤ N ^ (1 - κ₁) := by
              rw [← Real.rpow_add hN_pos]
              exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
            calc C_exp * (C_log * N ^ κ₁) * N ^ (1 - 3 * κ₁)
                = C_exp * C_log * (N ^ κ₁ * N ^ (1 - 3 * κ₁)) := by ring
              _ ≤ C_exp * C_log * N ^ (1 - κ₁) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hnorm_eq, hfourier]
    refine (norm_add_le _ _).trans ?_
    linarith [hzero_term, hnonzero_terms]
  have hsaw_bound :
      |∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c)| ≤
        2 * C_exp * C_log * N ^ (1 - κ₁) := by
    have hnorm_eq :
        |∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c)| =
          ‖∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
            (CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c) : ℂ)‖ := by
      have : (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
          (CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c) : ℂ)) =
          (((∑ m ∈ S_m, Λ (q₂ * m + a₂) *
            CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hfourier :
        (∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
          (CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c) : ℂ)) =
          ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            CircleMethod.vaalerCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
              ∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
                CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β) := by
      have hterm (m : ℕ) :
          (Λ (q₂ * m + a₂) : ℂ) * (CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c) : ℂ) =
            ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
              CircleMethod.vaalerCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
                ((Λ (q₂ * m + a₂) : ℂ) * CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)) := by
        rw [CircleMethod.vaalerSawtooth_eq_sum_stdExp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (k : ℝ) * ((m : ℝ) / β + c) = (k : ℝ) * c + (k : ℝ) * (m : ℝ) / β by ring,
          CircleMethod.stdExp_add]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
    have hharm :
        ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, (1 / |(k : ℝ)|) ≤ 2 * (1 + Real.log N) := by
      have hsplit_pos_neg :
          ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, (1 / |(k : ℝ)|) =
            2 * ∑ k ∈ Finset.Icc 1 J, (1 / (k : ℝ)) := by
        have h1 : (Finset.Icc (-(J : ℤ)) J).erase 0 =
            (Finset.Icc 1 J).image (Nat.cast : ℕ → ℤ) ∪
              (Finset.Icc 1 J).image (fun k : ℕ ↦ -(k : ℤ)) := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hz0, hlo, hhi⟩
            rcases lt_or_gt_of_ne hz0 with hneg | hpos
            · exact Or.inr ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
            · exact Or.inl ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
        have hdisj : Disjoint ((Finset.Icc 1 J).image (Nat.cast : ℕ → ℤ))
            ((Finset.Icc 1 J).image (fun k : ℕ ↦ -(k : ℤ))) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
          rcases h1 with ⟨k₁, _, rfl⟩; rcases h2 with ⟨k₂, _, h⟩; omega
        rw [h1, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h)), two_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hsplit_pos_neg]
      have hlogJ : Real.log (max (J : ℝ) 1) ≤ Real.log N :=
        Real.log_le_log (by positivity) (max_le hJ_le_N hN1)
      linarith [sum_Icc_one_div_le J]
    rw [hnorm_eq, hfourier]
    calc ‖∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, _‖
        ≤ ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            ‖CircleMethod.vaalerCoeff J k * CircleMethod.stdExp ((k : ℝ) * c) *
              ∑ m ∈ S_m, (Λ (q₂ * m + a₂) : ℂ) *
                CircleMethod.stdExp ((k : ℝ) * (m : ℝ) / β)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
            (1 / |(k : ℝ)|) * (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one]
          exact mul_le_mul (CircleMethod.norm_vaalerCoeff_le_inv J hk0) (hmode_bound k hk)
            (norm_nonneg _) (by positivity)
      _ = (∑ k ∈ (Finset.Icc (-(J : ℤ)) J).erase 0, (1 / |(k : ℝ)|)) *
            (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (1 + Real.log N)) * (C_exp * (1 + Real.log N) ^ 4 * N ^ (1 - 3 * κ₁)) :=
          mul_le_mul_of_nonneg_right hharm (by positivity)
      _ = 2 * C_exp * (1 + Real.log N) ^ 5 * N ^ (1 - 3 * κ₁) := by ring
      _ ≤ 2 * C_exp * (C_log * N ^ κ₁) * N ^ (1 - 3 * κ₁) := by gcongr
      _ ≤ 2 * C_exp * C_log * N ^ (1 - κ₁) := by
          have h1 : N ^ κ₁ * N ^ (1 - 3 * κ₁) ≤ N ^ (1 - κ₁) := by
            rw [← Real.rpow_add hN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          calc 2 * C_exp * (C_log * N ^ κ₁) * N ^ (1 - 3 * κ₁)
              = 2 * C_exp * C_log * (N ^ κ₁ * N ^ (1 - 3 * κ₁)) := by ring
            _ ≤ 2 * C_exp * C_log * N ^ (1 - κ₁) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
  have herr_double :
      (∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerError J ((m : ℝ) / β + c)) ≤
        2 * ((C_zero + C_exp) * C_log) * N ^ (1 - κ₁) := by
    linarith [show 0 ≤ (C_zero + C_exp) * C_log * N ^ (1 - κ₁) by positivity]
  calc |∑ m ∈ S_m, Λ (q₂ * m + a₂) * Asymptotics.periodicBernoulli 1 ((m : ℝ) / β + c)|
      ≤ (∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerError J ((m : ℝ) / β + c)) +
          |∑ m ∈ S_m, Λ (q₂ * m + a₂) * CircleMethod.vaalerSawtooth J ((m : ℝ) / β + c)| :=
        htri_vaaler
    _ ≤ 2 * ((C_zero + C_exp) * C_log) * N ^ (1 - κ₁) + 2 * C_exp * C_log * N ^ (1 - κ₁) :=
        add_le_add herr_double hsaw_bound
    _ = C_per * N ^ (1 - κ₁) := by dsimp [C_per]; ring

end Beatty

end Papers.arxiv_2204_12287
