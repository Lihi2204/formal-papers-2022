module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2202_07961.LandauPageRegion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.LSeries.Deriv
import Papers.arxiv_2202_07961.LandauPage
import Papers.arxiv_2202_07961.LinnikDerivBounds
import Papers.arxiv_2202_07961.TuranPowerSum

/-!
# Prime-Window Zero Detection via Turán's Second Main Theorem (`arXiv:2202.07961`)

This module proves the Turán prime-window detection lemma (`exists_prime_window_turan_detect`) and
global vertical-strip zero-count bound (`exists_total_zero_count_le`) used in Gallagher's log-free
zero-density theorem (`LinnikDensity.lean`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology Real ArithmeticFunction
open scoped BigOperators Interval

namespace Papers.arxiv_2202_07961


/-! ### 1. Global zero count and `ζ` real-line bound helpers -/

/-- Global zero-count bound up to height `T ≥ 2` for any `StandardLData` record `L`:
`∑_{ρ ∈ L.zeroFinset T} zeroOrder ρ ≤ C_tot * T * (log cond + d * log (T + 2))`. -/
theorem exists_total_zero_count_le :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ (L : StandardLData) {T : ℝ}, 2 ≤ T →
        ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) ≤
          C_tot * T * (Real.log (L.data.conductor : ℕ) +
            (L.data.degree : ℝ) * Real.log (T + 2)) := by
  classical
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := StandardLData.exists_tsum_zeroOrder_div_one_add_sq_le
  refine ⟨16 * C_Z, by positivity, fun L T hT => ?_⟩
  set M : ℕ := ⌊T⌋₊
  set K : ℕ := 2 * M + 2
  have hM_le : (M : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hT_lt : T < (M : ℝ) + 1 := Nat.lt_floor_add_one T
  let tPt : ℕ → ℝ := fun m => -((M : ℝ)) + (m : ℝ)
  have hcover : ∀ ρ ∈ L.zeroFinset T, ∃ m ∈ Finset.range K, |ρ.im - tPt m| ≤ 1 := by
    intro ρ hρ
    have him : |ρ.im| ≤ T := ((L.mem_zeroFinset_iff T ρ).mp hρ).2
    have hlo : -(M : ℝ) - 1 < ρ.im := by linarith [(abs_le.mp him).1]
    have hhi : ρ.im < (M : ℝ) + 1 := by linarith [(abs_le.mp him).2]
    set m : ℕ := ⌊ρ.im + (M : ℝ) + 1⌋₊
    have harg_nn : 0 ≤ ρ.im + (M : ℝ) + 1 := by linarith
    have hm_le : (m : ℝ) ≤ ρ.im + (M : ℝ) + 1 := Nat.floor_le harg_nn
    have hm_gt : ρ.im + (M : ℝ) + 1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_lt_K : m < K := by
      have h1 : (m : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
      exact_mod_cast h1
    refine ⟨m, Finset.mem_range.mpr hm_lt_K, ?_⟩
    dsimp only [tPt]
    rw [abs_le]; constructor <;> linarith
  have hpt : ∀ ρ ∈ L.zeroFinset T,
      (L.zeroOrder ρ : ℝ) ≤
        ∑ m ∈ Finset.range K, 2 * ((L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2)) := by
    intro ρ hρ
    obtain ⟨m, hm, hdist⟩ := hcover ρ hρ
    have hsq : (ρ.im - tPt m) ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hdist 2
      rwa [sq_abs, one_pow] at h
    have hden_le : 1 + (ρ.im - tPt m) ^ 2 ≤ 2 := by linarith
    have hterm : (L.zeroOrder ρ : ℝ) ≤ 2 * ((L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (L.zeroOrder ρ)]
    exact hterm.trans (Finset.single_le_sum
      (f := fun j => 2 * ((L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt j) ^ 2)))
      (fun _ _ => by positivity) hm)
  have hsum_m : ∀ m ∈ Finset.range K,
      ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2) ≤
        C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|tPt m| + 2)) := by
    intro m _
    obtain ⟨hs, htsum⟩ := hCZ L (tPt m)
    let F : Finset (MeromorphicOn.divisor L.data.entireCompletion Set.univ).support :=
      (L.zeroFinset T).attach.image fun ⟨ρ, hρ⟩ =>
        ⟨ρ, by
          have h0 := ((L.mem_zeroFinset_iff T ρ).mp hρ).1
          have ho := (L.zeroOrder_ne_zero_iff ρ).mpr h0
          rw [Function.mem_support]; intro hd
          simp [StandardLData.zeroOrder_eq_toNat, hd] at ho⟩
    have hsum_eq : ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2) =
        ∑ ρ ∈ F, (L.zeroOrder ρ : ℝ) / (1 + (tPt m - (ρ : ℂ).im) ^ 2) := by
      dsimp only [F]
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (Subtype.mk.inj h))]
      have hsq_eq : ∀ ρ : ℂ, (ρ.im - tPt m) ^ 2 = (tPt m - ρ.im) ^ 2 := fun ρ => by ring
      simp_rw [hsq_eq]
      exact (Finset.sum_attach (L.zeroFinset T)
        (fun ρ => (L.zeroOrder ρ : ℝ) / (1 + (tPt m - ρ.im) ^ 2))).symm
    rw [hsum_eq]
    exact (hs.sum_le_tsum F (fun _ _ => by positivity)).trans htsum
  have ht_le : ∀ m ∈ Finset.range K, Real.log (|tPt m| + 2) ≤ 2 * Real.log (T + 2) := by
    intro m hm
    have hm_lt : m < 2 * M + 2 := Finset.mem_range.mp hm
    have habs : |tPt m| ≤ T + 1 := by
      dsimp only [tPt]
      rw [abs_le]
      have hm_le_r : (m : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * M + 1)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsq_le : |tPt m| + 2 ≤ (T + 2) ^ 2 := by nlinarith
    calc Real.log (|tPt m| + 2) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log (by positivity) hsq_le
      _ = 2 * Real.log (T + 2) := by rw [Real.log_pow]; norm_num
  have hK_le : (K : ℝ) ≤ 4 * T := by dsimp only [K]; push_cast; linarith
  have hlogN_nn : 0 ≤ Real.log (L.data.conductor : ℕ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr L.data.conductor.pos)
  have hlogT_nn : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  calc ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ)
      ≤ ∑ ρ ∈ L.zeroFinset T,
          ∑ m ∈ Finset.range K, 2 * ((L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2)) :=
        Finset.sum_le_sum hpt
    _ = ∑ m ∈ Finset.range K,
          2 * ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _m ∈ Finset.range K,
          4 * C_Z * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 := hsum_m m hm
        have h2 := ht_le m hm
        have hdeg_nn : (0 : ℝ) ≤ (L.data.degree : ℝ) := Nat.cast_nonneg _
        have h3 : Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (|tPt m| + 2) ≤
            2 * (Real.log (L.data.conductor : ℕ) + (L.data.degree : ℝ) * Real.log (T + 2)) := by
          nlinarith
        calc 2 * ∑ ρ ∈ L.zeroFinset T, (L.zeroOrder ρ : ℝ) / (1 + (ρ.im - tPt m) ^ 2)
            ≤ 2 * (C_Z * (Real.log (L.data.conductor : ℕ) +
                (L.data.degree : ℝ) * Real.log (|tPt m| + 2))) := by linarith
          _ ≤ 2 * (C_Z * (2 * (Real.log (L.data.conductor : ℕ) +
                (L.data.degree : ℝ) * Real.log (T + 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCZ_pos.le) (by norm_num)
          _ = 4 * C_Z * (Real.log (L.data.conductor : ℕ) +
                (L.data.degree : ℝ) * Real.log (T + 2)) := by ring
    _ = (K : ℝ) * (4 * C_Z * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (T + 2))) := by simp
    _ ≤ (4 * T) * (4 * C_Z * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (T + 2))) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 16 * C_Z * T * (Real.log (L.data.conductor : ℕ) +
          (L.data.degree : ℝ) * Real.log (T + 2)) := by ring

/-- Upper bound `η * ∑'_m Λ m * m ^ (-(1 + η)) ≤ C_ζ` for `0 < η ≤ 1`, obtained directly from
`StandardLData.exists_re_negLogDerivL_le` applied to the principal character modulo `1`. -/
private lemma exists_eta_mul_tsum_vonMangoldt_le :
    ∃ C_ζ : ℝ, 0 < C_ζ ∧
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        Summable (fun m : ℕ => Λ m * (m : ℝ) ^ (-(1 + η))) ∧
        η * (∑' m : ℕ, Λ m * (m : ℝ) ^ (-(1 + η))) ≤ C_ζ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := StandardLData.exists_re_negLogDerivL_le
  refine ⟨1 + C₀, by positivity, fun {η} hη hη1 => ?_⟩
  let L₁ : StandardLData := dirichletPrimLData (1 : DirichletCharacter ℂ 1)
  have hs1 : (1 : ℝ) < ((1 + η : ℝ) : ℂ).re := by simp [hη]
  have hs2 : ((1 + η : ℝ) : ℂ).re ≤ 2 := by simp; linarith
  have hΛ : LSeriesSummable (fun m : ℕ => (Λ m : ℂ)) ((1 + η : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hterm_eq : ∀ m : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((1 + η : ℝ) : ℂ) m‖ =
      Λ m * (m : ℝ) ^ (-(1 + η)) := by
    intro m
    by_cases hm : m = 0
    · simp [LSeries.term, hm]
    · rw [LSeries.term_of_ne_zero hm, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm),
        Complex.ofReal_re, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg m)]
  have hsum : Summable (fun m : ℕ => Λ m * (m : ℝ) ^ (-(1 + η))) :=
    hΛ.norm.congr hterm_eq
  refine ⟨hsum, ?_⟩
  have hL_eq : (negLogDerivL L₁.data ((1 + η : ℝ) : ℂ)).re =
      ∑' m : ℕ, Λ m * (m : ℝ) ^ (-(1 + η)) := by
    rw [L₁.negLogDerivL_eq_LSeries _ hs1]
    have hcoeff : ∀ m : ℕ, L₁.vonMangoldtCoeff m = (Λ m : ℂ) := by
      intro m
      rw [dirichletPrimLData_vonMangoldtCoeff]
      have hc1 : (1 : DirichletCharacter ℂ 1).conductor = 1 := DirichletCharacter.conductor_one
      have hprim1 : (1 : DirichletCharacter ℂ 1).primitiveCharacter = 1 :=
        DirichletCharacter.primitiveCharacter_one
      have htr : ∀ (q : ℕ) [NeZero q], q = 1 → ((1 : DirichletCharacter ℂ q) m : ℂ) = 1 := by
        rintro q _ rfl; simp [MulChar.one_apply (isUnit_of_subsingleton _)]
      have hval : (1 : DirichletCharacter ℂ 1).primitiveCharacter m = 1 := by
        rw [hprim1]
        let _ : NeZero (1 : DirichletCharacter ℂ 1).conductor :=
          ⟨DirichletCharacter.conductor_ne_zero _⟩
        exact htr _ hc1
      rw [hval, one_mul]
    have hls : LSeries L₁.vonMangoldtCoeff ((1 + η : ℝ) : ℂ) =
        ∑' m : ℕ, ((Λ m * (m : ℝ) ^ (-(1 + η)) : ℝ) : ℂ) := by
      rw [LSeries]
      congr 1; funext m
      by_cases hm : m = 0
      · simp [LSeries.term, hm]
      · simp only [LSeries.term, hm, ↓reduceIte, hcoeff]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow hm_pos.le, ← Complex.ofReal_mul]
    rw [hls, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hb := hC₀ L₁ hs1 hs2 ∅
  simp only [Finset.sum_empty, sub_zero, Complex.ofReal_im, abs_zero, zero_add] at hb
  have hpo : (L₁.poleOrderAtOne : ℝ) = 1 := by
    simp [L₁, dirichletPrimLData_poleOrderAtOne]
  have hdeg : (L₁.data.degree : ℝ) = 1 := by simp [L₁, dirichletPrimLData_degree]
  have hcond : (L₁.data.conductor : ℕ) = 1 := by
    simp [L₁, dirichletPrimLData_conductor, DirichletCharacter.conductor_one]
  have hinv : ((((1 + η : ℝ) : ℂ) - 1)⁻¹).re = η⁻¹ := by
    have : ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hL_eq, hpo, hdeg, hcond, hinv, one_mul, one_mul, Nat.cast_one, Real.log_one, zero_add] at hb
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hmul := mul_le_mul_of_nonneg_left hb hη.le
  rw [mul_add, mul_inv_cancel₀ hη.ne'] at hmul
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm_le : η * (C₀ * Real.log 2) ≤ C₀ := by
    calc η * (C₀ * Real.log 2) ≤ 1 * (C₀ * 1) :=
          mul_le_mul hη1 (mul_le_mul_of_nonneg_left hlog2_le1 hC₀_pos.le)
            (by positivity) zero_le_one
      _ = C₀ := by ring
  linarith

/-! ### 2. Prime-window detection via Turán's second main theorem -/

/-- Prime polynomial coefficient at index `k`:
`c_k(p) = η ^ (k + 1) * (log p) ^ (k + 1) / k! * p ^ (-(1 + η))`. -/
@[expose] noncomputable def densityPrimeCoeff (η : ℝ) (k p : ℕ) : ℂ :=
  ((η ^ (k + 1) * ((Real.log (p : ℝ)) ^ (k + 1) / (k.factorial : ℝ)) *
    (p : ℝ) ^ (-(1 + η)) : ℝ) : ℂ)

/-- Explicit formula for `densityPrimeCoeff η k p`. -/
theorem densityPrimeCoeff_eq (η : ℝ) (k p : ℕ) :
    densityPrimeCoeff η k p =
      ((η ^ (k + 1) * ((Real.log (p : ℝ)) ^ (k + 1) / (k.factorial : ℝ)) *
        (p : ℝ) ^ (-(1 + η)) : ℝ) : ℂ) :=
  rfl

/-- Elementary large-prime tail bound: for `u ≥ 20 * k` and `k ≥ 1`,
`(u ^ k / k!) * exp (-3 * u / 4) ≤ (1 / 10) ^ k`. -/
private lemma large_prime_factor_le {u : ℝ} {k : ℕ} (_hk : 1 ≤ k) (hu : 20 * (k : ℝ) ≤ u) :
    (u ^ k / (k.factorial : ℝ)) * Real.exp (-(3 / 4 : ℝ) * u) ≤ (1 / 10 : ℝ) ^ k := by
  have hu_nn : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hhalf : ((u / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-(u / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact Real.pow_div_factorial_le_exp (u / 2) (by linarith) k
  have hquarter : Real.exp (-(u / 4)) ≤ (Real.exp (-5)) ^ k := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2e5 : 2 * Real.exp (-5) ≤ 1 / 10 := by
    rw [Real.exp_neg]
    have he5 : (20 : ℝ) ≤ Real.exp 5 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (20 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he2 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos 5) (by norm_num)]
    linarith
  have hsplit : (u ^ k / (k.factorial : ℝ)) * Real.exp (-(3 / 4 : ℝ) * u) =
      (((u / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-(u / 2))) *
        ((2 : ℝ) ^ k * Real.exp (-(u / 4))) := by
    have hexp : Real.exp (-(3 / 4 : ℝ) * u) = Real.exp (-(u / 2)) * Real.exp (-(u / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : (2 : ℝ) ^ k * (u / 2) ^ k = u ^ k := by rw [← mul_pow]; congr 1; ring
    rw [hexp]; linear_combination (Real.exp (-(u / 2)) * Real.exp (-(u / 4)) / (k.factorial : ℝ)) *
      hpow.symm
  rw [hsplit]
  calc (((u / 2) ^ k / (k.factorial : ℝ)) * Real.exp (-(u / 2))) *
          ((2 : ℝ) ^ k * Real.exp (-(u / 4)))
      ≤ 1 * ((2 : ℝ) ^ k * (Real.exp (-5)) ^ k) :=
        mul_le_mul hhalf (mul_le_mul_of_nonneg_left hquarter (by positivity))
          (by positivity) zero_le_one
    _ = (2 * Real.exp (-5)) ^ k := by rw [one_mul, ← mul_pow]
    _ ≤ (1 / 10 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2e5 k

/-- Prime-window truncation error for the normalized `k`-th derivative of `-L'/L` at
`s₀ = 1 + η + i * t`, bounding non-prime powers, small primes `< X₁`, and large primes `> X₂`. -/
private lemma turan_prime_window_tail_le {C_ζ : ℝ} (_hCζ_pos : 0 < C_ζ)
    (hCζ : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      Summable (fun m : ℕ => Λ m * (m : ℝ) ^ (-(1 + η))) ∧
      η * (∑' m : ℕ, Λ m * (m : ℝ) ^ (-(1 + η))) ≤ C_ζ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {η t : ℝ} (hη_pos : 0 < η) (hη_le40 : η ≤ 1 / 40)
    {K M k : ℕ} (hk_pos : 1 ≤ k) (hk_ge_K : K ≤ k) (hk_le_hi : k ≤ K + M - 1)
    (hX₁_gt_N : (N : ℝ) < Real.exp ((K : ℝ) / (30 * η))) :
    let L := dirichletPrimLData χ
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
    let X₁ : ℝ := Real.exp ((K : ℝ) / (30 * η))
    let X₂ : ℝ := Real.exp (20 * ((K + M : ℕ) : ℝ) / η)
    let S : Finset ℕ := (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime
    ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (negLogDerivL L.data) s₀) -
      ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      (20 + 5 * C_ζ) * (1 / 10 : ℝ) ^ k := by
  intro L s₀ X₁ X₂ S
  have hN1 : 1 ≤ N := NeZero.one_le
  have hdeg1 : (L.data.degree : ℝ) = 1 := by simp [L, dirichletPrimLData_degree]
  have hs₀_re : s₀.re = 1 + η := by
    dsimp only [s₀]; rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  rw [iteratedDeriv_negLogDerivL_eq_LSeries L k hs₀_gt1]
  let fullTerm : ℕ → ℂ := fun m =>
    (η : ℂ) ^ (k + 1) * ((k.factorial : ℂ)⁻¹ *
      LSeries.term (LSeries.logMul^[k] L.vonMangoldtCoeff) s₀ m)
  have hsum_log : LSeriesSummable (LSeries.logMul^[k] L.vonMangoldtCoeff) s₀ := by
    have habs : LSeries.abscissaOfAbsConv L.vonMangoldtCoeff < s₀.re :=
      lt_of_le_of_lt (abscissaOfAbsConv_le_one_of_norm_le_mul_vonMangoldt
        (Nat.cast_nonneg _) L.norm_vonMangoldtCoeff_le) (by exact_mod_cast hs₀_gt1)
    have habs_k : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] L.vonMangoldtCoeff) < s₀.re := by
      rwa [LSeries.abscissaOfAbsConv_logPowMul]
    exact LSeriesSummable_of_abscissaOfAbsConv_lt_re habs_k
  have hsum_full : Summable fullTerm := (hsum_log.mul_left _).mul_left _
  have hfull_eq : (η : ℂ) ^ (k + 1) * ((k.factorial : ℂ)⁻¹ *
      LSeries (LSeries.logMul^[k] L.vonMangoldtCoeff) s₀) = ∑' m : ℕ, fullTerm m := by
    rw [LSeries, ← tsum_mul_left, ← tsum_mul_left]
  have hS_match : ∀ p ∈ S,
      fullTerm p = densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I) := by
    intro p hp
    obtain ⟨hpIcc, hp_p⟩ := Finset.mem_filter.mp hp
    have hp_ne : p ≠ 0 := hp_p.ne_zero
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_p.pos
    have hp_gt_N : (N : ℝ) < (p : ℝ) :=
      lt_of_lt_of_le hX₁_gt_N
        ((Nat.le_ceil X₁).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hpIcc).1))
    have hp_cop : Nat.Coprime p N := by
      refine hp_p.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hN1 hdvd)
      linarith
    have hχ_eq : (χ.primitiveCharacter p : ℂ) = χ p := by
      have hch := DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)
      have h1 := congrFun (congrArg DFunLike.coe hch) ((p : ℤ) : ZMod N)
      have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.conductor_dvd_level
        (χ := χ.primitiveCharacter) (Nat.isCoprime_iff_coprime.mpr hp_cop)
      simpa only [Int.cast_natCast] using (h1.symm.trans h2).symm
    dsimp only [fullTerm, densityPrimeCoeff]
    simp only [LSeries.term, hp_ne, ↓reduceIte, logMul_iterate_apply, L,
      dirichletPrimLData_vonMangoldtCoeff, hχ_eq, vonMangoldt_apply_prime hp_p]
    have hlogC : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_log hp_pos.le).symm
    have hcpow : ((p : ℂ) ^ s₀)⁻¹ =
        (((p : ℝ) ^ (-(1 + η)) : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * I) := by
      have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      rw [← Complex.cpow_neg, show -s₀ = ((-(1 + η) : ℝ) : ℂ) + (-(t : ℂ) * I) by
        dsimp only [s₀]; push_cast; ring,
        Complex.cpow_add _ _ hpC, ← Complex.ofReal_natCast, Complex.ofReal_cpow hp_pos.le]
    rw [hlogC, div_eq_mul_inv, hcpow]
    push_cast; rw [pow_succ']; ring
  let remTerm : ℕ → ℂ := fun m => if m ∈ S then 0 else fullTerm m
  have hS_tsum : ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I) =
      ∑' m : ℕ, if m ∈ S then fullTerm m else 0 := by
    rw [tsum_eq_sum (s := S) (fun m hm => by simp [hm])]
    exact Finset.sum_congr rfl fun p hp => by simp [hp, hS_match p hp]
  have hsum_in : Summable (fun m : ℕ => if m ∈ S then fullTerm m else 0) :=
    summable_of_ne_finset_zero (s := S) (fun _ hm => by simp [hm])
  have hrem_eq : (η : ℂ) ^ (k + 1) * ((k.factorial : ℂ)⁻¹ *
        LSeries (LSeries.logMul^[k] L.vonMangoldtCoeff) s₀) -
      ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I) =
      ∑' m : ℕ, remTerm m := by
    rw [hfull_eq, hS_tsum, ← hsum_full.tsum_sub hsum_in]
    congr 1; funext m; dsimp only [remTerm]; split_ifs <;> ring
  rw [hrem_eq]
  -- Majorize `‖remTerm m‖` by `nonPrime m + smallPrime m + largePrime m`.
  let majNP : ℕ → ℝ := fun m => if m.Prime then 0
    else η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
      (m : ℝ) ^ (-(1 + η)))
  let majSm : ℕ → ℝ := fun m => (1 / 10 : ℝ) ^ k * (η * (Λ m * (m : ℝ) ^ (-(1 + η))))
  let majLg : ℕ → ℝ := fun m =>
    (1 / 10 : ℝ) ^ k * (4 * ((η / 4) * (Λ m * (m : ℝ) ^ (-(1 + η / 4)))))
  have hNP := tsum_nonprime_deriv_le hη_pos hη_le40 k
  have hSm_base := hCζ hη_pos (by linarith)
  have hLg_base := hCζ (by positivity : 0 < η / 4) (by linarith)
  have hsum_maj : Summable (fun m => majNP m + majSm m + majLg m) :=
    (hNP.1.add ((hSm_base.1.mul_left η).mul_left _)).add
      (((hLg_base.1.mul_left (η / 4)).mul_left 4).mul_left _)
  have hpt_le : ∀ m : ℕ, ‖remTerm m‖ ≤ majNP m + majSm m + majLg m := by
    intro m
    have hnn_all : 0 ≤ majNP m ∧ 0 ≤ majSm m ∧ 0 ≤ majLg m := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [majNP]; split_ifs
        · exact le_rfl
        · by_cases hm0 : m = 0
          · simp [hm0]
          · have := Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)); positivity
      · dsimp only [majSm]; have := vonMangoldt_nonneg (n := m); positivity
      · dsimp only [majLg]; have := vonMangoldt_nonneg (n := m); positivity
    dsimp only [remTerm]
    split_ifs with hmS
    · rw [norm_zero]; linarith
    · by_cases hm0 : m = 0
      · subst hm0; simp [fullTerm, LSeries.term]; linarith
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hm1)
        have hfull_norm : ‖fullTerm m‖ ≤
            η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
              (m : ℝ) ^ (-(1 + η))) := by
          dsimp only [fullTerm]
          simp only [LSeries.term, hm0, ↓reduceIte, logMul_iterate_apply]
          have hlogC : Complex.log (m : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) :=
            (Complex.ofReal_log hm_pos.le).symm
          have hcoeff_bd : ‖L.vonMangoldtCoeff m‖ ≤ Λ m := by
            have h1 := L.norm_vonMangoldtCoeff_le m
            rw [hdeg1, one_mul] at h1; exact h1
          rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_inv, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos, Complex.norm_natCast,
            hlogC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
            Complex.norm_natCast_cpow_of_pos hm1, hs₀_re]
          have h1 : η ^ (k + 1) * ((k.factorial : ℝ)⁻¹ *
              ((Real.log (m : ℝ)) ^ k * ‖L.vonMangoldtCoeff m‖ / (m : ℝ) ^ (1 + η))) ≤
              η ^ (k + 1) * ((k.factorial : ℝ)⁻¹ *
                ((Real.log (m : ℝ)) ^ k * Λ m / (m : ℝ) ^ (1 + η))) := by gcongr
          refine h1.trans_eq ?_
          rw [Real.rpow_neg hm_pos.le]; ring
        by_cases hmp : m.Prime
        · have hnot_Icc : ¬ (⌈X₁⌉₊ ≤ m ∧ m ≤ ⌊X₂⌋₊) := fun h =>
            hmS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hmp⟩)
          by_cases hsm : m < ⌈X₁⌉₊
          · have hm_lt_X1 : (m : ℝ) < X₁ := Nat.lt_ceil.mp hsm
            have hu_le : η * Real.log (m : ℝ) ≤ (k : ℝ) / 30 := by
              have h1 : Real.log (m : ℝ) ≤ (K : ℝ) / (30 * η) := by
                calc Real.log (m : ℝ) ≤ Real.log X₁ := Real.log_le_log hm_pos hm_lt_X1.le
                  _ = (K : ℝ) / (30 * η) := Real.log_exp _
              have h2 := mul_le_mul_of_nonneg_left h1 hη_pos.le
              have h3 : η * ((K : ℝ) / (30 * η)) = (K : ℝ) / 30 := by field_simp [hη_pos.ne']
              have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_K
              linarith
            have hfac := pow_div_factorial_le_one_tenth_pow (by positivity) hk_pos hu_le
            have hle_sm : η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                (m : ℝ) ^ (-(1 + η))) ≤ majSm m := by
              dsimp only [majSm]
              have hrew : η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                  (m : ℝ) ^ (-(1 + η))) =
                  ((η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                    (η * (Λ m * (m : ℝ) ^ (-(1 + η)))) := by rw [pow_succ', mul_pow]; ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hfac
                (mul_nonneg hη_pos.le (mul_nonneg vonMangoldt_nonneg (by positivity)))
            linarith
          · have hlg : ⌊X₂⌋₊ < m := by omega
            have hX2_lt : X₂ < (m : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hlg
            have hu_ge : 20 * (k : ℝ) ≤ η * Real.log (m : ℝ) := by
              have h1 : 20 * ((K + M : ℕ) : ℝ) / η ≤ Real.log (m : ℝ) := by
                calc 20 * ((K + M : ℕ) : ℝ) / η = Real.log X₂ := (Real.log_exp _).symm
                  _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos _) hX2_lt.le
              have h2 := mul_le_mul_of_nonneg_left h1 hη_pos.le
              have h3 : η * (20 * ((K + M : ℕ) : ℝ) / η) = 20 * ((K + M : ℕ) : ℝ) := by
                field_simp [hη_pos.ne']
              have hk_le' : (k : ℝ) ≤ ((K + M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              linarith
            have hfac := large_prime_factor_le hk_pos hu_ge
            have hle_lg : η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                (m : ℝ) ^ (-(1 + η))) ≤ majLg m := by
              dsimp only [majLg]
              have hpow_split : (m : ℝ) ^ (-(1 + η)) =
                  Real.exp (-(3 / 4 : ℝ) * (η * Real.log (m : ℝ))) * (m : ℝ) ^ (-(1 +
                    η / 4)) := by
                rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
                congr 1; ring
              have hrew : η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                  (m : ℝ) ^ (-(1 + η))) =
                  (((η * Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
                    Real.exp (-(3 / 4 : ℝ) * (η * Real.log (m : ℝ)))) *
                  (4 * ((η / 4) * (Λ m * (m : ℝ) ^ (-(1 + η / 4))))) := by
                rw [hpow_split, pow_succ', mul_pow]; ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right hfac
                (by have := vonMangoldt_nonneg (n := m); positivity)
            linarith
        · have hnp_eq : majNP m =
          η ^ (k + 1) * (Λ m * ((Real.log (m : ℝ)) ^ k / (k.factorial : ℝ)) *
              (m : ℝ) ^ (-(1 + η))) := by simp [majNP, hmp]
          linarith
  have hsum_rem : Summable (fun m => ‖remTerm m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hsum_maj
  calc ‖∑' m : ℕ, remTerm m‖
      ≤ ∑' m : ℕ, ‖remTerm m‖ := norm_tsum_le_tsum_norm hsum_rem
    _ ≤ ∑' m : ℕ, (majNP m + majSm m + majLg m) :=
        Summable.tsum_le_tsum hpt_le hsum_rem hsum_maj
    _ = (∑' m : ℕ, majNP m) + (∑' m : ℕ, majSm m) + (∑' m : ℕ, majLg m) := by
        rw [((hNP.1).add ((hSm_base.1.mul_left η).mul_left _)).tsum_add
          (((hLg_base.1.mul_left (η / 4)).mul_left 4).mul_left _),
          hNP.1.tsum_add ((hSm_base.1.mul_left η).mul_left _)]
    _ ≤ 20 * (1 / 10 : ℝ) ^ k + (1 / 10 : ℝ) ^ k * C_ζ + (1 / 10 : ℝ) ^ k * (4 * C_ζ) := by
        have h1 : ∑' m : ℕ, majSm m ≤ (1 / 10 : ℝ) ^ k * C_ζ := by
          dsimp only [majSm]; rw [tsum_mul_left, tsum_mul_left]
          exact mul_le_mul_of_nonneg_left hSm_base.2 (by positivity)
        have h2 : ∑' m : ℕ, majLg m ≤ (1 / 10 : ℝ) ^ k * (4 * C_ζ) := by
          dsimp only [majLg]; rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLg_base.2 (by norm_num)) (by positivity)
        linarith [hNP.2]
    _ = (20 + 5 * C_ζ) * (1 / 10 : ℝ) ^ k := by ring

/-- Helper for `exists_prime_window_turan_detect`: Turán lower bound on the local zero sum. -/
private lemma turan_detect_local_zero_sum_ge (L : StandardLData) {t η σ B_base : ℝ}
    {A_mul M K : ℕ} (hη_pos : 0 < η) (hη_eq : η = 10 * (1 - σ))
    (hK_eq : K = A_mul * M)
    (hB_eq : B_base = 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 1))
    {ρ : ℂ} (hρ0 : L.data.entireCompletion ρ = 0) (hρim : ρ.im = t) (hρre : σ ≤ ρ.re)
    (hZcard_le_M : ((L.zeroFinset (|t| + 1)).filter
      (fun w => ‖w - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 20 * η)).card ≤ M) :
    let s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
    let Z_loc : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun w => ‖w - s₀‖ ≤ 20 * η)
    ∃ k ∈ Finset.Icc K (K + M - 1),
      (B_base ^ M)⁻¹ ≤
        ‖∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1)‖ := by
  classical
  intro s₀ Z_loc
  change Z_loc.card ≤ M at hZcard_le_M
  have hstrip := L.re_mem_Ioo_of_zero hρ0
  have hρ_in : ρ ∈ Z_loc := by
    refine Finset.mem_filter.mpr ⟨(L.mem_zeroFinset_iff (|t| + 1) ρ).mpr
      ⟨hρ0, by rw [hρim]; linarith⟩, ?_⟩
    have hsub : ρ - s₀ = -((1 + η - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₀, hρim]
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hstrip.2])]
    linarith
  have hZcard_pos : 1 ≤ Z_loc.card := Finset.card_pos.mpr ⟨ρ, hρ_in⟩
  have hM_pos : 1 ≤ M := hZcard_pos.trans hZcard_le_M
  let eZ : Fin Z_loc.card ≃ Z_loc := (Fintype.equivFinOfCardEq (Fintype.card_coe Z_loc)).symm
  let wVec : Fin Z_loc.card → ℂ := fun j => (η : ℂ) / (s₀ - (eZ j).1)
  have hw_pos : ∀ j : Fin Z_loc.card, 0 < ‖wVec j‖ := fun j => by
    have hw0 := ((L.mem_zeroFinset_iff (|t| + 1) (eZ j).1).mp (Finset.mem_filter.mp (eZ j).2).1).1
    have hw_re := (L.re_mem_Ioo_of_zero hw0).2
    have hne : s₀ - (eZ j).1 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [s₀] at this; linarith
    dsimp only [wVec]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
    exact div_pos hη_pos (norm_pos_iff.mpr hne)
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin Z_loc.card))
    (fun j => ‖wVec j‖) ⟨⟨0, hZcard_pos⟩, Finset.mem_univ _⟩
  set lamMax : ℝ := ‖wVec j_max‖
  have hlamMax_pos : 0 < lamMax := hw_pos j_max
  have hlamMax_ge : (10 / 11 : ℝ) ≤ lamMax := by
    let jρ : Fin Z_loc.card := eZ.symm ⟨ρ, hρ_in⟩
    have h1 : ‖wVec jρ‖ ≤ lamMax := hj_max jρ (Finset.mem_univ _)
    have heq : (eZ jρ).1 = ρ := by simp [jρ]
    have hval : ‖wVec jρ‖ = η / (1 + η - ρ.re) := by
      dsimp only [wVec]; rw [heq]
      have hsub : s₀ - ρ = ((1 + η - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₀, hρim]
      rw [hsub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hη_pos (by linarith [hstrip.2]))]
    rw [hval] at h1
    have h2 : (10 / 11 : ℝ) ≤ η / (1 + η - ρ.re) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hstrip.2])]; linarith
    exact h2.trans h1
  let zVec : Fin Z_loc.card → ℂ := fun j => wVec j / (lamMax : ℂ)
  let bVec : Fin Z_loc.card → ℝ := fun j => (L.zeroOrder (eZ j).1 : ℝ)
  have hz_le1 : ∀ j, ‖zVec j‖ ≤ 1 := fun j => by
    dsimp only [zVec]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamMax_pos]
    exact (div_le_one hlamMax_pos).mpr (hj_max j (Finset.mem_univ _))
  have hz_eq1 : ∃ j₀, ‖zVec j₀‖ = 1 := ⟨j_max, by
    dsimp only [zVec]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamMax_pos,
      div_self hlamMax_pos.ne']⟩
  have hb_ge1 : ∀ j, 1 ≤ bVec j := fun j => by
    have hw0 := ((L.mem_zeroFinset_iff (|t| + 1) (eZ j).1).mp (Finset.mem_filter.mp (eZ j).2).1).1
    dsimp only [bVec]
    exact_mod_cast Nat.pos_of_ne_zero ((L.zeroOrder_ne_zero_iff (eZ j).1).mpr hw0)
  obtain ⟨k_pow, hk_mem, hk_turan⟩ :=
    turan_second_main_theorem hZcard_pos K zVec bVec hz_le1 hz_eq1 hb_ge1
  have hk_lo : K + 1 ≤ k_pow := (Finset.mem_Icc.mp hk_mem).1
  have hk_hi : k_pow ≤ K + Z_loc.card := (Finset.mem_Icc.mp hk_mem).2
  set k : ℕ := k_pow - 1
  have hk_succ : k + 1 = k_pow := by omega
  refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hrew : ∑ j : Fin Z_loc.card, (bVec j : ℂ) * zVec j ^ (k + 1) =
      ((lamMax : ℂ) ^ (k + 1))⁻¹ *
        ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1) := by
    have h1 : ∑ j : Fin Z_loc.card, (bVec j : ℂ) * zVec j ^ (k + 1) =
        ((lamMax : ℂ) ^ (k + 1))⁻¹ *
          ∑ j : Fin Z_loc.card, (bVec j : ℂ) * wVec j ^ (k + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [zVec]; rw [div_pow]; ring
    rw [h1]; congr 1
    rw [Fintype.sum_equiv eZ (fun j => (bVec j : ℂ) * wVec j ^ (k + 1))
      (fun w : Z_loc => (L.zeroOrder w.1 : ℂ) * ((η : ℂ) / (s₀ - w.1)) ^ (k + 1))
      (fun j => by simp [bVec, wVec])]
    exact Finset.sum_coe_sort Z_loc
      (fun w => (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1))
  rw [← hk_succ] at hk_turan
  rw [hrew, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hlamMax_pos] at hk_turan
  have hmono := turan_factor_antitone (K := K) hZcard_pos hZcard_le_M
  have h3 := mul_le_mul_of_nonneg_left hk_turan (by positivity : 0 ≤ lamMax ^ (k + 1))
  rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hlamMax_pos _).ne', one_mul] at h3
  have hlam_pow : (10 / 11 : ℝ) ^ ((A_mul + 1) * M) ≤ lamMax ^ (k + 1) := by
    have hk1_le : k + 1 ≤ (A_mul + 1) * M := by
      have : k + 1 ≤ K + M := by omega
      rw [hK_eq] at this; nlinarith
    calc (10 / 11 : ℝ) ^ ((A_mul + 1) * M) ≤ (10 / 11 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1_le
      _ ≤ lamMax ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hlamMax_ge _
  have hB_eq' : (B_base ^ M)⁻¹ =
      (10 / 11 : ℝ) ^ ((A_mul + 1) * M) *
        ((M : ℝ) / (12 * Real.exp 2 * ((K : ℝ) + M))) ^ M := by
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
    have hK_r : (K : ℝ) + (M : ℝ) = ((A_mul : ℝ) + 1) * (M : ℝ) := by
      rw [hK_eq]; push_cast; ring
    rw [hK_r, pow_mul, ← mul_pow, ← inv_pow]
    congr 1
    rw [hB_eq]
    have h1011 : ((11 / 10 : ℝ) ^ (A_mul + 1))⁻¹ = (10 / 11 : ℝ) ^ (A_mul + 1) := by
      rw [← inv_pow]; congr 1; norm_num
    rw [mul_inv, h1011]
    field_simp [hM_ne, (Real.exp_pos 2).ne', (show (0 : ℝ) < (A_mul : ℝ) + 1 by positivity).ne']
  rw [hB_eq']
  exact (mul_le_mul hlam_pow hmono (by positivity) (by positivity)).trans h3

/-- Helper for `exists_prime_window_turan_detect`: algebraic bound comparing the total derivative
and prime-window tail errors against `(2 * B_base ^ M)⁻¹`. -/
private lemma turan_detect_err_small {c₀ C_D C_ζ C_err B_base lam : ℝ} {A_mul M k : ℕ}
    (hc₀ : 0 < c₀) (hCζ_pos : 0 < C_ζ) (hCerr_pos : 0 < C_err)
    (hCerr_eq : C_err = C_D * (30 + 1 / c₀) + (21 + 5 * C_ζ) / c₀)
    (hA2000 : 2000 ≤ A_mul)
    (hA_ge_ceil : ⌈60 * Real.exp 2 * (C_err + 1)⌉₊ + 10 ≤ A_mul)
    (hB_eq : B_base = 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 1))
    (hBbase_gt2 : 2 < B_base)
    (hM_pos : 1 ≤ M) (hlam_ge : c₀ ≤ lam) (hlam_le_M : lam ≤ (M : ℝ))
    (hk_ge_K : A_mul * M ≤ k) :
    (C_D * (30 + 1 / c₀) + 1 / c₀) * lam * (1 / 10 : ℝ) ^ k +
      (20 + 5 * C_ζ) * (1 / 10 : ℝ) ^ k ≤ (2 * B_base ^ M)⁻¹ := by
  have h1 : (20 + 5 * C_ζ) ≤ ((20 + 5 * C_ζ) / c₀) * lam := by
    have : (1 : ℝ) ≤ lam / c₀ := (one_le_div hc₀).mpr hlam_ge
    have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 20 + 5 * C_ζ)
    linarith [show (20 + 5 * C_ζ) * (lam / c₀) = ((20 + 5 * C_ζ) / c₀) * lam by ring]
  have htot_err : (C_D * (30 + 1 / c₀) + 1 / c₀) * lam * (1 / 10 : ℝ) ^ k +
      (20 + 5 * C_ζ) * (1 / 10 : ℝ) ^ k ≤ C_err * (M : ℝ) * (1 / 10 : ℝ) ^ (A_mul * M) := by
    have hpow : (1 / 10 : ℝ) ^ k ≤ (1 / 10 : ℝ) ^ (A_mul * M) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge_K
    have hC_sum : (C_D * (30 + 1 / c₀) + 1 / c₀) * lam + (20 + 5 * C_ζ) ≤ C_err * (M : ℝ) := by
      have hstep : (C_D * (30 + 1 / c₀) + 1 / c₀) * lam + ((20 + 5 * C_ζ) / c₀) * lam =
          (C_D * (30 + 1 / c₀) + (21 + 5 * C_ζ) / c₀) * lam := by ring
      rw [hCerr_eq] at hCerr_pos ⊢
      nlinarith
    calc _ = ((C_D * (30 + 1 / c₀) + 1 / c₀) * lam + (20 + 5 * C_ζ)) * (1 / 10 : ℝ) ^ k := by ring
      _ ≤ (C_err * (M : ℝ)) * (1 / 10 : ℝ) ^ (A_mul * M) :=
          mul_le_mul hC_sum hpow (by positivity) (by positivity)
  have hkey : 2 * C_err * (M : ℝ) * B_base ^ M ≤ (10 : ℝ) ^ (A_mul * M) := by
    have hM_le_2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
    have hA_ge : 60 * Real.exp 2 * (C_err + 1) ≤ (A_mul : ℝ) := by
      have h2 : (⌈60 * Real.exp 2 * (C_err + 1)⌉₊ : ℝ) + 10 ≤ (A_mul : ℝ) := by
        exact_mod_cast hA_ge_ceil
      linarith [Nat.le_ceil (60 * Real.exp 2 * (C_err + 1))]
    have hA_le_4A : (A_mul : ℝ) ≤ (4 : ℝ) ^ A_mul := by
      have h1' : A_mul ≤ 2 ^ A_mul := Nat.lt_two_pow_self.le
      have h2 : (2 : ℝ) ^ A_mul ≤ (4 : ℝ) ^ A_mul :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact (Nat.cast_le.mpr h1').trans (by exact_mod_cast h2)
    have hA1_le_2A : (A_mul : ℝ) + 1 ≤ (2 : ℝ) ^ A_mul := by
      have h1' : ∀ m : ℕ, 2 ≤ m → m + 1 ≤ 2 ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ n _ ih =>
            rw [pow_succ]
            have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
            linarith
      exact_mod_cast h1' A_mul (by omega)
    have hbase_le : 4 * (C_err + 1) * B_base ≤ (10 : ℝ) ^ A_mul := by
      have hpref : 4 * (C_err + 1) * (12 * Real.exp 2 * (11 / 10 : ℝ)) ≤ (4 : ℝ) ^ A_mul := by
        have : 4 * (C_err + 1) * (12 * Real.exp 2 * (11 / 10 : ℝ)) ≤
            60 * Real.exp 2 * (C_err + 1) := by nlinarith [Real.exp_pos 2]
        linarith
      have hrew : 4 * (C_err + 1) * B_base =
          (4 * (C_err + 1) * (12 * Real.exp 2 * (11 / 10 : ℝ))) *
            (((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ A_mul) := by
        rw [hB_eq, pow_succ]; ring
      rw [hrew]
      calc (4 * (C_err + 1) * (12 * Real.exp 2 * (11 / 10 : ℝ))) *
            (((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ A_mul)
          ≤ (4 : ℝ) ^ A_mul * ((2 : ℝ) ^ A_mul * (11 / 10 : ℝ) ^ A_mul) :=
            mul_le_mul hpref (mul_le_mul_of_nonneg_right hA1_le_2A (by positivity))
              (by positivity) (by positivity)
        _ = (88 / 10 : ℝ) ^ A_mul := by
            rw [← mul_pow, ← mul_pow]; congr 1; norm_num
        _ ≤ (10 : ℝ) ^ A_mul := pow_le_pow_left₀ (by norm_num) (by norm_num) A_mul
    calc 2 * C_err * (M : ℝ) * B_base ^ M
        ≤ (2 * C_err) * (2 : ℝ) ^ M * B_base ^ M := by gcongr
      _ ≤ (4 * (C_err + 1)) ^ M * B_base ^ M := by
          have h1' : 2 * C_err * (2 : ℝ) ^ M ≤ (4 * (C_err + 1)) ^ M := by
            have h2M : (2 : ℝ) ^ M * (2 * (C_err + 1)) ^ M = (4 * (C_err + 1)) ^ M := by
              rw [← mul_pow]; congr 1; ring
            have hpow1 : 2 * C_err ≤ (2 * (C_err + 1)) ^ M := by
              have hbase : 2 * (C_err + 1) ≤ (2 * (C_err + 1)) ^ M :=
                le_self_pow₀ (by linarith) (by omega)
              linarith
            rw [← h2M, mul_comm (2 * C_err)]
            exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
          exact mul_le_mul_of_nonneg_right h1' (by positivity)
      _ = (4 * (C_err + 1) * B_base) ^ M := (mul_pow _ _ M).symm
      _ ≤ ((10 : ℝ) ^ A_mul) ^ M := pow_le_pow_left₀ (by positivity) hbase_le M
      _ = (10 : ℝ) ^ (A_mul * M) := (pow_mul _ _ _).symm
  refine htot_err.trans ?_
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hmul := div_le_div_of_nonneg_right hkey (by positivity : 0 ≤ 2 * B_base ^ M)
  have hrhs : (10 : ℝ) ^ (A_mul * M) / (2 * B_base ^ M) =
      (2 * B_base ^ M)⁻¹ * (10 : ℝ) ^ (A_mul * M) := by ring
  have hlhs : 2 * C_err * (M : ℝ) * B_base ^ M / (2 * B_base ^ M) = C_err * (M : ℝ) := by
    field_simp [(pow_pos (by linarith : (0 : ℝ) < B_base) M).ne']
  linarith

/-- **Turán prime-window detection**: given `N ≥ 1`, `T ≥ 2`, `c₀ / ℒ ≤ 1 - σ ≤ 1 / 500`,
`λ = (1 - σ) * ℒ`, `η = 10 * (1 - σ)`, every zero `ρ` of `dirichletPrimLData χ` with
`σ ≤ Re ρ`, `|Im ρ| ≤ T`, and `¬ (χ = 1 ∧ |Im ρ| ≤ 10 * η)` produces an index
`k ∈ Finset.Icc K (K + M - 1)` where the prime Dirichlet polynomial over
`S = (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime` has norm at least `(2 * B_base ^ M)⁻¹`. -/
theorem exists_prime_window_turan_detect {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (B_M : ℝ) (A_mul : ℕ) (B_base : ℝ),
      1 ≤ B_M ∧ 2000 ≤ A_mul ∧ 2 < B_base ∧
      ∀ {N : ℕ} [NeZero N] {T σ : ℝ}, 2 ≤ T →
        let ℒ : ℝ := Real.log (N : ℝ) + Real.log T
        c₀ / ℒ ≤ 1 - σ → 1 - σ ≤ 1 / 500 →
        let lam : ℝ := (1 - σ) * ℒ
        let η : ℝ := 10 * (1 - σ)
        let M : ℕ := ⌈B_M * lam⌉₊
        let K : ℕ := A_mul * M
        let X₁ : ℝ := Real.exp ((K : ℝ) / (30 * η))
        let X₂ : ℝ := Real.exp (20 * ((K + M : ℕ) : ℝ) / η)
        let S : Finset ℕ := (Finset.Icc ⌈X₁⌉₊ ⌊X₂⌋₊).filter Nat.Prime
        ∀ (χ : DirichletCharacter ℂ N) (ρ : ℂ),
          (dirichletPrimLData χ).data.entireCompletion ρ = 0 →
          |ρ.im| ≤ T → σ ≤ ρ.re → ¬ (χ = 1 ∧ |ρ.im| ≤ 10 * η) →
          ∃ k ∈ Finset.Icc K (K + M - 1),
            (2 * B_base ^ M)⁻¹ ≤
              ‖∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(ρ.im : ℂ) * I)‖ := by
  classical
  obtain ⟨C_N, hCN_pos, hCN⟩ := StandardLData.exists_local_zero_count_le
  obtain ⟨C_D, hCD_pos, hCD⟩ := StandardLData.exists_iteratedDeriv_negLogDerivL_approx
  obtain ⟨C_ζ, hCζ_pos, hCζ⟩ := exists_eta_mul_tsum_vonMangoldt_le
  set B_M : ℝ := C_N * (630 + 1 / c₀) + 1
  have hBM1 : 1 ≤ B_M := by dsimp only [B_M]; nlinarith [div_pos one_pos hc₀]
  set C_err : ℝ := C_D * (30 + 1 / c₀) + (21 + 5 * C_ζ) / c₀
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; positivity
  set A_mul : ℕ := max 2000 (⌈60 * Real.exp 2 * (C_err + 1)⌉₊ + 10)
  have hA2000 : 2000 ≤ A_mul := le_max_left _ _
  set B_base : ℝ := 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 1)
  have hBbase_gt2 : 2 < B_base := by
    have h1 : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ (A_mul + 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h3 : (2 : ℝ) ≤ (A_mul : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ A_mul + 1)
    dsimp only [B_base]
    calc (2 : ℝ) < 12 * 1 * 2 * 1 := by norm_num
      _ ≤ 12 * Real.exp 2 * ((A_mul : ℝ) + 1) * (11 / 10 : ℝ) ^ (A_mul + 1) := by gcongr
  refine ⟨B_M, A_mul, B_base, hBM1, hA2000, hBbase_gt2, ?_⟩
  intro N _ T σ hT ℒ hlo hhi lam η M K X₁ X₂ S χ ρ hρ0 hρim hρre hnot_pole
  have hN1 : 1 ≤ N := NeZero.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
  have hlogT_ge : (1 / 2 : ℝ) ≤ Real.log T := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT, Real.log_two_gt_d9]
  have hℒ_eq : ℒ = Real.log (N : ℝ) + Real.log T := rfl
  have hℒ_ge : (1 / 2 : ℝ) ≤ ℒ := by linarith
  have hℒ_pos : 0 < ℒ := by linarith
  have hlam_ge : c₀ ≤ lam := (div_le_iff₀ hℒ_pos).mp hlo
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc₀ hlam_ge
  have hη_pos : 0 < η := by dsimp only [η]; nlinarith [div_pos hc₀ hℒ_pos]
  have hη_le40 : η ≤ 1 / 40 := by dsimp only [η]; linarith
  have hηℒ : η * ℒ = 10 * lam := by dsimp only [η, lam]; ring
  set L := dirichletPrimLData χ
  set t : ℝ := ρ.im
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set Z_loc : Finset ℂ := (L.zeroFinset (|t| + 1)).filter (fun w => ‖w - s₀‖ ≤ 20 * η)
  have hlogt_le : Real.log (|t| + 2) ≤ 2 * ℒ := by
    have h1 : |t| + 2 ≤ 2 * T := by dsimp only [t]; linarith
    have h2 : Real.log (|t| + 2) ≤ Real.log 2 + Real.log T := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith
  have hlogcond_le : Real.log (L.data.conductor : ℕ) ≤ Real.log (N : ℝ) := by
    rw [dirichletPrimLData_conductor]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (Nat.cast_le.mpr (Nat.le_of_dvd hN1 χ.conductor_dvd_level))
  have hlog_tot : Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2) ≤ 3 * ℒ := by linarith
  have hZcard_le_M : Z_loc.card ≤ M := by
    have hsub : Z_loc ⊆ (L.zeroFinset (|t| + 1)).filter (fun w => ‖w - (1 + (t : ℂ) * I)‖ ≤
      21 * η) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hw1, ?_⟩
      have htri : ‖w - (1 + (t : ℂ) * I)‖ ≤ ‖w - s₀‖ + ‖s₀ - (1 + (t : ℂ) * I)‖ := by
        simpa using norm_add_le (w - s₀) (s₀ - (1 + (t : ℂ) * I))
      have hs01 : ‖s₀ - (1 + (t : ℂ) * I)‖ = η := by
        have : s₀ - (1 + (t : ℂ) * I) = (η : ℂ) := by dsimp only [s₀]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
      linarith
    have hcnt := hCN L t (21 * η) (by positivity) (by linarith)
    have hdeg : (L.data.degree : ℝ) = 1 := by simp [L, dirichletPrimLData_degree]
    rw [hdeg, one_mul] at hcnt
    have hsum_ge : (Z_loc.card : ℝ) ≤ ∑ w ∈ Z_loc, (L.zeroOrder w : ℝ) := by
      calc (Z_loc.card : ℝ) = ∑ _w ∈ Z_loc, (1 : ℝ) := by simp
        _ ≤ ∑ w ∈ Z_loc, (L.zeroOrder w : ℝ) := Finset.sum_le_sum fun w hw => by
            have hw0 := ((L.mem_zeroFinset_iff (|t| + 1) w).mp (Finset.mem_filter.mp hw).1).1
            exact_mod_cast Nat.pos_of_ne_zero ((L.zeroOrder_ne_zero_iff w).mpr hw0)
    have hle_BM : (Z_loc.card : ℝ) ≤ B_M * lam := by
      have h1 : ∑ w ∈ Z_loc, (L.zeroOrder w : ℝ) ≤
          C_N * (21 * η * (Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2)) + 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans hcnt
      have h3 : (1 : ℝ) ≤ lam / c₀ := (one_le_div hc₀).mpr hlam_ge
      have h4 : 21 * η * (3 * ℒ) = 630 * lam := by linarith [hηℒ]
      have h5 : 21 * η * (Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2)) + 1 ≤
          (630 + 1 / c₀) * lam := by
        have : 21 * η * (Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2)) ≤ 21 * η * (3 * ℒ) :=
          mul_le_mul_of_nonneg_left hlog_tot (by positivity)
        have hdiv : lam / c₀ = (1 / c₀) * lam := by ring
        linarith
      calc (Z_loc.card : ℝ) ≤ C_N * ((630 + 1 / c₀) * lam) :=
            (hsum_ge.trans h1).trans (mul_le_mul_of_nonneg_left h5 hCN_pos.le)
        _ ≤ B_M * lam := by dsimp only [B_M]; nlinarith
    exact_mod_cast hle_BM.trans (Nat.le_ceil _)
  have hM_pos : 1 ≤ M := by
    have hρ_in : ρ ∈ Z_loc := by
      have hstrip := L.re_mem_Ioo_of_zero hρ0
      refine Finset.mem_filter.mpr ⟨(L.mem_zeroFinset_iff (|t| + 1) ρ).mpr ⟨hρ0, by linarith⟩, ?_⟩
      have hsub : ρ - s₀ = -((1 + η - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₀, t]
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hstrip.2])]
      dsimp only [η]; linarith
    exact le_trans (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨ρ, hρ_in⟩)) hZcard_le_M
  have hlam_le_M : lam ≤ (M : ℝ) := (by nlinarith : lam ≤ B_M * lam).trans (Nat.le_ceil _)
  obtain ⟨k, hk_mem, hZsum_ge⟩ :=
    turan_detect_local_zero_sum_ge L hη_pos rfl rfl rfl hρ0 rfl hρre hZcard_le_M
  have hk_ge_K : K ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hk_le_hi : k ≤ K + M - 1 := (Finset.mem_Icc.mp hk_mem).2
  have hk_pos : 1 ≤ k := by
    have : 2000 ≤ K := by dsimp only [K]; nlinarith
    omega
  refine ⟨k, hk_mem, ?_⟩
  have happrox := hCD L t hη_pos hη_le40 hk_pos
  have hdeg1 : (L.data.degree : ℝ) = 1 := by simp [L, dirichletPrimLData_degree]
  have hpole_bd : ‖(L.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1)‖ ≤
      (1 / 10 : ℝ) ^ k := by
    by_cases hχ1 : χ = 1
    · have hgt : 10 * η < |t| := by
        by_contra hle; push Not at hle; exact hnot_pole ⟨hχ1, hle⟩
      have hpo : (L.poleOrderAtOne : ℂ) = 1 := by
        simp [L, dirichletPrimLData_poleOrderAtOne, hχ1]
      have hnorm_ge : 10 * η ≤ ‖s₀ - 1‖ := by
        have h1 := Complex.abs_im_le_norm (s₀ - 1)
        have h2 : (s₀ - 1).im = t := by simp [s₀]
        rw [h2] at h1; linarith
      rw [hpo, one_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hη_pos]
      have hdiv : η / ‖s₀ - 1‖ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc (η / ‖s₀ - 1‖) ^ (k + 1) ≤ (1 / 10 : ℝ) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hdiv _
        _ ≤ (1 / 10 : ℝ) ^ k := by
            rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) k]
    · have hpo : (L.poleOrderAtOne : ℂ) = 0 := by
        simp [L, dirichletPrimLData_poleOrderAtOne, hχ1]
      rw [hpo, zero_mul, norm_zero]; positivity
  have happrox_bd :
      ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L.data) s₀) +
        ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1)‖ ≤
      (C_D * (30 + 1 / c₀) + 1 / c₀) * lam * (1 / 10 : ℝ) ^ k := by
    have hrew :
        (η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            iteratedDeriv k (negLogDerivL L.data) s₀) +
          ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1) =
        ((η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            iteratedDeriv k (negLogDerivL L.data) s₀) -
          ((L.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) -
            ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1))) +
        (L.poleOrderAtOne : ℂ) * ((η : ℂ) / (s₀ - 1)) ^ (k + 1) := by ring
    rw [hrew]
    refine (norm_add_le _ _).trans ((add_le_add happrox hpole_bd).trans ?_)
    rw [hdeg1, one_mul]
    have h1_le : (1 : ℝ) ≤ (1 / c₀) * lam := by
      rw [one_div_mul_eq_div, one_le_div hc₀]; exact hlam_ge
    have hη_log : η * (Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2)) + 1 ≤
        (30 + 1 / c₀) * lam := by
      have hmul := mul_le_mul_of_nonneg_left hlog_tot hη_pos.le
      linarith [hηℒ]
    have hpow_nn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ k := by positivity
    have hterm1 : C_D * (η * (Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2)) + 1) *
        (1 / 10 : ℝ) ^ k ≤ C_D * ((30 + 1 / c₀) * lam) * (1 / 10 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_log hCD_pos.le) hpow_nn
    have hterm2 : (1 / 10 : ℝ) ^ k ≤ (1 / c₀ * lam) * (1 / 10 : ℝ) ^ k :=
      le_mul_of_one_le_left hpow_nn h1_le
    calc C_D * (η * (Real.log (L.data.conductor : ℕ) + Real.log (|t| + 2)) + 1) * (1 / 10 : ℝ) ^ k +
          (1 / 10 : ℝ) ^ k
        ≤ C_D * ((30 + 1 / c₀) * lam) * (1 / 10 : ℝ) ^ k + (1 / c₀ * lam) * (1 / 10 : ℝ) ^ k :=
          add_le_add hterm1 hterm2
      _ = (C_D * (30 + 1 / c₀) + 1 / c₀) * lam * (1 / 10 : ℝ) ^ k := by ring
  have hX₁_gt_N : (N : ℝ) < X₁ := by
    have hK_ge : 2000 * lam ≤ (K : ℝ) := by
      have h1 : (2000 : ℝ) ≤ (A_mul : ℝ) := by exact_mod_cast hA2000
      calc 2000 * lam ≤ (A_mul : ℝ) * (M : ℝ) :=
            mul_le_mul h1 hlam_le_M hlam_pos.le (by positivity)
        _ = (K : ℝ) := by dsimp only [K]; push_cast; rfl
    have hexp_ge : 6 * ℒ ≤ (K : ℝ) / (30 * η) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : 6 * ℒ * (30 * η) = 1800 * lam := by linear_combination 180 * hηℒ
      linarith only [hmul, hK_ge, hlam_pos]
    have hlogN_lt : Real.log (N : ℝ) < 6 * ℒ := by linarith only [hlogN_nn, hlogT_ge, hℒ_eq]
    calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hN_pos).symm
      _ < Real.exp ((K : ℝ) / (30 * η)) := Real.exp_lt_exp.mpr (lt_of_lt_of_le hlogN_lt hexp_ge)
  have hL_split :
      ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L.data) s₀) -
        ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      (20 + 5 * C_ζ) * (1 / 10 : ℝ) ^ k :=
    turan_prime_window_tail_le hCζ_pos hCζ χ hη_pos hη_le40 hk_pos hk_ge_K hk_le_hi hX₁_gt_N
  have herr_small := turan_detect_err_small hc₀ hCζ_pos hCerr_pos rfl hA2000
    (le_max_right _ _) rfl hBbase_gt2 hM_pos hlam_ge hlam_le_M hk_ge_K
  have htri : ‖∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1)‖ ≤
      ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L.data) s₀) +
        ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1)‖ +
      ‖(η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          iteratedDeriv k (negLogDerivL L.data) s₀) -
        ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ +
      ‖∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ := by
    have hid : ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1) =
        ((η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            iteratedDeriv k (negLogDerivL L.data) s₀) +
          ∑ w ∈ Z_loc, (L.zeroOrder w : ℂ) * ((η : ℂ) / (s₀ - w)) ^ (k + 1)) -
        ((η : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
            iteratedDeriv k (negLogDerivL L.data) s₀) -
          ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)) -
        ∑ p ∈ S, densityPrimeCoeff η k p * χ p * (p : ℂ) ^ (-(t : ℂ) * I) := by ring
    conv_lhs => rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hhalf : (B_base ^ M)⁻¹ - (2 * B_base ^ M)⁻¹ = (2 * B_base ^ M)⁻¹ := by
    rw [mul_inv]; ring
  linarith


end Papers.arxiv_2202_07961

end
