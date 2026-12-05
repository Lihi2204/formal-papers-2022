module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.Defs

/-!
# Lower-Bound Lifespan Threshold and Growth-Factor Control (`arXiv:2211.12295v2`, Section 2 & 3)

This module defines the lower-bound lifespan expression from Theorem 2.1 (`thm:lower-bound`,
eq. `(2.15)` in `arXiv:2211.12295v2`) and establishes the smallness bounds on
`ε^{p(p-1)} E_{a,b}(T)` and `ε^{p-1} D_a(T)` needed for contraction in all five parameter
regimes of Theorem 2.1.

## Main definitions and results

* `Papers.arxiv_2211_12295.lifespanLowerBound`,
  `Papers.arxiv_2211_12295.WithinLifespanLowerBound`
* `Papers.arxiv_2211_12295.growth_products_le_one_of_withinLifespanLowerBound`

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2 (Theorem 2.1, eq. `(2.15)`) and Section 3
  (eqs. `(3.8)`–`(3.15)`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

/-! ### 1. Lifespan lower bound and growth-factor control -/

section LifespanBound

/-- Finite lifespan lower-bound threshold in the four subcritical/critical regimes of Theorem 2.1
(`thm:lower-bound`, eq. `(2.15)` in `arXiv:2211.12295v2`). -/
def lifespanLowerBound (p a b eps c : ℝ) : ℝ :=
  if a = 0 ∧ -p ≤ b then Real.exp (c * eps ^ (-(p - 1)))
  else if 0 < a ∧ p * (1 + a) + b = 0 then Real.exp (c * eps ^ (-p * (p - 1)))
  else if a < 0 ∧ -p ≤ b then c * eps ^ (-(p - 1) / (-a))
  else c * eps ^ (-p * (p - 1) / (-p * (1 + a) - b))

/-- Time horizon condition `T ≤ T_*(ε)` of Theorem 2.1 (`thm:lower-bound`), covering both the
global-existence regime `a > 0 ∧ p(1 + a) + b > 0` (`T < ∞`) and the four finite lifespan bounds. -/
def WithinLifespanLowerBound (p a b eps c T : ℝ) : Prop :=
  (0 < a ∧ 0 < p * (1 + a) + b) ∨ T ≤ lifespanLowerBound p a b eps c

private lemma exists_small_eps_rpow_le {q M : ℝ} (hq : 0 < q) (hM : 0 < M) :
    ∃ eps0 : ℝ, 0 < eps0 ∧ ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → M * eps ^ q ≤ 1 := by
  refine ⟨(M⁻¹) ^ (1 / q), Real.rpow_pos_of_pos (inv_pos.mpr hM) _, fun {eps} heps heps0 ↦ ?_⟩
  have h1 : eps ^ q ≤ ((M⁻¹) ^ (1 / q)) ^ q := Real.rpow_le_rpow heps.le heps0 hq.le
  rw [← Real.rpow_mul (inv_nonneg.mpr hM.le), one_div_mul_cancel hq.ne', Real.rpow_one] at h1
  calc
    M * eps ^ q ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left h1 hM.le
    _ = 1 := mul_inv_cancel₀ hM.ne'

private lemma rpow_sub_of_one_lt_lt_one {p : ℝ} (hp : 1 < p) :
    ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 → eps ^ (p * (p - 1)) ≤ eps ^ (p - 1) := by
  intro eps heps heps1
  refine Real.rpow_le_rpow_of_exponent_ge heps heps1 ?_
  nlinarith

private lemma growth_products_le_one_of_pow_regime {p R K alpha : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hK : 0 < K) (halpha : 0 < alpha) :
    ∃ eps0 c : ℝ, 0 < eps0 ∧ 0 < c ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps0 → 0 < T →
        T ≤ c * eps ^ (-p * (p - 1) / alpha) →
        K * eps ^ (p * (p - 1)) * (T + 2 * R) ^ alpha ≤ 1 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hpp1 : 0 < p * (p - 1) := mul_pos hp0 hp1
  let c : ℝ := 2⁻¹ * (2 * K) ^ (-1 / alpha)
  have hc : 0 < c := by positivity
  let eps0 : ℝ := (c / (2 * R)) ^ (alpha / (p * (p - 1)))
  have heps0 : 0 < eps0 := Real.rpow_pos_of_pos (div_pos hc (by positivity)) _
  refine ⟨eps0, c, heps0, hc, fun {eps T} heps heps_le hT hT_le ↦ ?_⟩
  have h2R_le : 2 * R ≤ c * eps ^ (-p * (p - 1) / alpha) := by
    have hpow := Real.rpow_le_rpow heps.le heps_le (div_nonneg hpp1.le halpha.le)
    dsimp [eps0] at hpow
    rw [← Real.rpow_mul (div_nonneg hc.le (by positivity))] at hpow
    have hexp : (alpha / (p * (p - 1))) * ((p * (p - 1)) / alpha) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    have hneg_exp : -p * (p - 1) / alpha = -((p * (p - 1)) / alpha) := by ring
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos heps ((p * (p - 1)) / alpha)) hpow
    rw [inv_div] at hinv
    rw [hneg_exp, Real.rpow_neg heps.le]
    calc
      2 * R = c * ((2 * R) / c) := by field_simp
      _ ≤ c * (eps ^ ((p * (p - 1)) / alpha))⁻¹ := mul_le_mul_of_nonneg_left hinv hc.le
  have hT2R : T + 2 * R ≤ 2 * c * eps ^ (-p * (p - 1) / alpha) := by linarith
  have hpow := Real.rpow_le_rpow (by linarith) hT2R halpha.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg heps.le _),
    ← Real.rpow_mul heps.le] at hpow
  have hexp2 : (-p * (p - 1) / alpha) * alpha = -(p * (p - 1)) := by field_simp
  have hc_pow : (2 * c) ^ alpha = (2 * K)⁻¹ := by
    have h2c : 2 * c = (2 * K) ^ (-1 / alpha) := by dsimp [c]; ring
    rw [h2c, ← Real.rpow_mul (by positivity)]
    have hexp3 : (-1 / alpha) * alpha = -1 := by field_simp
    rw [hexp3, Real.rpow_neg_one]
  rw [hexp2, hc_pow, Real.rpow_neg heps.le] at hpow
  calc
    K * eps ^ (p * (p - 1)) * (T + 2 * R) ^ alpha
      ≤ K * eps ^ (p * (p - 1)) * ((2 * K)⁻¹ * (eps ^ (p * (p - 1)))⁻¹) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2⁻¹ := by field_simp
    _ ≤ 1 := by norm_num

private lemma growth_products_le_one_of_log_regime {R K q : ℝ}
    (hR : 1 ≤ R) (hK : 0 < K) (hq : 0 < q) :
    ∃ eps0 c : ℝ, 0 < eps0 ∧ 0 < c ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps0 → 0 < T →
        T ≤ Real.exp (c * eps ^ (-q)) →
        K * eps ^ q * Real.log (T + 3 * R) ≤ 1 := by
  let c : ℝ := (2 * K)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hlog4R : 0 < Real.log (4 * R) := Real.log_pos (by linarith)
  let eps0 : ℝ := (c / Real.log (4 * R)) ^ (1 / q)
  have heps0 : 0 < eps0 := Real.rpow_pos_of_pos (div_pos hc hlog4R) _
  refine ⟨eps0, c, heps0, hc, fun {eps T} heps heps_le hT hT_le ↦ ?_⟩
  have hpow := Real.rpow_le_rpow heps.le heps_le hq.le
  dsimp [eps0] at hpow
  rw [← Real.rpow_mul (div_nonneg hc.le hlog4R.le), one_div_mul_cancel hq.ne',
    Real.rpow_one] at hpow
  have h3R_exp : 3 * R ≤ Real.exp (c * eps ^ (-q)) := by
    have hlog3R : Real.log (3 * R) ≤ c * eps ^ (-q) := by
      have h1 : Real.log (3 * R) ≤ Real.log (4 * R) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.rpow_neg heps.le]
      calc
        Real.log (3 * R) ≤ Real.log (4 * R) := h1
        _ = c * (c / Real.log (4 * R))⁻¹ := by field_simp
        _ ≤ c * (eps ^ q)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos heps _) hpow) hc.le
    exact (Real.log_le_iff_le_exp (by linarith)).mp hlog3R
  have hT3R : T + 3 * R ≤ 2 * Real.exp (c * eps ^ (-q)) := by linarith
  have hl := Real.log_le_log (by linarith) hT3R
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
  have hlog2 : Real.log 2 ≤ c * eps ^ (-q) := by
    have h1 : Real.log 2 ≤ Real.log (4 * R) := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.rpow_neg heps.le]
    calc
      Real.log 2 ≤ Real.log (4 * R) := h1
      _ = c * (c / Real.log (4 * R))⁻¹ := by field_simp
      _ ≤ c * (eps ^ q)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos heps _) hpow) hc.le
  have hlog_le : Real.log (T + 3 * R) ≤ 2 * c * eps ^ (-q) := by linarith
  calc
    K * eps ^ q * Real.log (T + 3 * R)
      ≤ K * eps ^ q * (2 * c * eps ^ (-q)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = K * (2 * c) * (eps ^ q * eps ^ (-q)) := by ring
    _ = 1 := by
        rw [← Real.rpow_add heps, add_neg_cancel, Real.rpow_zero, mul_one]
        dsimp [c]
        field_simp

/-- Under `WithinLifespanLowerBound p a b eps c T` with sufficiently small `eps ≤ eps1` and `c > 0`,
both growth products `M * eps^(p(p - 1)) * E_{a,b}(T)` and `M * eps^(p - 1) * D_a(T)` are bounded
by `1`. -/
theorem growth_products_le_one_of_withinLifespanLowerBound {p a b R M : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hM : 0 < M) :
    ∃ eps1 c : ℝ, 0 < eps1 ∧ 0 < c ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps1 → 0 < T →
        WithinLifespanLowerBound p a b eps c T →
        M * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 ∧
          M * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 := by
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hpp1 : 0 < p * (p - 1) := mul_pos hp0 hp1
  obtain ⟨e1, he1, hsmall1⟩ :=
    exists_small_eps_rpow_le hp1 (lt_of_lt_of_le hM (le_max_left M 1))
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases le_or_gt (-p) b with hb | hb
    · -- Case `a < 0` and `-p ≤ b`
      have hna : 0 < -a := by linarith
      set K : ℝ := max (M ^ (1 / p)) M
      have hK : 0 < K := lt_of_lt_of_le hM (le_max_right _ _)
      obtain ⟨e0, c, he0, hc, hpow_reg⟩ :=
        growth_products_le_one_of_pow_regime hp hR (K := K ^ p) (alpha := -a * p)
          (by positivity) (by positivity)
      refine ⟨min e1 e0, c, lt_min he1 he0, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
      have hnot_glob : ¬ (0 < a ∧ 0 < p * (1 + a) + b) := fun h ↦ by linarith [h.1]
      have hT_le : T ≤ c * eps ^ (-(p - 1) / (-a)) := by
        rcases hwithin with hglob | hle
        · exact False.elim (hnot_glob hglob)
        · have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
          have h2 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.1]
          simpa [lifespanLowerBound, h1, h2, ha, ha.ne, hb] using hle
      have hexp_eq : -(p - 1) / (-a) = -p * (p - 1) / (-a * p) := by field_simp
      rw [hexp_eq] at hT_le
      have hKp := hpow_reg heps (heps_le.trans (min_le_right _ _)) hT hT_le
      rw [lifespanWeightE_of_neg_of_ge ha hb, lifespanWeightD_of_neg ha]
      refine ⟨?_, ?_⟩
      · have hMK : M ≤ K ^ p := by
          calc
            M = (M ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hM.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
            _ ≤ K ^ p := Real.rpow_le_rpow (by positivity) (le_max_left _ _) hp0.le
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMK (Real.rpow_nonneg heps.le _))
          (Real.rpow_nonneg (by linarith) _)).trans hKp
      · have hDp : (M * eps ^ (p - 1) * (T + 2 * R) ^ (-a)) ^ p ≤ 1 := by
          have h1 : (M * eps ^ (p - 1) * (T + 2 * R) ^ (-a)) ^ p =
              M ^ p * eps ^ (p * (p - 1)) * (T + 2 * R) ^ (-a * p) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
              Real.mul_rpow hM.le (Real.rpow_nonneg heps.le _),
              ← Real.rpow_mul heps.le, ← Real.rpow_mul (by linarith), mul_comm (p - 1) p]
          rw [h1]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hM.le (le_max_right _ _) hp0.le)
              (Real.rpow_nonneg heps.le _))
            (Real.rpow_nonneg (by linarith) _)).trans hKp
        by_contra hgt; push Not at hgt
        have := Real.one_lt_rpow hgt hp0
        linarith
    · -- Case `a < 0` and `b < -p`
      have hab : p * (1 + a) + b < 0 := by nlinarith
      have hnab : 0 < -p * (1 + a) - b := by linarith
      set K : ℝ := max M (M ^ p)
      have hK : 0 < K := lt_of_lt_of_le hM (le_max_left _ _)
      obtain ⟨e0, c, he0, hc, hpow_reg⟩ :=
        growth_products_le_one_of_pow_regime hp hR hK hnab
      refine ⟨min e1 e0, c, lt_min he1 he0, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
      have hnot_glob : ¬ (0 < a ∧ 0 < p * (1 + a) + b) := fun h ↦ by linarith [h.1]
      have hT_le : T ≤ c * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) := by
        rcases hwithin with hglob | hle
        · exact False.elim (hnot_glob hglob)
        · have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
          have h2 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.1]
          have h3 : ¬ (a < 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.2]
          simpa [lifespanLowerBound, h1, h2, h3] using hle
      have hE_bound := hpow_reg heps (heps_le.trans (min_le_right _ _)) hT hT_le
      rw [lifespanWeightE_of_lt_of_lt hab hb, lifespanWeightD_of_neg ha]
      refine ⟨?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps.le _))
          (Real.rpow_nonneg (by linarith) _)).trans hE_bound
      · have hDp : (M * eps ^ (p - 1) * (T + 2 * R) ^ (-a)) ^ p ≤ 1 := by
          have h1 : (M * eps ^ (p - 1) * (T + 2 * R) ^ (-a)) ^ p =
              M ^ p * eps ^ (p * (p - 1)) * (T + 2 * R) ^ (-a * p) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
              Real.mul_rpow hM.le (Real.rpow_nonneg heps.le _),
              ← Real.rpow_mul heps.le, ← Real.rpow_mul (by linarith), mul_comm (p - 1) p]
          rw [h1]
          have h2 : (T + 2 * R) ^ (-a * p) ≤ (T + 2 * R) ^ (-p * (1 + a) - b) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          calc
            M ^ p * eps ^ (p * (p - 1)) * (T + 2 * R) ^ (-a * p)
              ≤ K * eps ^ (p * (p - 1)) * (T + 2 * R) ^ (-p * (1 + a) - b) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg heps.le _))
                  h2 (Real.rpow_nonneg (by linarith) _) (by positivity)
            _ ≤ 1 := hE_bound
        by_contra hgt; push Not at hgt
        have := Real.one_lt_rpow hgt hp0
        linarith
  · -- Case `a = 0`
    rcases le_or_gt (-p) b with hb | hb
    · -- Subcase `a = 0` and `-p ≤ b`
      set K : ℝ := max (M ^ (1 / p)) M
      have hK : 0 < K := lt_of_lt_of_le hM (le_max_right _ _)
      obtain ⟨e0, c, he0, hc, hlog_reg⟩ :=
        growth_products_le_one_of_log_regime hR hK hp1
      refine ⟨min e1 e0, c, lt_min he1 he0, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
      have hnot_glob : ¬ ((0 : ℝ) < 0 ∧ 0 < p * (1 + (0 : ℝ)) + b) := fun h ↦ lt_irrefl _ h.1
      have hT_le : T ≤ Real.exp (c * eps ^ (-(p - 1))) := by
        rcases hwithin with hglob | hle
        · exact False.elim (hnot_glob hglob)
        · simpa [lifespanLowerBound, hb] using hle
      have hD_bound := hlog_reg heps (heps_le.trans (min_le_right _ _)) hT hT_le
      rw [lifespanWeightE_of_zero hb, lifespanWeightD_of_zero]
      refine ⟨?_, ?_⟩
      · have hlog_nn : 0 ≤ Real.log (T + 3 * R) := Real.log_nonneg (by linarith)
        have hE_eq : M * eps ^ (p * (p - 1)) * (Real.log (T + 3 * R)) ^ p =
            (M ^ (1 / p) * eps ^ (p - 1) * Real.log (T + 3 * R)) ^ p := by
          rw [Real.mul_rpow (by positivity) hlog_nn,
            Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg heps.le _),
            ← Real.rpow_mul hM.le, ← Real.rpow_mul heps.le,
            one_div_mul_cancel hp0.ne', Real.rpow_one, mul_comm (p - 1) p]
        rw [hE_eq]
        refine Real.rpow_le_one (mul_nonneg (by positivity) hlog_nn) ?_ hp0.le
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps.le _))
          hlog_nn).trans hD_bound
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg heps.le _))
          (Real.log_nonneg (by linarith))).trans hD_bound
    · -- Subcase `a = 0` and `b < -p`
      have hab : p * (1 + (0 : ℝ)) + b < 0 := by linarith
      have hnab : 0 < -p * (1 + (0 : ℝ)) - b := by linarith
      obtain ⟨e0, c, he0, hc, hpow_reg⟩ :=
        growth_products_le_one_of_pow_regime hp hR hM hnab
      let q : ℝ := (p - 1) / 2
      have hq : 0 < q := by positivity
      let M_log : ℝ := M * (Real.log (2 * c + 3 * R) + q⁻¹ * (p * (p - 1) / (-p - b)))
      have hM_log : 0 < M_log := by
        have h1 : 1 < 2 * c + 3 * R := by linarith
        have h2 : 0 < Real.log (2 * c + 3 * R) := Real.log_pos h1
        have h3 : 0 < -p - b := by linarith
        positivity
      obtain ⟨e_log, he_log, hsmall_log⟩ := exists_small_eps_rpow_le hq hM_log
      refine ⟨min (min e1 1) (min e0 e_log), c,
        lt_min (lt_min he1 zero_lt_one) (lt_min he0 he_log), hc,
        fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
      have hnot_glob : ¬ ((0 : ℝ) < 0 ∧ 0 < p * (1 + (0 : ℝ)) + b) := fun h ↦ lt_irrefl _ h.1
      have hT_le : T ≤ c * eps ^ (-p * (p - 1) / (-p * (1 + (0 : ℝ)) - b)) := by
        rcases hwithin with hglob | hle
        · exact False.elim (hnot_glob hglob)
        · have h1 : ¬ ((0 : ℝ) = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.2]
          have h2 : ¬ ((0 : ℝ) < 0 ∧ p * (1 + (0 : ℝ)) + b = 0) := fun h ↦ lt_irrefl _ h.1
          have h3 : ¬ ((0 : ℝ) < 0 ∧ -p ≤ b) := fun h ↦ lt_irrefl _ h.1
          simpa [lifespanLowerBound, h1, h2, h3, not_le.mpr hb] using hle
      have hE_bound :=
        hpow_reg heps (heps_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hT hT_le
      rw [lifespanWeightE_of_lt_of_lt hab hb, lifespanWeightD_of_zero]
      refine ⟨hE_bound, ?_⟩
      have heps1 : eps ≤ 1 := heps_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hnab_eq : -p * (1 + (0 : ℝ)) - b = -p - b := by simp
      have hnab' : 0 < -p - b := by linarith
      let alpha : ℝ := p * (p - 1) / (-p - b)
      have halpha : 0 < alpha := div_pos hpp1 hnab'
      have hT_le' : T ≤ c * eps ^ (-alpha) := by
        convert hT_le using 3
        dsimp [alpha]
        rw [hnab_eq]
        ring
      have h1_le_eps : 1 ≤ eps ^ (-alpha) := by
        rw [Real.rpow_neg heps.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos heps _)).mpr
          (Real.rpow_le_one heps.le heps1 halpha.le)
      have hT3R : T + 3 * R ≤ (2 * c + 3 * R) * eps ^ (-alpha) := by
        calc
          T + 3 * R ≤ c * eps ^ (-alpha) + (3 * R) * eps ^ (-alpha) :=
            add_le_add hT_le' (le_mul_of_one_le_right (by positivity) h1_le_eps)
          _ ≤ (2 * c + 3 * R) * eps ^ (-alpha) := by
            have : 0 ≤ c * eps ^ (-alpha) := by positivity
            linarith
      have hlog_le : Real.log (T + 3 * R) ≤
          (Real.log (2 * c + 3 * R) + q⁻¹ * alpha) * eps ^ (-q) := by
        have hl1 := Real.log_le_log (by linarith) hT3R
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos heps _).ne',
          Real.log_rpow heps] at hl1
        have hlog_eps : -Real.log eps ≤ q⁻¹ * eps ^ (-q) := by
          have hlq : Real.log ((eps⁻¹) ^ q) ≤ (eps⁻¹) ^ q - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr heps) _)
          rw [Real.log_rpow (inv_pos.mpr heps), Real.log_inv, Real.inv_rpow heps.le,
            ← Real.rpow_neg heps.le] at hlq
          have hmul := mul_le_mul_of_nonneg_left hlq (inv_nonneg.mpr hq.le)
          have hcancel : q⁻¹ * (q * -Real.log eps) = -Real.log eps := by field_simp
          rw [hcancel] at hmul
          linarith [inv_nonneg.mpr hq.le]
        have h1_le_q : 1 ≤ eps ^ (-q) := by
          rw [Real.rpow_neg heps.le]
          exact (one_le_inv₀ (Real.rpow_pos_of_pos heps _)).mpr
            (Real.rpow_le_one heps.le heps1 hq.le)
        have hlogc_nn : 0 ≤ Real.log (2 * c + 3 * R) := Real.log_nonneg (by linarith)
        calc
          Real.log (T + 3 * R)
            ≤ Real.log (2 * c + 3 * R) + (-alpha) * Real.log eps := hl1
          _ = Real.log (2 * c + 3 * R) * 1 + alpha * (-Real.log eps) := by ring
          _ ≤ Real.log (2 * c + 3 * R) * eps ^ (-q) + alpha * (q⁻¹ * eps ^ (-q)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1_le_q hlogc_nn)
                (mul_le_mul_of_nonneg_left hlog_eps halpha.le)
          _ = (Real.log (2 * c + 3 * R) + q⁻¹ * alpha) * eps ^ (-q) := by ring
      have hp1_split : eps ^ (p - 1) = eps ^ q * eps ^ q := by
        rw [← Real.rpow_add heps]
        congr 1; dsimp [q]; ring
      calc
        M * eps ^ (p - 1) * Real.log (T + 3 * R)
          ≤ M * (eps ^ q * eps ^ q) *
              ((Real.log (2 * c + 3 * R) + q⁻¹ * alpha) * eps ^ (-q)) := by
            rw [hp1_split]
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = M_log * eps ^ q * (eps ^ q * eps ^ (-q)) := by
            dsimp [M_log, alpha]; ring
        _ = M_log * eps ^ q := by
            rw [← Real.rpow_add heps, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ 1 := hsmall_log heps (heps_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  · -- Case `0 < a`
    rcases lt_trichotomy (p * (1 + a) + b) 0 with hab | hab | hab
    · -- Subcase `0 < a` and `p * (1 + a) + b < 0`
      have hb : b < -p := by nlinarith
      have hnab : 0 < -p * (1 + a) - b := by linarith
      obtain ⟨e0, c, he0, hc, hpow_reg⟩ :=
        growth_products_le_one_of_pow_regime hp hR hM hnab
      refine ⟨min e1 e0, c, lt_min he1 he0, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
      have hnot_glob : ¬ (0 < a ∧ 0 < p * (1 + a) + b) := fun h ↦ by linarith [h.2]
      have hT_le : T ≤ c * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) := by
        rcases hwithin with hglob | hle
        · exact False.elim (hnot_glob hglob)
        · have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
          have h2 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.2]
          have h3 : ¬ (a < 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
          simpa [lifespanLowerBound, h1, h2, h3] using hle
      rw [lifespanWeightE_of_lt_of_lt hab hb, lifespanWeightD_of_pos ha, mul_one]
      exact ⟨hpow_reg heps (heps_le.trans (min_le_right _ _)) hT hT_le,
        (mul_le_mul_of_nonneg_right (le_max_left M 1)
          (Real.rpow_nonneg heps.le _)).trans (hsmall1 heps (heps_le.trans (min_le_left _ _)))⟩
    · -- Subcase `0 < a` and `p * (1 + a) + b = 0`
      obtain ⟨e0, c, he0, hc, hlog_reg⟩ :=
        growth_products_le_one_of_log_regime hR hM hpp1
      refine ⟨min e1 e0, c, lt_min he1 he0, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
      have hnot_glob : ¬ (0 < a ∧ 0 < p * (1 + a) + b) := fun h ↦ by linarith [h.2]
      have hT_le : T ≤ Real.exp (c * eps ^ (-(p * (p - 1)))) := by
        rcases hwithin with hglob | hle
        · exact False.elim (hnot_glob hglob)
        · have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
          have h0 : T ≤ Real.exp (c * eps ^ (-p * (p - 1))) := by
            simpa [lifespanLowerBound, h1, ha, hab] using hle
          have hexp_eq : -p * (p - 1) = -(p * (p - 1)) := by ring
          rwa [hexp_eq] at h0
      rw [lifespanWeightE_of_pos_of_zero ha hab, lifespanWeightD_of_pos ha, mul_one]
      exact ⟨hlog_reg heps (heps_le.trans (min_le_right _ _)) hT hT_le,
        (mul_le_mul_of_nonneg_right (le_max_left M 1)
          (Real.rpow_nonneg heps.le _)).trans (hsmall1 heps (heps_le.trans (min_le_left _ _)))⟩
    · -- Subcase `0 < a` and `p * (1 + a) + b > 0` (global existence, `T < ∞`)
      let eps1 : ℝ := min e1 1
      have heps1 : 0 < eps1 := lt_min he1 zero_lt_one
      refine ⟨eps1, 1, heps1, zero_lt_one, fun {eps T} heps heps_le _ _ ↦ ?_⟩
      rw [lifespanWeightE_of_pos_of_pos ha hab, lifespanWeightD_of_pos ha, mul_one, mul_one]
      have hD_le : M * eps ^ (p - 1) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (le_max_left M 1)
          (Real.rpow_nonneg heps.le _)).trans (hsmall1 heps (heps_le.trans (min_le_left _ _)))
      refine ⟨?_, hD_le⟩
      calc
        M * eps ^ (p * (p - 1)) ≤ M * eps ^ (p - 1) :=
          mul_le_mul_of_nonneg_left
            (rpow_sub_of_one_lt_lt_one hp heps (heps_le.trans (min_le_right _ _))) hM.le
        _ ≤ 1 := hD_le

end LifespanBound

end Papers.arxiv_2211_12295

end
