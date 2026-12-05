module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04793.ZoneGram

/-!
# Periodic and Aperiodic Ambiguity Lower Bounds for Unimodular Sequence Families

This module formalizes the periodic and aperiodic low ambiguity zone (LAZ), zero ambiguity zone
(ZAZ), low correlation zone (LCZ), zero correlation zone (ZCZ), 2D Sarwate, and Welch/Ding global
ambiguity lower bounds for unimodular Doppler-resilient sequence (DRS) families from
`arXiv:2202.04793v1` (Sections III, IV-A, IV-C, and Appendix B), proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2202_04793.unimodular_laz_weighted_bound`,
  `Papers.arxiv_2202_04793.unimodular_laz_sq_lower_bound`,
  `Papers.arxiv_2202_04793.unimodular_laz_lower_bound`,
  `Papers.arxiv_2202_04793.unimodular_laz_regionAmbiguityMax_lower_bound`,
  `Papers.arxiv_2202_04793.unimodular_zaz_mul_le`, and
  `Papers.arxiv_2202_04793.unimodular_zaz_rectZoneArea_le`: periodic LAZ and ZAZ bounds for
  unimodular DRS families.
* `Papers.arxiv_2202_04793.unimodular_global_sarwate_weighted_bound`,
  `Papers.arxiv_2202_04793.unimodular_drs_sarwate_bound`,
  `Papers.arxiv_2202_04793.unimodular_global_ambiguity_lower_bound`,
  `Papers.arxiv_2202_04793.sqrt_le_globalAmbiguityMax`,
  `Papers.arxiv_2202_04793.unimodular_global_ding_bound_via_gram`,
  `Papers.arxiv_2202_04793.ding_bound_lt_sqrt_nat`,
  `Papers.arxiv_2202_04793.ding_global_ambiguity_lower_bound`,
  `Papers.arxiv_2202_04793.ding_globalAmbiguityMax_lower_bound`,
  `Papers.arxiv_2202_04793.tang_fan_matsufuji_lcz_lower_bound`,
  `Papers.arxiv_2202_04793.tang_fan_zaz_bound`,
  `Papers.arxiv_2202_04793.welch_periodic_corr_lower_bound`, and
  `Papers.arxiv_2202_04793.sarwate_periodic_corr_bound`: global $\sqrt{N}$ ambiguity bound, 2D
  Sarwate trade-off, Remark 1 direct derivation of the Ding et al. bound via Gram energy, and
  reductions to Tang–Fan–Matsufuji, Welch, and Sarwate correlation bounds.
* `Papers.arxiv_2202_04793.unimodular_weighted_sum_aperiodicCrossAmbiguity_ge`,
  `Papers.arxiv_2202_04793.unimodular_aperiodic_laz_weighted_bound`,
  `Papers.arxiv_2202_04793.unimodular_aperiodic_laz_sq_lower_bound`,
  `Papers.arxiv_2202_04793.unimodular_aperiodic_laz_lower_bound`,
  `Papers.arxiv_2202_04793.tang_fan_aperiodic_lcz_sq_lower_bound`, and
  `Papers.arxiv_2202_04793.tang_fan_aperiodic_lcz_lower_bound`: aperiodic LAZ and LCZ lower
  bounds for unimodular DRS families.

## Source correspondence

* Section III, Eqs. (13)–(15), (17): `welch_periodic_corr_lower_bound`,
  `sarwate_periodic_corr_bound`, `tang_fan_zaz_bound`, `ding_global_ambiguity_lower_bound`,
  `ding_bound_lt_sqrt_nat`.
* Section IV-A, Theorem 1 (, Eqs. (19)–(21), (27)–(28), ,
  ): `unimodular_laz_weighted_bound`, `unimodular_laz_sq_lower_bound`,
  `unimodular_laz_lower_bound`, `isLowAmbiguityZone_regionAmbiguityMax`,
  `unimodular_laz_regionAmbiguityMax_lower_bound`, `unimodular_zaz_mul_le`,
  `unimodular_zaz_rectZoneArea_le`.
* Section IV-A, Corollary 1, Remark 1, and Appendix B (Eqs. (29)–(30), (82)–(83),
  , ): `unimodular_global_sarwate_weighted_bound`,
  `unimodular_global_ambiguity_lower_bound`, `sqrt_le_globalAmbiguityMax`,
  `unimodular_drs_sarwate_bound`, `unimodular_global_ding_bound_via_gram`,
  `ding_globalAmbiguityMax_lower_bound`, `tang_fan_matsufuji_lcz_lower_bound`.
* Section IV-C, Theorem 4 and Remark 3 (Eq. (49), ):
  `unimodular_weighted_sum_aperiodicCrossAmbiguity_ge`,
  `unimodular_aperiodic_laz_weighted_bound`, `unimodular_aperiodic_laz_sq_lower_bound`,
  `unimodular_aperiodic_laz_lower_bound`, `tang_fan_aperiodic_lcz_sq_lower_bound`,
  `tang_fan_aperiodic_lcz_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### 1. Periodic LAZ and ZAZ Lower Bounds for Unimodular DRS Families -/

/-- Weighted periodic LAZ inequality for a unimodular sequence family $u$ on `rectZone Zx Zy`:
$N (M Z_x Z_y)^2 \le M Z_x Z_y N^2 + M Z_x Z_y (M Z_x Z_y - Z_y) \theta^2$. -/
theorem unimodular_laz_weighted_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone u (rectZone Zx Zy) θ) :
    (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 ≤
      (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
        (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) *
          ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (Zy : ℝ)) * θ ^ 2 := by
  have hge := unimodular_weighted_sum_periodicCrossAmbiguity_ge (Zx := Zx) (Zy := Zy) hu
  have hle := weighted_sum_rectZone_le_of_zero_left_vanish (N := N)
    (F := fun j k τ ν ↦ periodicCrossAmbiguity (u j) (u k) (τ : ZMod N) (ν : ZMod N))
    hZx hZy hLAZ.1 hLAZ.1
    (fun j ↦ by
      simpa only [Int.cast_zero, ← periodicAutoAmbiguity_def] using
        (hu j).norm_periodicAutoAmbiguity_zero_zero)
    (fun j p hp hp1 hp2 ↦ by
      have hν_mem : p.2 ∈ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ) := by
        rw [mem_rectZone] at hp; rw [Finset.mem_Ioo]; exact ⟨hp.2.2.1, hp.2.2.2⟩
      have hν_ne : (p.2 : ZMod N) ≠ 0 := intCast_zmod_ne_zero_of_mem_Ioo hZyN hν_mem hp2
      rw [hp1, Int.cast_zero, ← periodicAutoAmbiguity_def]
      exact (hu j).norm_periodicAutoAmbiguity_zero_left_of_ne_zero hν_ne)
    (fun j p hp hp1 ↦ hLAZ.2.1 j p hp (fun h ↦ hp1 (congrArg Prod.fst h)))
    (fun j k hjk p hp ↦ hLAZ.2.2 j k hjk p hp)
  linarith

/-- Squared periodic LAZ lower bound for unimodular DRS families:
$\theta^2 \ge \frac{N^2}{Z_y} \frac{M Z_x Z_y / N - 1}{M Z_x - 1}$. -/
theorem unimodular_laz_sq_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    (hMZx : 1 < M * Zx) {θ : ℝ} (hLAZ : IsLowAmbiguityZone u (rectZone Zx Zy) θ) :
    (N : ℝ) ^ 2 / (Zy : ℝ) *
        (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) / (N : ℝ) - 1) / ((M : ℝ) * (Zx : ℝ) - 1)) ≤
      θ ^ 2 := by
  have hw := unimodular_laz_weighted_bound hu hZx hZy hZyN hLAZ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hZy_pos : (0 : ℝ) < (Zy : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMZx_gt : (1 : ℝ) < (M : ℝ) * (Zx : ℝ) := by exact_mod_cast hMZx
  have hMZx_sub_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) - 1 := sub_pos.mpr hMZx_gt
  have hMZx_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) := by linarith
  have hfactor :
      (0 : ℝ) < ((M : ℝ) * (Zx : ℝ)) * (Zy : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ) - 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  have hlhs :
      ((M : ℝ) * (Zx : ℝ)) * (Zy : ℝ) ^ 2 * ((M : ℝ) * (Zx : ℝ) - 1) *
        ((N : ℝ) ^ 2 / (Zy : ℝ) *
          (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) / (N : ℝ) - 1) / ((M : ℝ) * (Zx : ℝ) - 1))) =
      (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 -
        (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 := by field_simp
  rw [hlhs]; linarith

/-- Square-root periodic LAZ lower bound for unimodular DRS families:
$\theta \ge \frac{N}{\sqrt{Z_y}} \sqrt{\frac{M Z_x Z_y / N - 1}{M Z_x - 1}}$. -/
theorem unimodular_laz_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone u (rectZone Zx Zy) θ) :
    ((N : ℝ) / Real.sqrt (Zy : ℝ)) *
      Real.sqrt (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) / (N : ℝ) - 1) /
        ((M : ℝ) * (Zx : ℝ) - 1)) ≤ θ := by
  by_cases hMZx : 1 < M * Zx
  · by_cases hnum :
        0 ≤ ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) / (N : ℝ) - 1) / ((M : ℝ) * (Zx : ℝ) - 1)
    · have hsq := unimodular_laz_sq_lower_bound hu hZx hZy hZyN hMZx hLAZ
      have hZy_pos : (0 : ℝ) < (Zy : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlhs_nonneg :
          0 ≤ ((N : ℝ) / Real.sqrt (Zy : ℝ)) *
            Real.sqrt (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) / (N : ℝ) - 1) /
              ((M : ℝ) * (Zx : ℝ) - 1)) := by positivity
      rw [← Real.sqrt_sq hLAZ.1, ← Real.sqrt_sq hlhs_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hZy_pos), Real.sq_sqrt hnum]
      exact hsq
    · push Not at hnum
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hnum), mul_zero]; exact hLAZ.1
  · have hMZx1 : M * Zx = 1 := by nlinarith
    have hMZxR : (M : ℝ) * (Zx : ℝ) = 1 := by exact_mod_cast hMZx1
    rw [hMZxR, sub_self, div_zero, Real.sqrt_zero, mul_zero]; exact hLAZ.1

/-- Every sequence family $u$ satisfies `IsLowAmbiguityZone u S (regionAmbiguityMax u S)`. -/
theorem isLowAmbiguityZone_regionAmbiguityMax {N M : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) (S : Finset (ℤ × ℤ)) :
    IsLowAmbiguityZone u S (regionAmbiguityMax u S) :=
  (isLowAmbiguityZone_iff_regionAmbiguityMax_le u S (regionAmbiguityMax u S)).mpr
    ⟨NNReal.coe_nonneg _, le_rfl⟩

/-- Periodic LAZ lower bound specialized to the regional maximum ambiguity magnitude
`regionAmbiguityMax u (rectZone Zx Zy)`. -/
theorem unimodular_laz_regionAmbiguityMax_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N) :
    ((N : ℝ) / Real.sqrt (Zy : ℝ)) *
      Real.sqrt (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) / (N : ℝ) - 1) /
        ((M : ℝ) * (Zx : ℝ) - 1)) ≤
      regionAmbiguityMax u (rectZone Zx Zy) :=
  unimodular_laz_lower_bound hu hM hZx hZy hZyN
    (isLowAmbiguityZone_regionAmbiguityMax u (rectZone Zx Zy))

/-- Periodic ZAZ bound for unimodular DRS families: if `rectZone Zx Zy` is a zero ambiguity zone
for $u$, then $M Z_x Z_y \le N$. -/
theorem unimodular_zaz_mul_le {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    (hZAZ : IsZeroAmbiguityZone u (rectZone Zx Zy)) :
    M * Zx * Zy ≤ N := by
  have hw := unimodular_laz_weighted_bound hu hZx hZy hZyN hZAZ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hw
  have hpos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) := by
    have : 0 < N := NeZero.pos N; positivity
  have hle : (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) ≤ (N : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hpos
  exact_mod_cast hle

/-- Area upper bound for a periodic ZAZ of a unimodular DRS family:
`rectZoneArea Zx Zy ≤ 4 * N / M`. -/
theorem unimodular_zaz_rectZoneArea_le {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    (hZAZ : IsZeroAmbiguityZone u (rectZone Zx Zy)) :
    (rectZoneArea Zx Zy : ℝ) ≤ 4 * (N : ℝ) / (M : ℝ) := by
  have hmul : ((M * Zx * Zy : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast unimodular_zaz_mul_le hu hM hZx hZy hZyN hZAZ
  push_cast at hmul
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rectZoneArea_def, le_div_iff₀ hM_pos]; push_cast; linarith

/-! ### 2. Global Ambiguity Bounds, 2D Sarwate Trade-Off, and LCZ/ZCZ Reductions -/

/-- Weighted global auto- and cross-ambiguity inequality for a unimodular sequence family $u$:
$N (M N^2)^2 \le M N^4 + M N^2 (N^2 - N) \theta_A^2 + M N^2 (M N^2 - N^2) \theta_C^2$. -/
theorem unimodular_global_sarwate_weighted_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    {θA θC : ℝ} (hA : IsGlobalAutoAmbiguityBounded u θA)
    (hC : IsGlobalCrossAmbiguityBounded u θC) :
    (N : ℝ) * ((M : ℝ) * (N : ℝ) ^ 2) ^ 2 ≤
      (M : ℝ) * (N : ℝ) ^ 4 +
        (M : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - (N : ℝ)) * θA ^ 2 +
        (M : ℝ) * (N : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 - (N : ℝ) ^ 2) * θC ^ 2 := by
  have hN : 1 ≤ N := NeZero.pos N
  have hge := unimodular_weighted_sum_periodicCrossAmbiguity_ge (Zx := N) (Zy := N) hu
  have hle := weighted_sum_rectZone_le_of_zero_left_vanish (N := N)
    (F := fun j k τ ν ↦ periodicCrossAmbiguity (u j) (u k) (τ : ZMod N) (ν : ZMod N))
    hN hN hA.1 hC.1
    (fun j ↦ by
      simpa only [Int.cast_zero, ← periodicAutoAmbiguity_def] using
        (hu j).norm_periodicAutoAmbiguity_zero_zero)
    (fun j p hp hp1 hp2 ↦ by
      have hν_mem : p.2 ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
        rw [mem_rectZone] at hp; rw [Finset.mem_Ioo]; exact ⟨hp.2.2.1, hp.2.2.2⟩
      have hν_ne : (p.2 : ZMod N) ≠ 0 := intCast_zmod_ne_zero_of_mem_Ioo le_rfl hν_mem hp2
      rw [hp1, Int.cast_zero, ← periodicAutoAmbiguity_def]
      exact (hu j).norm_periodicAutoAmbiguity_zero_left_of_ne_zero hν_ne)
    (fun j p hp hp1 ↦ by
      have hτ_mem : p.1 ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
        rw [mem_rectZone] at hp; rw [Finset.mem_Ioo]; exact ⟨hp.1, hp.2.1⟩
      have hτ_ne : (p.1 : ZMod N) ≠ 0 := intCast_zmod_ne_zero_of_mem_Ioo le_rfl hτ_mem hp1
      exact hA.2 j (p.1 : ZMod N) (p.2 : ZMod N) (fun h ↦ hτ_ne (congrArg Prod.fst h)))
    (fun j k hjk p _ ↦ hC.2 j k hjk (p.1 : ZMod N) (p.2 : ZMod N))
  linarith

/-- Two-dimensional Sarwate trade-off bound for a unimodular DRS family $u$:
$\frac{(N - 1) \theta_A^2}{(M N - 1) N} + \frac{(M - 1) \theta_C^2}{M N - 1} \ge 1$. -/
theorem unimodular_drs_sarwate_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hMN : 1 < M * N)
    {θA θC : ℝ} (hA : IsGlobalAutoAmbiguityBounded u θA)
    (hC : IsGlobalCrossAmbiguityBounded u θC) :
    1 ≤ ((N : ℝ) - 1) * θA ^ 2 / (((M : ℝ) * (N : ℝ) - 1) * (N : ℝ)) +
      ((M : ℝ) - 1) * θC ^ 2 / ((M : ℝ) * (N : ℝ) - 1) := by
  have hw := unimodular_global_sarwate_weighted_bound hu hA hC
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMN_gt : (1 : ℝ) < (M : ℝ) * (N : ℝ) := by exact_mod_cast hMN
  have hMN_sub_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) - 1 := sub_pos.mpr hMN_gt
  have hfactor : (0 : ℝ) < (M : ℝ) * (N : ℝ) ^ 4 * ((M : ℝ) * (N : ℝ) - 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  have hrhs :
      (M : ℝ) * (N : ℝ) ^ 4 * ((M : ℝ) * (N : ℝ) - 1) *
        (((N : ℝ) - 1) * θA ^ 2 / (((M : ℝ) * (N : ℝ) - 1) * (N : ℝ)) +
          ((M : ℝ) - 1) * θC ^ 2 / ((M : ℝ) * (N : ℝ) - 1)) =
      (M : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - (N : ℝ)) * θA ^ 2 +
        (M : ℝ) * (N : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ) ^ 2 - (N : ℝ) ^ 2) * θC ^ 2 := by
    field_simp
  rw [hrhs]; linarith

/-- Global periodic ambiguity lower bound $\theta \ge \sqrt{N}$ for a unimodular sequence family $u$
with $1 < M N$ and `IsLowAmbiguityZone u (rectZone N N) θ`. -/
theorem unimodular_global_ambiguity_lower_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hMN : 1 < M * N) {θ : ℝ} (hLAZ : IsLowAmbiguityZone u (rectZone N N) θ) :
    Real.sqrt (N : ℝ) ≤ θ := by
  have hN : 1 ≤ N := NeZero.pos N
  have hw := unimodular_laz_weighted_bound hu hN hN le_rfl hLAZ
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hMN
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMN_gt : (1 : ℝ) < (M : ℝ) * (N : ℝ) := by exact_mod_cast hMN
  have hMN_sub_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) - 1 := sub_pos.mpr hMN_gt
  have hfactor : (0 : ℝ) < (M : ℝ) * (N : ℝ) ^ 3 * ((M : ℝ) * (N : ℝ) - 1) := by positivity
  have hsq : (N : ℝ) ≤ θ ^ 2 := le_of_mul_le_mul_left (by linarith) hfactor
  rw [← Real.sqrt_sq hLAZ.1]
  exact Real.sqrt_le_sqrt hsq

/-- Global periodic ambiguity lower bound $\theta_{\max} \ge \sqrt{N}$ for `globalAmbiguityMax u` of
a unimodular DRS family $u$ with $1 \le M$ and $1 < M N$. -/
theorem sqrt_le_globalAmbiguityMax {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hMN : 1 < M * N) :
    Real.sqrt (N : ℝ) ≤ globalAmbiguityMax u := by
  have hA : IsGlobalAutoAmbiguityBounded u (globalAmbiguityMax u) :=
    (isGlobalAutoAmbiguityBounded_iff_autoAmbiguityMax_le u _).mpr
      (by rw [globalAmbiguityMax_def]; exact le_max_left _ _)
  have hC : IsGlobalCrossAmbiguityBounded u (globalAmbiguityMax u) :=
    (isGlobalCrossAmbiguityBounded_iff_crossAmbiguityMax_le u _).mpr
      (by rw [globalAmbiguityMax_def]; exact le_max_right _ _)
  have hw := unimodular_global_sarwate_weighted_bound hu hA hC
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMN_gt : (1 : ℝ) < (M : ℝ) * (N : ℝ) := by exact_mod_cast hMN
  have hMN_sub_pos : (0 : ℝ) < (M : ℝ) * (N : ℝ) - 1 := sub_pos.mpr hMN_gt
  have hfactor : (0 : ℝ) < (M : ℝ) * (N : ℝ) ^ 3 * ((M : ℝ) * (N : ℝ) - 1) := by positivity
  have hsq : (N : ℝ) ≤ (globalAmbiguityMax u) ^ 2 := le_of_mul_le_mul_left (by linarith) hfactor
  rw [← Real.sqrt_sq hA.1]
  exact Real.sqrt_le_sqrt hsq

/-- Direct proof of the Ding et al. global ambiguity bound via the Gram identity without
zero-delay sidelobe vanishing: $N \sqrt{\frac{N M - 1}{N^2 M - 1}} \le \theta$. -/
theorem unimodular_global_ding_bound_via_gram {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hMN : 1 < M * N)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone u (rectZone N N) θ) :
    (N : ℝ) * Real.sqrt (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) ≤ θ := by
  have hN : 1 ≤ N := NeZero.pos N
  have hge := unimodular_weighted_sum_periodicCrossAmbiguity_ge (Zx := N) (Zy := N) hu
  have hle := weighted_sum_rectZone_le_of_origin_peak (N := N)
    (F := fun j k τ ν ↦ periodicCrossAmbiguity (u j) (u k) (τ : ZMod N) (ν : ZMod N))
    hN hN hLAZ.1
    (fun j ↦ by
      simpa only [Int.cast_zero, ← periodicAutoAmbiguity_def] using
        (hu j).norm_periodicAutoAmbiguity_zero_zero)
    (fun j p hp hp0 ↦ hLAZ.2.1 j p hp hp0)
    (fun j k hjk p hp ↦ hLAZ.2.2 j k hjk p hp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMN_gt : (1 : ℝ) < (N : ℝ) * (M : ℝ) := by
    rw [mul_comm]; exact_mod_cast hMN
  have hnum_nonneg : 0 ≤ (N : ℝ) * (M : ℝ) - 1 := sub_nonneg.mpr (le_of_lt hMN_gt)
  have hN2M_gt : (1 : ℝ) < (N : ℝ) ^ 2 * (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hden_pos : (0 : ℝ) < (N : ℝ) ^ 2 * (M : ℝ) - 1 := sub_pos.mpr hN2M_gt
  have hfactor : (0 : ℝ) < (M : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (M : ℝ) - 1) := by positivity
  have hsq :
      (N : ℝ) ^ 2 * (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) ≤ θ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hfactor
    have hlhs :
        (M : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (M : ℝ) - 1) *
          ((N : ℝ) ^ 2 * (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1))) =
        (N : ℝ) * ((M : ℝ) * (N : ℝ) * (N : ℝ)) ^ 2 -
          (M : ℝ) * (N : ℝ) * (N : ℝ) * (N : ℝ) ^ 2 := by
      calc
        (M : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (M : ℝ) - 1) *
            ((N : ℝ) ^ 2 * (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)))
          = (M : ℝ) * (N : ℝ) ^ 4 * ((N : ℝ) * (M : ℝ) - 1) *
              (((N : ℝ) ^ 2 * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) := by ring
        _ = (M : ℝ) * (N : ℝ) ^ 4 * ((N : ℝ) * (M : ℝ) - 1) * 1 := by
            rw [div_self (ne_of_gt hden_pos)]
        _ = (N : ℝ) * ((M : ℝ) * (N : ℝ) * (N : ℝ)) ^ 2 -
              (M : ℝ) * (N : ℝ) * (N : ℝ) * (N : ℝ) ^ 2 := by ring
    have hrhs :
        (M : ℝ) * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (M : ℝ) - 1) * θ ^ 2 =
        (M : ℝ) * (N : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) * (N : ℝ) - 1) * θ ^ 2 := by
      ring
    rw [hlhs, hrhs]
    linarith
  rw [← Real.sqrt_sq hLAZ.1]
  refine le_trans ?_ (Real.sqrt_le_sqrt hsq)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hN_pos)]

/-- Strict comparison between the Ding et al. global ambiguity bound and $\sqrt{N}$: for $1 \le M$
and $1 < N$, $N \sqrt{\frac{N M - 1}{N^2 M - 1}} < \sqrt{N}$. -/
theorem ding_bound_lt_sqrt_nat {N M : ℕ} (hM : 1 ≤ M) (hN : 1 < N) :
    (N : ℝ) * Real.sqrt (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) <
      Real.sqrt (N : ℝ) := by
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hnum_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) - 1 := by nlinarith
  have hden_pos : (0 : ℝ) < (N : ℝ) ^ 2 * (M : ℝ) - 1 := by nlinarith
  have hlt_sq :
      (N : ℝ) ^ 2 * (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) < (N : ℝ) := by
    rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; nlinarith
  calc
    (N : ℝ) * Real.sqrt (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1))
      = Real.sqrt
          ((N : ℝ) ^ 2 * (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hN_pos)]
    _ < Real.sqrt (N : ℝ) := Real.sqrt_lt_sqrt (by positivity) hlt_sq

/-- The Ding et al. global ambiguity lower bound for unimodular DRS families:
$N \sqrt{\frac{N M - 1}{N^2 M - 1}} \le \theta$. -/
theorem ding_global_ambiguity_lower_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hMN : 1 < M * N)
    {θ : ℝ} (hLAZ : IsLowAmbiguityZone u (rectZone N N) θ) :
    (N : ℝ) * Real.sqrt (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) ≤ θ := by
  have hsqrt := unimodular_global_ambiguity_lower_bound hu hMN hLAZ
  by_cases hN1 : 1 < N
  · exact le_trans (le_of_lt (ding_bound_lt_sqrt_nat hM hN1)) hsqrt
  · have hN_eq : N = 1 := by have := NeZero.pos N; omega
    subst hN_eq
    have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hM0 : (M : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hM_gt)
    simpa only [Nat.cast_one, one_mul, one_pow, div_self hM0] using hsqrt

/-- The Ding et al. global ambiguity lower bound specialized to `globalAmbiguityMax u`. -/
theorem ding_globalAmbiguityMax_lower_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hMN : 1 < M * N) :
    (N : ℝ) * Real.sqrt (((N : ℝ) * (M : ℝ) - 1) / ((N : ℝ) ^ 2 * (M : ℝ) - 1)) ≤
      globalAmbiguityMax u := by
  have hsqrt := sqrt_le_globalAmbiguityMax hu hM hMN
  by_cases hN1 : 1 < N
  · exact le_trans (le_of_lt (ding_bound_lt_sqrt_nat hM hN1)) hsqrt
  · have hN_eq : N = 1 := by have := NeZero.pos N; omega
    subst hN_eq
    have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hM0 : (M : ℝ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hM_gt)
    simpa only [Nat.cast_one, one_mul, one_pow, div_self hM0] using hsqrt

/-- Tang–Fan–Matsufuji low correlation zone (LCZ) lower bound for unimodular sequence families,
obtained from the periodic LAZ bound at $Z_y = 1$:
$\theta \ge N \sqrt{\frac{M Z_x / N - 1}{M Z_x - 1}}$. -/
theorem tang_fan_matsufuji_lcz_lower_bound {N M Zx : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx)
    {θ : ℝ} (hLCZ : IsLowCorrelationZone u Zx θ θ) :
    (N : ℝ) * Real.sqrt (((M : ℝ) * (Zx : ℝ) / (N : ℝ) - 1) / ((M : ℝ) * (Zx : ℝ) - 1)) ≤ θ := by
  have hLAZ : IsLowAmbiguityZone u (rectZone Zx 1) θ :=
    (isLowAmbiguityZone_rectZone_one_iff u Zx θ).mpr hLCZ
  have h := unimodular_laz_lower_bound hu hM hZx le_rfl (NeZero.pos N) hLAZ
  simpa only [Nat.cast_one, Real.sqrt_one, div_one, mul_one] using h

/-- Tang–Fan zero correlation zone (ZCZ) bound $M Z_{cz} \le N$ for unimodular sequence families,
obtained from the periodic ZAZ bound at $Z_y = 1$. -/
theorem tang_fan_zaz_bound {N M Zcz : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZcz : 1 ≤ Zcz)
    (hZCZ : IsZeroCorrelationZone u Zcz) :
    M * Zcz ≤ N := by
  have hZAZ : IsZeroAmbiguityZone u (rectZone Zcz 1) :=
    (isLowAmbiguityZone_rectZone_one_iff u Zcz 0).mpr hZCZ
  have h := unimodular_zaz_mul_le hu hM hZcz le_rfl (NeZero.pos N) hZAZ
  simpa only [mul_one] using h

/-- Welch periodic correlation lower bound $\lambda_{\max} \ge N \sqrt{\frac{M - 1}{N M - 1}}$ for
unimodular sequence families, obtained at $Z_x = N$ and $Z_y = 1$. -/
theorem welch_periodic_corr_lower_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) {lam : ℝ} (hLCZ : IsLowCorrelationZone u N lam lam) :
    (N : ℝ) * Real.sqrt (((M : ℝ) - 1) / ((N : ℝ) * (M : ℝ) - 1)) ≤ lam := by
  have h := tang_fan_matsufuji_lcz_lower_bound hu hM (NeZero.pos N) hLCZ
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrew : ((M : ℝ) * (N : ℝ) / (N : ℝ) - 1) / ((M : ℝ) * (N : ℝ) - 1) =
      ((M : ℝ) - 1) / ((N : ℝ) * (M : ℝ) - 1) := by
    rw [mul_div_cancel_right₀ _ hN0, mul_comm (M : ℝ) (N : ℝ)]
  rwa [hrew] at h

/-- One-dimensional Sarwate trade-off bound for periodic auto- and cross-correlations of a
unimodular sequence family $u$:
$\frac{N - 1}{N (M - 1)} \frac{\lambda_A^2}{N} + \frac{\lambda_C^2}{N} \ge 1$. -/
theorem sarwate_periodic_corr_bound {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 < M) {lamA lamC : ℝ} (hLCZ : IsLowCorrelationZone u N lamA lamC) :
    1 ≤ ((N : ℝ) - 1) / ((N : ℝ) * ((M : ℝ) - 1)) * (lamA ^ 2 / (N : ℝ)) +
      (lamC ^ 2 / (N : ℝ)) := by
  have hN : 1 ≤ N := NeZero.pos N
  have hge := unimodular_weighted_sum_periodicCrossAmbiguity_ge (Zx := N) (Zy := 1) hu
  have hle := weighted_sum_rectZone_le_of_zero_left_vanish (N := N)
    (F := fun j k τ ν ↦ periodicCrossAmbiguity (u j) (u k) (τ : ZMod N) (ν : ZMod N))
    hN le_rfl hLCZ.1 hLCZ.2.1
    (fun j ↦ by
      simpa only [Int.cast_zero, ← periodicAutoAmbiguity_def] using
        (hu j).norm_periodicAutoAmbiguity_zero_zero)
    (fun _ p hp _ hp2 ↦ by have := mem_rectZone.mp hp; omega)
    (fun j p hp hp1 ↦ by
      have hp_mem := mem_rectZone.mp hp
      have hp2 : p.2 = 0 := by omega
      have hτ_mem : p.1 ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) :=
        Finset.mem_Ioo.mpr ⟨hp_mem.1, hp_mem.2.1⟩
      rw [hp2, Int.cast_zero, periodicCrossAmbiguity_zero_right, ← periodicAutoCorrSeq_def]
      exact hLCZ.2.2.1 j p.1 hτ_mem hp1)
    (fun j k hjk p hp ↦ by
      have hp_mem := mem_rectZone.mp hp
      have hp2 : p.2 = 0 := by omega
      have hτ_mem : p.1 ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) :=
        Finset.mem_Ioo.mpr ⟨hp_mem.1, hp_mem.2.1⟩
      rw [hp2, Int.cast_zero, periodicCrossAmbiguity_zero_right]
      exact hLCZ.2.2.2 j k hjk p.1 hτ_mem)
  have htr := le_trans hge hle
  push_cast at htr
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_sub_pos : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hM)
  have hfactor : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) ^ 3 := by positivity
  refine le_of_mul_le_mul_left ?_ hfactor
  have hrhs :
      (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) ^ 3 *
        (((N : ℝ) - 1) / ((N : ℝ) * ((M : ℝ) - 1)) * (lamA ^ 2 / (N : ℝ)) +
          (lamC ^ 2 / (N : ℝ))) =
      (M : ℝ) * ((N : ℝ) ^ 2 * (1 : ℝ) ^ 2 - (N : ℝ) * (1 : ℝ) ^ 2) * lamA ^ 2 +
        (M : ℝ) * ((M : ℝ) - 1) * (N : ℝ) ^ 2 * (1 : ℝ) ^ 2 * lamC ^ 2 := by
    field_simp
  rw [hrhs]; linarith

/-! ### 3. Aperiodic LAZ and LCZ Lower Bounds for Unimodular DRS Families -/

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (N := N) x : ℂ) = ZMod.stdAddChar (N := N) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar (N := N) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private noncomputable def aperiodicPaddedEntry {N : ℕ} [NeZero N]
    (a : ZMod N → ℂ) (ν τ r : ℕ) : ℂ :=
  if τ ≤ r ∧ r < τ + N then
    a ((r - τ : ℕ) : ZMod N) *
      (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (r : ZMod N)) : ℂ)
  else 0

private lemma sum_aperiodicPaddedEntry_norm_sq {N Zx : ℕ} [NeZero N]
    {a : ZMod N → ℂ} (ha : IsUnimodularSeq a) {τ : ℕ} (hτ : τ < Zx) (ν : ℕ) :
    ∑ r ∈ Finset.range (N + Zx - 1), ‖aperiodicPaddedEntry a ν τ r‖ ^ 2 = (N : ℝ) := by
  have hpt : ∀ r : ℕ,
      ‖aperiodicPaddedEntry a ν τ r‖ ^ 2 = if τ ≤ r ∧ r < τ + N then 1 else 0 := by
    intro r; simp only [aperiodicPaddedEntry]
    split_ifs
    · rw [norm_mul, ha _, norm_stdAddChar, mul_one, one_pow]
    · simp
  simp_rw [hpt]
  rw [← Finset.sum_filter]
  have hfilter :
      (Finset.range (N + Zx - 1)).filter (fun r : ℕ ↦ τ ≤ r ∧ r < τ + N) =
        Finset.Ico τ (τ + N) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilter, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]

private lemma aperiodicPaddedEntry_inner_norm_sq {N Zx : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) {τ₁ τ₂ : ℕ} (hτ₁ : τ₁ < Zx) (ν₁ ν₂ : ℕ) :
    ‖∑ r ∈ Finset.range (N + Zx - 1),
      aperiodicPaddedEntry a ν₁ τ₁ r * star (aperiodicPaddedEntry b ν₂ τ₂ r)‖ ^ 2 =
    ‖aperiodicCrossAmbiguity a b ((τ₁ : ℤ) - (τ₂ : ℤ)) ((ν₁ : ℤ) - (ν₂ : ℤ))‖ ^ 2 := by
  have hsum :
      (∑ r ∈ Finset.range (N + Zx - 1),
        aperiodicPaddedEntry a ν₁ τ₁ r * star (aperiodicPaddedEntry b ν₂ τ₂ r)) =
      (ZMod.stdAddChar (N := N) ((((ν₁ : ℤ) - (ν₂ : ℤ) : ℤ) : ZMod N) * (τ₁ : ZMod N)) : ℂ) *
        aperiodicCrossAmbiguity a b ((τ₁ : ℤ) - (τ₂ : ℤ)) ((ν₁ : ℤ) - (ν₂ : ℤ)) := by
    have hsub : Finset.Ico τ₁ (τ₁ + N) ⊆ Finset.range (N + Zx - 1) := by
      intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · rw [aperiodicCrossAmbiguity_def, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ r - τ₁) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro t ht; rw [Finset.mem_range] at ht
        exact ⟨t + τ₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel _ _⟩
      · intro r hr
        rw [Finset.mem_Ico] at hr
        simp only [aperiodicPaddedEntry, ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
        have hcond :
            (τ₂ ≤ r ∧ r < τ₂ + N) ↔
              (0 ≤ ((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) ∧
                ((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) < (N : ℤ)) := by omega
        by_cases h1 : τ₂ ≤ r ∧ r < τ₂ + N
        · have h2 := hcond.mp h1
          rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
          have hcast_b :
              (((r - τ₂ : ℕ) : ℤ) : ZMod N) =
                ((((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) : ℤ) : ZMod N) := by
            congr 1; omega
          have hcast_r :
              ((r : ZMod N)) = (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N)) := by
            have : r = (r - τ₁) + τ₁ := by omega
            conv_lhs => rw [this, Nat.cast_add]
          simp only [star_mul', star_stdAddChar]
          rw [← Int.cast_natCast (r - τ₂), hcast_b, hcast_r]
          have hchar :
              (ZMod.stdAddChar (N := N)
                ((ν₁ : ZMod N) * (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N))) : ℂ) *
                (ZMod.stdAddChar (N := N)
                  (-((ν₂ : ZMod N) * (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N)))) : ℂ) =
              (ZMod.stdAddChar (N := N)
                ((((ν₁ : ℤ) - (ν₂ : ℤ) : ℤ) : ZMod N) * (τ₁ : ZMod N)) : ℂ) *
                (ZMod.stdAddChar (N := N)
                  ((((ν₁ : ℤ) - (ν₂ : ℤ) : ℤ) : ZMod N) * ((r - τ₁ : ℕ) : ZMod N)) : ℂ) := by
            simp_rw [← AddChar.map_add_eq_mul, Int.cast_sub, Int.cast_natCast]; congr 1; ring
          calc
            a ((r - τ₁ : ℕ) : ZMod N) *
                (ZMod.stdAddChar (N := N)
                  ((ν₁ : ZMod N) * (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N))) : ℂ) *
                (star (b ((((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) : ℤ) : ZMod N)) *
                  (ZMod.stdAddChar (N := N)
                    (-((ν₂ : ZMod N) * (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N)))) : ℂ))
              = a ((r - τ₁ : ℕ) : ZMod N) *
                  star (b ((((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) : ℤ) : ZMod N)) *
                  ((ZMod.stdAddChar (N := N)
                    ((ν₁ : ZMod N) * (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N))) : ℂ) *
                    (ZMod.stdAddChar (N := N)
                      (-((ν₂ : ZMod N) * (((r - τ₁ : ℕ) : ZMod N) + (τ₁ : ZMod N)))) : ℂ)) := by
                ring
            _ = (ZMod.stdAddChar (N := N)
                  ((((ν₁ : ℤ) - (ν₂ : ℤ) : ℤ) : ZMod N) * (τ₁ : ZMod N)) : ℂ) *
                  (a ((r - τ₁ : ℕ) : ZMod N) *
                    star (b ((((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) : ℤ) : ZMod N)) *
                    (ZMod.stdAddChar (N := N)
                      ((((ν₁ : ℤ) - (ν₂ : ℤ) : ℤ) : ZMod N) * ((r - τ₁ : ℕ) : ZMod N)) : ℂ)) := by
                rw [hchar]; ring
        · have h2 : ¬(0 ≤ ((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) ∧
              ((r - τ₁ : ℕ) : ℤ) + ((τ₁ : ℤ) - (τ₂ : ℤ)) < (N : ℤ)) :=
            fun h ↦ h1 (hcond.mpr h)
          rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), star_zero, mul_zero]
    · intro r _ hrnot
      rw [Finset.mem_Ico] at hrnot
      simp only [aperiodicPaddedEntry, ite_eq_right_iff.mpr (fun h ↦ (hrnot h).elim), zero_mul]
  rw [hsum, norm_mul, norm_stdAddChar, one_mul]

/-- Lower bound on the triangularly weighted aperiodic cross-ambiguity sum over `rectZone Zx Zy`
for any unimodular sequence family $u$:
$\frac{(M Z_x Z_y N)^2}{N + Z_x - 1}$ is at most
$\sum_{j, k} \sum_{(\tau, \nu) \in \mathrm{rectZone}\, Z_x\, Z_y}
(Z_x - |\tau|)(Z_y - |\nu|) \|\widetilde{AF}_{u_j, u_k}(\tau, \nu)\|^2$. -/
theorem unimodular_weighted_sum_aperiodicCrossAmbiguity_ge {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u) (hZx : 1 ≤ Zx) :
    ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ)) ^ 2 / ((N : ℝ) + (Zx : ℝ) - 1) ≤
      ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
          ‖aperiodicCrossAmbiguity (u j) (u k) p.1 p.2‖ ^ 2 := by
  let sR : Finset ℕ := Finset.range (N + Zx - 1)
  let W (x : Fin M × ℕ × ℕ) (r : ℕ) : ℂ :=
    aperiodicPaddedEntry (u x.1) x.2.2 x.2.1 r
  have hcs := sq_sum_norm_sq_le_card_mul_sum_inner_sq
    ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy)) sR W
  have hlhs :
      (∑ x ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
        ∑ r ∈ sR, ‖W x r‖ ^ 2) =
        (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) := by
    simp only [sR, W, Finset.sum_product]
    have hinner : ∀ (j : Fin M) (τ : ℕ), τ ∈ Finset.range Zx →
        (∑ ν ∈ Finset.range Zy, ∑ r ∈ Finset.range (N + Zx - 1),
          ‖aperiodicPaddedEntry (u j) ν τ r‖ ^ 2) = (Zy : ℝ) * (N : ℝ) := by
      intro j τ hτ
      have hν : ∀ ν ∈ Finset.range Zy,
          (∑ r ∈ Finset.range (N + Zx - 1), ‖aperiodicPaddedEntry (u j) ν τ r‖ ^ 2) =
            (N : ℝ) :=
        fun ν _ ↦ sum_aperiodicPaddedEntry_norm_sq (hu j) (Finset.mem_range.mp hτ) ν
      rw [Finset.sum_congr rfl hν, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj : ∀ j : Fin M,
        (∑ τ ∈ Finset.range Zx, ∑ ν ∈ Finset.range Zy, ∑ r ∈ Finset.range (N + Zx - 1),
          ‖aperiodicPaddedEntry (u j) ν τ r‖ ^ 2) = (Zx : ℝ) * ((Zy : ℝ) * (N : ℝ)) := by
      intro j
      rw [Finset.sum_congr rfl (hinner j), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [hj]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hrhs :
      (∑ x ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
        ∑ y ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
          ‖∑ r ∈ sR, W x r * star (W y r)‖ ^ 2) =
      ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
          ‖aperiodicCrossAmbiguity (u j) (u k) p.1 p.2‖ ^ 2 := by
    rw [sum_prod_three_reorder (M := M) (Zx := Zx) (Zy := Zy)
      (fun j τ₁ ν₁ k τ₂ ν₂ ↦
        ‖∑ r ∈ sR, W (j, τ₁, ν₁) r * star (W (k, τ₂, ν₂) r)‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 :
        (∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
          ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
            ‖∑ r ∈ sR, W (j, τ₁, ν₁) r * star (W (k, τ₂, ν₂) r)‖ ^ 2) =
        ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
          ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
            ‖aperiodicCrossAmbiguity (u j) (u k)
              ((τ₁ : ℤ) - (τ₂ : ℤ)) ((ν₁ : ℤ) - (ν₂ : ℤ))‖ ^ 2 :=
      Finset.sum_congr rfl fun τ₁ hτ₁ ↦ Finset.sum_congr rfl fun τ₂ _ ↦
        Finset.sum_congr rfl fun ν₁ _ ↦ Finset.sum_congr rfl fun ν₂ _ ↦
          aperiodicPaddedEntry_inner_norm_sq (u j) (u k) (Finset.mem_range.mp hτ₁) ν₁ ν₂
    rw [h2]
    exact sum_range_prod_sub Zx Zy
      (fun τ ν ↦ ‖aperiodicCrossAmbiguity (u j) (u k) τ ν‖ ^ 2)
  have hcard : (sR.card : ℝ) = (N : ℝ) + (Zx : ℝ) - 1 := by
    simp only [sR, Finset.card_range]
    have h1 : 1 ≤ N + Zx := by omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
  rw [hlhs, hrhs, hcard] at hcs
  have hden_pos : (0 : ℝ) < (N : ℝ) + (Zx : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Zx : ℝ) := by exact_mod_cast hZx
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.pos N)
    linarith
  rw [div_le_iff₀' hden_pos]
  exact hcs

/-- Weighted aperiodic LAZ inequality for a unimodular sequence family $u$ on `rectZone Zx Zy`:
$\frac{(M Z_x Z_y N)^2}{N + Z_x - 1} \le M Z_x Z_y N^2 + M Z_x Z_y (M Z_x Z_y - Z_y) \theta^2$. -/
theorem unimodular_aperiodic_laz_weighted_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    {θ : ℝ} (hLAZ : IsAperiodicLowAmbiguityZone u (rectZone Zx Zy) θ) :
    ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ)) ^ 2 /
        ((N : ℝ) + (Zx : ℝ) - 1) ≤
      (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
        (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) *
          ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (Zy : ℝ)) * θ ^ 2 := by
  have hge := unimodular_weighted_sum_aperiodicCrossAmbiguity_ge (Zy := Zy) hu hZx
  have hle := weighted_sum_rectZone_le_of_zero_left_vanish (N := N)
    (F := fun j k τ ν ↦ aperiodicCrossAmbiguity (u j) (u k) τ ν)
    hZx hZy hLAZ.1 hLAZ.1
    (fun j ↦ by
      rw [aperiodicCrossAmbiguity_zero_left, Int.cast_zero, ← periodicAutoAmbiguity_def]
      exact (hu j).norm_periodicAutoAmbiguity_zero_zero)
    (fun j p hp hp1 hp2 ↦ by
      have hν_mem : p.2 ∈ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ) := by
        rw [mem_rectZone] at hp; rw [Finset.mem_Ioo]; exact ⟨hp.2.2.1, hp.2.2.2⟩
      have hν_ne : (p.2 : ZMod N) ≠ 0 := intCast_zmod_ne_zero_of_mem_Ioo hZyN hν_mem hp2
      rw [hp1, ← aperiodicAutoAmbiguity_def,
        (hu j).aperiodicAutoAmbiguity_zero_left_of_ne_zero hν_ne, norm_zero])
    (fun j p hp hp1 ↦ hLAZ.2.1 j p hp (fun h ↦ hp1 (congrArg Prod.fst h)))
    (fun j k hjk p hp ↦ hLAZ.2.2 j k hjk p hp)
  linarith

/-- Squared aperiodic LAZ lower bound for unimodular DRS families:
$\widetilde{\theta}^2 \ge N^2 \frac{M Z_x Z_y - N - Z_x + 1}{(N + Z_x - 1)(M Z_x - 1) Z_y}$. -/
theorem unimodular_aperiodic_laz_sq_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N) (hMZx : 1 < M * Zx)
    {θ : ℝ} (hLAZ : IsAperiodicLowAmbiguityZone u (rectZone Zx Zy) θ) :
    (N : ℝ) ^ 2 *
        (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ) - (Zx : ℝ) + 1) /
          (((N : ℝ) + (Zx : ℝ) - 1) * ((M : ℝ) * (Zx : ℝ) - 1) * (Zy : ℝ))) ≤
      θ ^ 2 := by
  have hw := unimodular_aperiodic_laz_weighted_bound hu hZx hZy hZyN hLAZ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hZx_ge : (1 : ℝ) ≤ (Zx : ℝ) := by exact_mod_cast hZx
  have hZy_pos : (0 : ℝ) < (Zy : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMZx_gt : (1 : ℝ) < (M : ℝ) * (Zx : ℝ) := by exact_mod_cast hMZx
  have hMZx_sub_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) - 1 := sub_pos.mpr hMZx_gt
  have hMZx_pos : (0 : ℝ) < (M : ℝ) * (Zx : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (N : ℝ) + (Zx : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hden_pos] at hw
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hfactor : (0 : ℝ) < ((M : ℝ) * (Zx : ℝ)) * (Zy : ℝ) := by positivity
  exact le_of_mul_le_mul_left (by linarith) hfactor

/-- Square-root aperiodic LAZ lower bound for unimodular DRS families:
$\widetilde{\theta} \ge N \sqrt{\frac{M Z_x Z_y - N - Z_x + 1}{(N + Z_x - 1)(M Z_x - 1) Z_y}}$.
-/
theorem unimodular_aperiodic_laz_lower_bound {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hZyN : Zy ≤ N)
    {θ : ℝ} (hLAZ : IsAperiodicLowAmbiguityZone u (rectZone Zx Zy) θ) :
    (N : ℝ) *
      Real.sqrt (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ) - (Zx : ℝ) + 1) /
        (((N : ℝ) + (Zx : ℝ) - 1) * ((M : ℝ) * (Zx : ℝ) - 1) * (Zy : ℝ))) ≤ θ := by
  by_cases hMZx : 1 < M * Zx
  · by_cases hnum :
        0 ≤ ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ) - (Zx : ℝ) + 1) /
          (((N : ℝ) + (Zx : ℝ) - 1) * ((M : ℝ) * (Zx : ℝ) - 1) * (Zy : ℝ))
    · have hsq := unimodular_aperiodic_laz_sq_lower_bound hu hZx hZy hZyN hMZx hLAZ
      have hlhs_nonneg :
          0 ≤ (N : ℝ) *
            Real.sqrt (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - (N : ℝ) - (Zx : ℝ) + 1) /
              (((N : ℝ) + (Zx : ℝ) - 1) * ((M : ℝ) * (Zx : ℝ) - 1) * (Zy : ℝ))) := by
        positivity
      rw [← Real.sqrt_sq hLAZ.1, ← Real.sqrt_sq hlhs_nonneg]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hnum]
      exact hsq
    · push Not at hnum
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hnum), mul_zero]
      exact hLAZ.1
  · have hMZx1 : M * Zx = 1 := by nlinarith
    have hMZxR : (M : ℝ) * (Zx : ℝ) = 1 := by exact_mod_cast hMZx1
    rw [hMZxR, sub_self, mul_zero, zero_mul, div_zero, Real.sqrt_zero, mul_zero]
    exact hLAZ.1

/-- Tang–Fan–Matsufuji aperiodic low correlation zone (LCZ) lower bound for unimodular sequence
families, obtained at $Z_y = 1$:
$\widetilde{\theta}^2 \ge N^2 \frac{M Z_x - N - Z_x + 1}{(N + Z_x - 1)(M Z_x - 1)}$. -/
theorem tang_fan_aperiodic_lcz_sq_lower_bound {N M Zx : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hZx : 1 ≤ Zx) (hMZx : 1 < M * Zx)
    {θ : ℝ} (hLAZ : IsAperiodicLowAmbiguityZone u (rectZone Zx 1) θ) :
    (N : ℝ) ^ 2 *
        (((M : ℝ) * (Zx : ℝ) - (N : ℝ) - (Zx : ℝ) + 1) /
          (((N : ℝ) + (Zx : ℝ) - 1) * ((M : ℝ) * (Zx : ℝ) - 1))) ≤
      θ ^ 2 := by
  have h := unimodular_aperiodic_laz_sq_lower_bound hu hZx le_rfl (NeZero.pos N) hMZx hLAZ
  simpa only [Nat.cast_one, mul_one] using h

/-- Square-root Tang–Fan–Matsufuji aperiodic low correlation zone (LCZ) lower bound for unimodular
sequence families, obtained at $Z_y = 1$:
$\widetilde{\theta} \ge N \sqrt{\frac{M Z_x - N - Z_x + 1}{(N + Z_x - 1)(M Z_x - 1)}}$. -/
theorem tang_fan_aperiodic_lcz_lower_bound {N M Zx : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u)
    (hM : 1 ≤ M) (hZx : 1 ≤ Zx)
    {θ : ℝ} (hLAZ : IsAperiodicLowAmbiguityZone u (rectZone Zx 1) θ) :
    (N : ℝ) *
      Real.sqrt (((M : ℝ) * (Zx : ℝ) - (N : ℝ) - (Zx : ℝ) + 1) /
        (((N : ℝ) + (Zx : ℝ) - 1) * ((M : ℝ) * (Zx : ℝ) - 1))) ≤ θ := by
  have h := unimodular_aperiodic_laz_lower_bound hu hM hZx le_rfl (NeZero.pos N) hLAZ
  simpa only [Nat.cast_one, mul_one] using h

end Papers.arxiv_2202_04793
