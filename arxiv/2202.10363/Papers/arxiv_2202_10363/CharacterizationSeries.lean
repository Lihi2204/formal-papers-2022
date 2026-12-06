module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.HeightAnalysis

/-!
# Power-Series Expansion and Ground-Plane Limit (`arXiv:2202.10363v1`, Section 4)

This module formalizes the entire Taylor series `Ξ(α, ω)` of Section 4
(`Content/Characterization.tex`, lines 1–19) of Reza Aghazadeh Ayoubi and Umberto Spagnolini,
*Performance of dense wireless networks in 5G and beyond using stochastic geometry*
(`arXiv:2202.10363v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.sectoredMeanPowerGain`,
  `Papers.arxiv_2202_10363.sectorMeanPowerGain_eq_sectoredMeanPowerGain`,
  `Papers.arxiv_2202_10363.xiSeries`,
  `Papers.arxiv_2202_10363.psiUCASectored_eq_exp_xiSeries`,
  `Papers.arxiv_2202_10363.charFun_losInterference_ucaSectored_eq_exp_xiSeries`: entire
  power-series representation `Ψ_I(ω) = exp(π α λ Ξ(α, ω))` (`eq:Expansion2`, `eq:CF_Series`).
- `Papers.arxiv_2202_10363.tendsto_xiSeries_zero_right`,
  `Papers.arxiv_2202_10363.re_neg_I_cpow_mul_gamma_neg_lt_zero`: ground-plane `h → 0⁺` limit
  `Ξ(α, ω) → (-j ω)^α Γ(-α) β²^α G_avg^{(α)}` (`Characterization.tex:13`).
- `Papers.arxiv_2202_10363.xiPrimeSeries`,
  `Papers.arxiv_2202_10363.xiSeries_eq_xiPrimeSeries_add_shift`,
  `Papers.arxiv_2202_10363.scaled_xiSeries_eq_scaled_xiPrimeSeries_add_mean`,
  `Papers.arxiv_2202_10363.ucaInterferenceVariance`: shift separation `eq:VarXiPrimeFormula` and
  large-`h` interference variance `σ_h²`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/Characterization.tex` (`sec:InterfCharact`): `eq:Expansion2`, `eq:CF_Series`, `h → 0⁺`
  limit (`Characterization.tex:13`), `eq:VarXiPrimeFormula`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2202_10363

/-! ### Sectored power-gain averages and series `Ξ(α, ω)` (`eq:Expansion2`, `eq:CF_Series`) -/

/-- Discrete sectored `2p`-th mean power gain `G_avg^(p) = (1 / K) ∑_k |G_c(k)|^(2p)`
(`Characterization.tex:11`). -/
def sectoredMeanPowerGain {K : ℕ} (Gc : Fin K → ℝ) (p : ℝ) : ℝ :=
  (∑ k : Fin K, |Gc k| ^ (2 * p)) / K

theorem sectoredMeanPowerGain_def {K : ℕ} (Gc : Fin K → ℝ) (p : ℝ) :
    sectoredMeanPowerGain Gc p = (∑ k : Fin K, |Gc k| ^ (2 * p)) / K := by
  rfl

/-- Equivalence between `sectorMeanPowerGain` evaluated on sector centers `Φ : Fin K → ℝ` and
`sectoredMeanPowerGain`. -/
theorem sectorMeanPowerGain_eq_sectoredMeanPowerGain {K : ℕ} (Gc : ℝ → ℝ) (Φ : Fin K → ℝ)
    (p : ℝ) :
    sectorMeanPowerGain Gc Φ p = sectoredMeanPowerGain (fun k ↦ Gc (Φ k)) p := by
  rw [sectorMeanPowerGain_def, sectoredMeanPowerGain_def]

theorem sectoredMeanPowerGain_nonneg {K : ℕ} (Gc : Fin K → ℝ) (p : ℝ) :
    0 ≤ sectoredMeanPowerGain Gc p := by
  rw [sectoredMeanPowerGain_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Nat.cast_nonneg _)

theorem sectoredMeanPowerGain_pos {K : ℕ} {Gc : Fin K → ℝ} {k₀ : Fin K} (hk₀ : Gc k₀ ≠ 0)
    (p : ℝ) : 0 < sectoredMeanPowerGain Gc p := by
  rw [sectoredMeanPowerGain_def]
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (Fin.pos k₀)
  have hterm : 0 < |Gc k₀| ^ (2 * p) := Real.rpow_pos_of_pos (abs_pos.mpr hk₀) _
  have hsum : 0 < ∑ k : Fin K, |Gc k| ^ (2 * p) :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun k : Fin K ↦ |Gc k| ^ (2 * p))
      (fun k _ ↦ Real.rpow_nonneg (abs_nonneg (Gc k)) (2 * p)) (Finset.mem_univ k₀))
  exact div_pos hsum hK

theorem sectoredMeanPowerGain_natCast {K : ℕ} (Gc : Fin K → ℝ) (m : ℕ) :
    sectoredMeanPowerGain Gc m = (∑ k : Fin K, (Gc k ^ 2) ^ m) / K := by
  rw [sectoredMeanPowerGain_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    pow_mul, sq_abs]

theorem sectoredMeanPowerGain_one {K : ℕ} (Gc : Fin K → ℝ) :
    sectoredMeanPowerGain Gc 1 = (∑ k : Fin K, Gc k ^ 2) / K := by
  simpa using sectoredMeanPowerGain_natCast Gc 1

theorem sectoredMeanPowerGain_two {K : ℕ} (Gc : Fin K → ℝ) :
    sectoredMeanPowerGain Gc 2 = (∑ k : Fin K, Gc k ^ 4) / K := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, sectoredMeanPowerGain_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Entire series `Ξ(α, ω)` from `eq:CF_Series` (`Characterization.tex:9`) for constant fading
power `βSq`:
`(1 / K) ∑_k ∑_{i ≥ 1} (((h²)^b)⁻¹)^{i - α} / ((i - α) i!) · (j ω βSq G_c(k)²)^i`. -/
def xiSeries {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  ((K : ℝ)⁻¹ : ℂ) * ∑ k : Fin K, ∑' i : ℕ,
    (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - α) /
      (((i + 1 : ℂ) - α) * (((i + 1).factorial : ℝ) : ℂ))) *
      (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1)

theorem xiSeries_def {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) :
    xiSeries α b h βSq Gc ω =
      ((K : ℝ)⁻¹ : ℂ) * ∑ k : Fin K, ∑' i : ℕ,
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - α) /
          (((i + 1 : ℂ) - α) * (((i + 1).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1) := by
  rfl

@[simp]
theorem xiSeries_zero {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) :
    xiSeries α b h βSq Gc 0 = 0 := by
  simp [xiSeries_def]

theorem tsum_nat_split {f : ℕ → ℂ} (hf : Summable f) :
    ∑' m : ℕ, f m = f 0 + ∑' m : ℕ, f (m + 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr hf.hasSum
  simp only [Finset.range_one, Finset.sum_singleton] at h
  rw [h.tsum_eq]
  ring

private lemma summable_regularizedGamma_series_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℂ) :
    Summable fun m : ℕ ↦ (-z) ^ m / ((m ! : ℂ) * (-(α : ℂ) + m)) := by
  let c : ℝ := min α (1 - α)
  have hc : 0 < c := lt_min hα0 (sub_pos.mpr hα1)
  have hpow : Summable fun m : ℕ ↦ c⁻¹ * (‖z‖ ^ m / (m ! : ℝ)) :=
    (Real.summable_pow_div_factorial ‖z‖).mul_left c⁻¹
  refine .of_norm_bounded hpow fun m ↦ ?_
  have hden_ge : c ≤ |-(α : ℝ) + m| := by
    rcases m with _ | m
    · rw [Nat.cast_zero, add_zero, abs_neg, abs_of_pos hα0]
      exact min_le_left _ _
    · have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hpos : 0 < -(α : ℝ) + (m + 1 : ℕ) := by linarith
      rw [abs_of_pos hpos]
      exact (min_le_right α (1 - α)).trans (by linarith)
  have hden_C : c ≤ ‖-(α : ℂ) + (m : ℂ)‖ := by
    rw [show -(α : ℂ) + (m : ℂ) = ((-(α : ℝ) + (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact hden_ge
  have hinv_den : (‖-(α : ℂ) + (m : ℂ)‖)⁻¹ ≤ c⁻¹ := inv_anti₀ hc hden_C
  rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast]
  calc
    ‖z‖ ^ m / ((m ! : ℝ) * ‖-(α : ℂ) + (m : ℂ)‖)
        = (‖-(α : ℂ) + (m : ℂ)‖)⁻¹ * (‖z‖ ^ m / (m ! : ℝ)) := by ring
    _ ≤ c⁻¹ * (‖z‖ ^ m / (m ! : ℝ)) := by gcongr

theorem inv_rpow_pos_of_ne {b h : ℝ} (hh : h ≠ 0) :
    0 < ((h ^ 2) ^ b)⁻¹ :=
  inv_pos.mpr (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) b)

private lemma inv_rpow_neg_inv {b h : ℝ} (hb : 0 < b) (hh : h ≠ 0) :
    (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (-(b⁻¹ : ℂ))) = ((h ^ 2 : ℝ) : ℂ) := by
  have hh_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hbase : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
  rw [show -(b⁻¹ : ℂ) = ((-b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hbase.le]
  congr 1
  rw [Real.inv_rpow (Real.rpow_nonneg hh_pos.le b), Real.rpow_neg (Real.rpow_nonneg hh_pos.le b),
    inv_inv, ← Real.rpow_mul hh_pos.le, mul_inv_cancel₀ hb.ne', Real.rpow_one]

theorem xiSeries_term_summable_shifted {α b h βSq g ω : ℝ} (hα1 : α < 1)
    (hh : h ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Summable fun i : ℕ ↦
      (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + m : ℂ) - α) /
        (((i + m : ℂ) - α) * (((i + m).factorial : ℝ) : ℂ))) *
        (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ)) ^ (i + m) := by
  let r : ℝ := ((h ^ 2) ^ b)⁻¹
  have hr : 0 < r := inv_rpow_pos_of_ne hh
  have hα_lt : 0 < 1 - α := sub_pos.mpr hα1
  have h_inj : Function.Injective (fun i : ℕ ↦ i + m) := fun i j hij ↦ Nat.add_right_cancel hij
  have hpow : Summable fun i : ℕ ↦
      (r ^ (-α) / (1 - α)) * ((r * |ω * βSq * g ^ 2|) ^ (i + m) / (((i + m).factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial (r * |ω * βSq * g ^ 2|)).comp_injective h_inj).mul_left _
  refine .of_norm_bounded hpow fun i ↦ ?_
  have hm_real : (1 : ℝ) ≤ ((i + m : ℕ) : ℝ) :=
    by exact_mod_cast Nat.le_add_left m i |>.trans' hm
  have hden_pos : 0 < ((i + m : ℕ) : ℝ) - α := by linarith
  have hden_ge : 1 - α ≤ ((i + m : ℕ) : ℝ) - α := by linarith
  have hden_C : ‖((i + m : ℕ) : ℂ) - (α : ℂ)‖ = ((i + m : ℕ) : ℝ) - α := by
    rw [show ((i + m : ℕ) : ℂ) - (α : ℂ) = ((((i + m : ℕ) : ℝ) - α : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hr_norm : ‖(r : ℂ) ^ (((i + m : ℕ) : ℂ) - (α : ℂ))‖ = r ^ (-α) * r ^ (i + m) := by
    rw [show ((i + m : ℕ) : ℂ) - (α : ℂ) = ((((i + m : ℕ) : ℝ) - α : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.ofReal_re, sub_eq_add_neg, add_comm,
      Real.rpow_add hr, Real.rpow_natCast]
  have hfac_C : ‖(((i + m).factorial : ℝ) : ℂ)‖ = ((i + m).factorial : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have harg_norm :
      ‖(Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ)) ^ (i + m)‖ =
        |ω * βSq * g ^ 2| ^ (i + m) := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      ← abs_mul, ← abs_mul, mul_assoc]
  have hcast : ((i + m : ℂ) - (α : ℂ)) = ((i + m : ℕ) : ℂ) - (α : ℂ) := by push_cast; rfl
  rw [norm_mul, norm_div, norm_mul, hcast, hr_norm, hden_C, hfac_C, harg_norm]
  have hfac_pos : (0 : ℝ) < ((i + m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    r ^ (-α) * r ^ (i + m) / ((((i + m : ℕ) : ℝ) - α) * ((i + m).factorial : ℝ)) *
          |ω * βSq * g ^ 2| ^ (i + m)
        = (r ^ (-α) * (r ^ (i + m) * |ω * βSq * g ^ 2| ^ (i + m))) /
            ((((i + m : ℕ) : ℝ) - α) * ((i + m).factorial : ℝ)) := by ring
    _ ≤ (r ^ (-α) * (r ^ (i + m) * |ω * βSq * g ^ 2| ^ (i + m))) /
          ((1 - α) * ((i + m).factorial : ℝ)) := by gcongr
    _ = (r ^ (-α) / (1 - α)) * ((r * |ω * βSq * g ^ 2|) ^ (i + m) / ((i + m).factorial : ℝ)) := by
        rw [mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring

private lemma sector_pg_eq_xi_tsum {K : ℕ} (hK : 0 < K) {lam b h βSq g ω : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq) (hg : g ≠ 0) (hω : ω ≠ 0) :
    -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
        ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
        regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2) ^ b : ℝ) : ℂ)) =
      -((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ) +
        ((Real.pi * b⁻¹ * lam / K : ℝ) : ℂ) * ∑' i : ℕ,
          (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - b⁻¹) /
            (((i + 1 : ℂ) - b⁻¹) * (((i + 1).factorial : ℝ) : ℂ))) *
            (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ)) ^ (i + 1) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  let r : ℝ := ((h ^ 2) ^ b)⁻¹
  have hr : 0 < r := inv_rpow_pos_of_ne hh
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hΓ_ne : Complex.Gamma (-(α : ℂ)) ≠ 0 := by
    rw [show -(α : ℂ) = ((-α : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    refine Complex.ofReal_ne_zero.mpr (Real.Gamma_ne_zero fun n ↦ ?_)
    intro hn
    have h_neg : α = (n : ℝ) := by linarith
    rcases n with _ | n
    · simp only [Nat.cast_zero] at h_neg; linarith
    · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith
  have hr_pow_α : r ^ α = (h ^ 2)⁻¹ := by
    rw [show r = ((h ^ 2) ^ b)⁻¹ from rfl,
      Real.inv_rpow (Real.rpow_nonneg (sq_nonneg h) b),
      ← Real.rpow_mul (sq_nonneg h), mul_inv_cancel₀ hb0.ne', Real.rpow_one]
  let μk : ℝ := ω * (βSq * g ^ 2 * r)
  have hpos_fac : 0 < βSq * g ^ 2 * r := mul_pos (mul_pos hβ (sq_pos_of_ne_zero hg)) hr
  have hμk : μk ≠ 0 := mul_ne_zero hω hpos_fac.ne'
  have harg : -Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
      (((h ^ 2) ^ b : ℝ) : ℂ) = -Complex.I * (μk : ℂ) := by
    dsimp only [μk, r]
    push_cast
    ring
  have hsign_μk : Real.sign μk = Real.sign ω := by
    dsimp only [μk]
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · rw [Real.sign_of_neg hlt, Real.sign_of_neg (mul_neg_of_neg_of_pos hlt hpos_fac)]
    · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos hgt hpos_fac)]
  have habs_μk : |μk| ^ α * h ^ 2 = |ω| ^ α * βSq ^ α * |g| ^ (2 * α) := by
    have habs_eq : |μk| = |ω| * βSq * |g| ^ 2 * r := by
      dsimp only [μk]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_pow, abs_of_pos hr]
      ring
    rw [habs_eq, Real.mul_rpow (by positivity) hr.le,
      Real.mul_rpow (by positivity) (pow_nonneg (abs_nonneg _) 2),
      Real.mul_rpow (abs_nonneg ω) hβ.le, ← Real.rpow_natCast |g| 2,
      ← Real.rpow_mul (abs_nonneg _), hr_pow_α]
    have hh0 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    rw [show ((2 : ℕ) : ℝ) * α = 2 * α by rfl]
    field_simp [hh0]
  have h_gam := neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hμk
  have hiz0 : -Complex.I * (μk : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hμk)
  have hcpow_id : (-Complex.I * (μk : ℂ)) ^ (α : ℂ) * (-Complex.I * (μk : ℂ)) ^ (-(α : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hiz0, add_neg_cancel, Complex.cpow_zero]
  have h_pref_k :
      -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          ((βSq ^ α / K : ℝ) : ℂ) * ((|g| ^ (2 * α) : ℝ) : ℂ) *
          ((-Complex.I * (μk : ℂ)) ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))) =
        ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) := by
    have hreal_pref :
        -(Real.pi * lam / cAlpha α * |ω| ^ α) * (βSq ^ α / K) * |g| ^ (2 * α) =
          (Real.pi * α * lam * h ^ 2 / K) * -(|μk| ^ α / (α * cAlpha α)) := by
      have hK_neR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hc0 : cAlpha α ≠ 0 := cAlpha_ne_zero hα0 hα1
      calc
        -(Real.pi * lam / cAlpha α * |ω| ^ α) * (βSq ^ α / K) * |g| ^ (2 * α)
            = -(Real.pi * lam / (cAlpha α * K)) * (|ω| ^ α * βSq ^ α * |g| ^ (2 * α)) := by
              ring
        _ = -(Real.pi * lam / (cAlpha α * K)) * (|μk| ^ α * h ^ 2) := by rw [← habs_μk]
        _ = (Real.pi * α * lam * h ^ 2 / K) * -(|μk| ^ α / (α * cAlpha α)) := by
            field_simp [hc0, hα0.ne', hK_neR]
    have h_lhs_rw :
        -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            ((βSq ^ α / K : ℝ) : ℂ) * ((|g| ^ (2 * α) : ℝ) : ℂ) =
          ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) *
            -((((|μk| ^ α / (α * cAlpha α) : ℝ) : ℂ)) *
              (1 - Complex.I * (Real.sign μk : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
      rw [hsign_μk]
      have hC := congrArg Complex.ofReal hreal_pref
      calc
        -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              ((βSq ^ α / K : ℝ) : ℂ) * ((|g| ^ (2 * α) : ℝ) : ℂ)
            = (((-(Real.pi * lam / cAlpha α * |ω| ^ α) * (βSq ^ α / K) *
                |g| ^ (2 * α) : ℝ) : ℂ)) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_neg]
              ring
        _ = (((Real.pi * α * lam * h ^ 2 / K * -(|μk| ^ α / (α * cAlpha α)) : ℝ) : ℂ)) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
              rw [hC]
        _ = ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) *
              -((((|μk| ^ α / (α * cAlpha α) : ℝ) : ℂ)) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_neg]
              ring
    rw [h_lhs_rw, ← h_gam, neg_neg, mul_assoc]
    calc
      ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) *
          (((-Complex.I * (μk : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))) *
            ((-Complex.I * (μk : ℂ)) ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))))
          = ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) *
              ((((-Complex.I * (μk : ℂ)) ^ (α : ℂ) *
                  (-Complex.I * (μk : ℂ)) ^ (-(α : ℂ))) *
                (Complex.Gamma (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))))) := by ring
      _ = ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) := by
          rw [hcpow_id, div_self hΓ_ne, mul_one, mul_one]
  have h_b_α : regularizedLowerGamma (-(b⁻¹ : ℂ)) (-Complex.I * (μk : ℂ)) =
      regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μk : ℂ)) := by
    simp only [α, Complex.ofReal_inv]
  rw [harg, h_b_α, regularizedLowerGamma_eq_tsum hα0 hα1, ← mul_assoc]
  have h_pref_b :
      -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
          ((-Complex.I * (μk : ℂ)) ^ (-(α : ℂ)) / Complex.Gamma (-(α : ℂ))) =
        ((Real.pi * b⁻¹ * lam * h ^ 2 / K : ℝ) : ℂ) := by
    simpa only [α] using h_pref_k
  rw [h_pref_b]
  have hsum_m : Summable fun m : ℕ ↦
      (Complex.I * (μk : ℂ)) ^ m / ((m ! : ℂ) * (-(α : ℂ) + m)) := by
    simpa [neg_neg] using summable_regularizedGamma_series_pos hα0 hα1 (-Complex.I * (μk : ℂ))
  have hsplit := tsum_nat_split hsum_m
  have htsum_eq :
      (∑' m : ℕ, (-(-Complex.I * (μk : ℂ))) ^ m / ((m ! : ℂ) * (-(α : ℂ) + m))) =
        -(α : ℂ)⁻¹ + ∑' i : ℕ,
          (Complex.I * (μk : ℂ)) ^ (i + 1) /
            (((i + 1).factorial : ℂ) * (-(α : ℂ) + (i + 1))) := by
    have hneg : -(-Complex.I * (μk : ℂ)) = Complex.I * (μk : ℂ) := by ring
    simp_rw [hneg]
    refine hsplit.trans (congrArg₂ (· + ·) (by simp) (tsum_congr fun i ↦ ?_))
    push_cast
    ring_nf
  rw [htsum_eq, mul_add]
  have h_const : ((Real.pi * α * lam * h ^ 2 / K : ℝ) : ℂ) * -(α : ℂ)⁻¹ =
      -((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ) := by
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
    push_cast
    field_simp [hαC]
  rw [h_const]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hr_term : ((h ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (i + 1) = (r : ℂ) ^ ((i + 1 : ℂ) - α) := by
    have hr0 : ((h ^ 2 : ℝ) : ℂ) = (r : ℂ) ^ (-(α : ℂ)) := by
      simpa [α, r] using (inv_rpow_neg_inv hb0 hh).symm
    rw [hr0, ← Complex.cpow_natCast (r : ℂ) (i + 1), ← Complex.cpow_add _ _ hrC_ne]
    congr 1
    push_cast
    ring
  have h_mu_pow : (Complex.I * (μk : ℂ)) ^ (i + 1) =
      (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ)) ^ (i + 1) *
        (r : ℂ) ^ (i + 1) := by
    have hmu_eq : Complex.I * (μk : ℂ) =
        (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ)) * (r : ℂ) := by
      dsimp only [μk]
      push_cast
      ring
    rw [hmu_eq, mul_pow]
  rw [h_mu_pow, ← hr_term]
  push_cast [α, r]
  ring

/-- Algebraic identification connecting the Taylor series `xiSeries b⁻¹ b h βSq Gc ω` to the
incomplete-gamma exponent in `pgUCASectored b⁻¹ b h βSq Gc ω`
(`CF.tex:109` vs `Characterization.tex:5, 9`). -/
theorem xiSeries_eq_pgUCASectored_exponent {K : ℕ} (hK : 0 < K) {lam b h βSq : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq) {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0)
    {ω : ℝ} (hω : ω ≠ 0) :
    ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiSeries b⁻¹ b h βSq Gc ω =
      -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          pgUCASectored b⁻¹ b h βSq Gc ω +
        ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) := by
  have h_sector : ∀ k : Fin K,
      -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
          regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ)) =
        -((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ) +
          ((Real.pi * b⁻¹ * lam / K : ℝ) : ℂ) * ∑' i : ℕ,
            (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - b⁻¹) /
              (((i + 1 : ℂ) - b⁻¹) * (((i + 1).factorial : ℝ) : ℂ))) *
              (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1) :=
    fun k ↦ sector_pg_eq_xi_tsum hK hb hh hβ (hG_ne k) hω
  rw [pgUCASectored_def, xiSeries_def]
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  calc
    ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * (((K : ℝ)⁻¹ : ℂ) * ∑ k : Fin K, ∑' i : ℕ,
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - (b⁻¹ : ℝ)) /
          (((i + 1 : ℂ) - (b⁻¹ : ℝ)) * (((i + 1).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1))
        = ∑ k : Fin K, ((Real.pi * b⁻¹ * lam / K : ℝ) : ℂ) * ∑' i : ℕ,
            (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - b⁻¹) /
              (((i + 1 : ℂ) - b⁻¹) * (((i + 1).factorial : ℝ) : ℂ))) *
              (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast
          ring
    _ = (∑ k : Fin K, (-((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ) +
            ((Real.pi * b⁻¹ * lam / K : ℝ) : ℂ) * ∑' i : ℕ,
              (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - b⁻¹) /
                (((i + 1 : ℂ) - b⁻¹) * (((i + 1).factorial : ℝ) : ℂ))) *
                (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1))) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hsum_cancel : (K : ℂ) * -((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ) +
              ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) = 0 := by
            push_cast
            field_simp [hK_ne]
            ring
          rw [add_right_comm, hsum_cancel, zero_add]
    _ = (∑ k : Fin K,
            -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2) ^ b : ℝ) : ℂ))) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ (h_sector k).symm
    _ = -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ∑ k : Fin K, ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
            regularizedLowerGamma (-b⁻¹)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ))) +
          ((Real.pi * lam * h ^ 2 : ℝ) : ℂ) := by
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          push_cast
          ring

/-- Exact equality `psiUCASectored lam b⁻¹ b h βSq Gc ω = exp(π b⁻¹ λ Ξ(b⁻¹, ω))` (`eq:Expansion2`,
`eq:CF_Series`) for all `ω : ℝ`. -/
theorem psiUCASectored_eq_exp_xiSeries {K : ℕ} (hK : 0 < K) {lam b h βSq : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq) {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0) (ω : ℝ) :
    psiUCASectored lam b⁻¹ b h βSq Gc ω =
      Complex.exp (((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiSeries b⁻¹ b h βSq Gc ω) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp [psiUCASectored_def]
  · rw [psiUCASectored_def, ite_eq_right hω,
      xiSeries_eq_pgUCASectored_exponent hK hb hh hβ hG_ne hω]

/-- Entire Taylor series representation (`Characterization.tex:5, 9`, `eq:Expansion2`,
`eq:CF_Series`) of the sectored UCA interference characteristic function for all `ω : ℝ`, valid
for any nonnegative constant fading `0 ≤ βSq` and arbitrary sector gains `Gc`. -/
theorem charFun_losInterference_ucaSectored_eq_exp_xiSeries {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 ≤ βSq)
    {Gc : Fin K → ℝ}
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M_ppp b h (sectorArrayGain Gc) ⊤)) ω =
      Complex.exp (((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiSeries b⁻¹ b h βSq Gc ω) := by
  rw [charFun_losInterference_ucaSectored_eq_psiUCASectored_of_nonneg hK hlam hb hh hβ Gc hP ω]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · rcases eq_or_lt_of_le hβ with rfl | hβpos
    · simp [xiSeries_def]
    · have hne : ¬ (ω = 0 ∨ βSq = 0) := by
        rintro (rfl | rfl)
        · exact hω rfl
        · exact hβpos.ne' rfl
      rw [ite_eq_right hne]
      congr 1
      have hb0 : 0 < b := zero_lt_one.trans hb
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have h_each : ∀ k : Fin K,
          (if Gc k = 0 then (0 : ℂ) else
            -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2) ^ b : ℝ) : ℂ)) +
              ((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ)) =
            ((Real.pi * b⁻¹ * lam / K : ℝ) : ℂ) * ∑' i : ℕ,
              (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - b⁻¹) /
                (((i + 1 : ℂ) - b⁻¹) * (((i + 1).factorial : ℝ) : ℂ))) *
                (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1) := by
        intro k
        by_cases hg : Gc k = 0
        · simp [hg]
        · rw [ite_eq_right hg, sector_pg_eq_xi_tsum hK hb hh hβpos hg hω]
          ring
      have h_bdry_sum :
          ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ Gc k ≠ 0),
              ((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ) =
            ((Real.pi * lam * h ^ 2 *
              (((Finset.univ.filter fun k : Fin K ↦ Gc k ≠ 0).card : ℝ) / K) : ℝ) : ℂ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
      have h_lhs_split :
          -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
              (((βSq ^ b⁻¹ / K : ℝ) : ℂ) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ Gc k ≠ 0),
                  ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                    regularizedLowerGamma (-(b⁻¹ : ℂ))
                      (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                        (((h ^ 2) ^ b : ℝ) : ℂ))) +
            ((Real.pi * lam * h ^ 2 *
              (((Finset.univ.filter fun k : Fin K ↦ Gc k ≠ 0).card : ℝ) / K) : ℝ) : ℂ) =
            ∑ k : Fin K,
              (if Gc k = 0 then (0 : ℂ) else
                -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
                    (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                    ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                    regularizedLowerGamma (-(b⁻¹ : ℂ))
                      (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                        (((h ^ 2) ^ b : ℝ) : ℂ)) +
                  ((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ)) := by
        have h_ite_filter :
            (∑ k : Fin K,
              (if Gc k = 0 then (0 : ℂ) else
                -((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
                    (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                    ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                    regularizedLowerGamma (-(b⁻¹ : ℂ))
                      (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                        (((h ^ 2) ^ b : ℝ) : ℂ)) +
                  ((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ))) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ Gc k ≠ 0),
                (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
                    (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                    ((βSq ^ b⁻¹ / K : ℝ) : ℂ) * ((|Gc k| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                    regularizedLowerGamma (-(b⁻¹ : ℂ))
                      (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                        (((h ^ 2) ^ b : ℝ) : ℂ)) +
                  ((Real.pi * lam * h ^ 2 / K : ℝ) : ℂ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hg : Gc k = 0 <;> simp [hg]
        rw [h_ite_filter, Finset.sum_add_distrib, h_bdry_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [h_lhs_split]
      simp_rw [h_each]
      rw [xiSeries_def, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring

/-! ### Ground-plane `h → 0⁺` limit of `Ξ(α, ω)` (`Characterization.tex:13`) -/

private lemma tendsto_inv_sq_rpow_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun h : ℝ ↦ ((h ^ 2) ^ b)⁻¹) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := (C⁻¹) ^ (2 * b)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (inv_pos.mpr hC) _
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, hhδ⟩
  have hpow : h ^ (2 * b) < C⁻¹ := by
    have hlt := Real.rpow_lt_rpow hh0.le hhδ (by positivity : 0 < 2 * b)
    have hδ_pow : δ ^ (2 * b) = C⁻¹ := by
      dsimp only [δ]
      rw [← Real.rpow_mul (inv_pos.mpr hC).le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
    rwa [hδ_pow] at hlt
  have hsq : (h ^ 2) ^ b = h ^ (2 * b) := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh0.le]
    norm_num
  have hinv_gt : C < ((h ^ 2) ^ b)⁻¹ := by
    rw [hsq, ← inv_inv C]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hh0 _) hpow
  exact (le_max_left M 1).trans hinv_gt.le

private lemma tendsto_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {L : ι → ℂ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Ground-plane `h → 0⁺` limit (`Characterization.tex:13`):
`Ξ(b⁻¹, ω) → (-j ω)^{b⁻¹} Γ(-b⁻¹) βSq^{b⁻¹} G_avg^{(b⁻¹)}`. -/
theorem tendsto_xiSeries_zero_right {K : ℕ} (hK : 0 < K) {b βSq : ℝ} (hb : 1 < b)
    (hβ : 0 < βSq) {Gc : Fin K → ℝ} (hG_ne : ∀ k, Gc k ≠ 0) (ω : ℝ) :
    Tendsto (fun h : ℝ ↦ xiSeries b⁻¹ b h βSq Gc ω) (𝓝[>] 0)
      (𝓝 ((-Complex.I * (ω : ℂ)) ^ (b⁻¹ : ℂ) * Complex.Gamma (-(b⁻¹ : ℂ)) *
        ((βSq ^ b⁻¹ * sectoredMeanPowerGain Gc b⁻¹ : ℝ) : ℂ))) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  rcases eq_or_ne ω 0 with rfl | hω
  · simp only [xiSeries_zero, Complex.ofReal_zero, mul_zero]
    rw [Complex.zero_cpow (inv_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne')), zero_mul, zero_mul]
    exact tendsto_const_nhds
  · have hT := tendsto_inv_sq_rpow_nhdsGT_zero hb0
    have hpg_lim : Tendsto (fun h : ℝ ↦ pgUCASectored α b h βSq Gc ω) (𝓝[>] 0)
        (𝓝 ((βSq ^ α * sectoredMeanPowerGain Gc α : ℝ) : ℂ)) := by
      have hsum_lim : Tendsto
          (fun h : ℝ ↦ ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) *
            regularizedLowerGamma (-α)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
                (((h ^ 2) ^ b : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 (∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) * 1)) := by
        refine tendsto_finset_sum_c Finset.univ fun k _ ↦ ?_
        have hμk : ω * βSq * Gc k ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hω hβ.ne') (pow_ne_zero 2 (hG_ne k))
        have hγ := (tendsto_regularizedLowerGamma_atTop hα0 hα1 hμk).comp hT
        have heq : (fun h : ℝ ↦ ((|Gc k| ^ (2 * α) : ℝ) : ℂ) * regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ) /
              (((h ^ 2) ^ b : ℝ) : ℂ))) =
            fun h : ℝ ↦ ((|Gc k| ^ (2 * α) : ℝ) : ℂ) * regularizedLowerGamma (-(α : ℂ))
              (-Complex.I * ((ω * βSq * Gc k ^ 2 : ℝ) : ℂ) * (((h ^ 2) ^ b)⁻¹ : ℝ)) := by
          ext h
          push_cast
          ring_nf
        rw [heq]
        exact tendsto_const_nhds.mul hγ
      have hscaled := hsum_lim.const_mul ((βSq ^ α / K : ℝ) : ℂ)
      have h_target : ((βSq ^ α / K : ℝ) : ℂ) * ∑ k : Fin K, ((|Gc k| ^ (2 * α) : ℝ) : ℂ) * 1 =
          ((βSq ^ α * sectoredMeanPowerGain Gc α : ℝ) : ℂ) := by
        rw [sectoredMeanPowerGain_def]
        simp_rw [mul_one]
        push_cast
        rw [← Complex.ofReal_sum]
        ring
      rw [h_target] at hscaled
      exact hscaled.congr fun h ↦ (pgUCASectored_def α b h βSq Gc ω).symm
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        xiSeries α b h βSq Gc ω =
          ((-(|ω| ^ α / (α * cAlpha α) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) *
            pgUCASectored α b h βSq Gc ω +
            ((α⁻¹ * h ^ 2 : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh0 : 0 < h)
      have hid := xiSeries_eq_pgUCASectored_exponent hK (lam := 1) hb hh0.ne' hβ hG_ne hω
      have hpref_ne : ((Real.pi * α * 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα0.ne') one_ne_zero)
      apply mul_left_cancel₀ hpref_ne
      change ((Real.pi * b⁻¹ * 1 : ℝ) : ℂ) * xiSeries b⁻¹ b h βSq Gc ω = _ at hid
      rw [hid]
      push_cast [α]
      have hpi_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hb_C : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
      field_simp [hpi_C, hb_C]
    have h_gam :
        ((-((|ω| ^ α / (α * cAlpha α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)))) =
          (-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) := by
      have h := congrArg Neg.neg (neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hω)
      rw [neg_neg] at h
      rw [h]
      push_cast
      ring
    have h_h2 : Tendsto (fun h : ℝ ↦ ((α⁻¹ * h ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun h : ℝ ↦ ((α⁻¹ * h ^ 2 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 2))
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim := ((tendsto_const_nhds.mul hpg_lim).add h_h2).congr' (hev.mono fun _ h ↦ h.symm)
    rw [add_zero, h_gam] at hlim
    simpa [α, Complex.ofReal_inv] using hlim

/-- For `0 < α < 1` and `ω ≠ 0`, `(-i ω)^α Γ(-α)` has strictly negative real part (so the
`h = 0` exponent satisfies `Re(Ξ) < 0`). -/
theorem re_neg_I_cpow_mul_gamma_neg_lt_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ω : ℝ} (hω : ω ≠ 0) :
    ((-Complex.I * (ω : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ))).re < 0 := by
  have h := congrArg Neg.neg (neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hω)
  rw [neg_neg] at h
  rw [h]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero,
    mul_one, Left.neg_neg_iff]
  exact div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hω) _)
    (mul_pos hα0 (cAlpha_pos hα0 hα1))

/-! ### Shift separation `Ξ'` (`eq:VarXiPrimeFormula`) and interference variance `σ_h²` -/

/-- Shifted series `Ξ'(α, ω)` starting at `i = 2` (`Characterization.tex:17`,
`eq:VarXiPrimeFormula`). -/
def xiPrimeSeries {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) : ℂ :=
  ((K : ℝ)⁻¹ : ℂ) * ∑ k : Fin K, ∑' i : ℕ,
    (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 2 : ℂ) - α) /
      (((i + 2 : ℂ) - α) * (((i + 2).factorial : ℝ) : ℂ))) *
      (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 2)

theorem xiPrimeSeries_def {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) (ω : ℝ) :
    xiPrimeSeries α b h βSq Gc ω =
      ((K : ℝ)⁻¹ : ℂ) * ∑ k : Fin K, ∑' i : ℕ,
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 2 : ℂ) - α) /
          (((i + 2 : ℂ) - α) * (((i + 2).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 2) := by
  rfl

@[simp]
theorem xiPrimeSeries_zero {K : ℕ} (α b h βSq : ℝ) (Gc : Fin K → ℝ) :
    xiPrimeSeries α b h βSq Gc 0 = 0 := by
  simp [xiPrimeSeries_def]

/-- Shift separation identity (`Characterization.tex:17`, `eq:VarXiPrimeFormula`):
`Ξ(α, ω) = Ξ'(α, ω) + ((h²)^{-b})^{1 - α} / (1 - α) · j ω βSq G_avg^{(1)}`. -/
theorem xiSeries_eq_xiPrimeSeries_add_shift {K : ℕ} {α b h βSq : ℝ} (hα1 : α < 1)
    (hh : h ≠ 0) (Gc : Fin K → ℝ) (ω : ℝ) :
    xiSeries α b h βSq Gc ω =
      xiPrimeSeries α b h βSq Gc ω +
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (1 - (α : ℂ)) / (1 - (α : ℂ))) *
          Complex.I * (ω : ℂ) * ((βSq * sectoredMeanPowerGain Gc 1 : ℝ) : ℂ) := by
  rw [xiSeries_def, xiPrimeSeries_def, sectoredMeanPowerGain_one]
  have hsplit : ∀ k : Fin K,
      (∑' i : ℕ, (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - α) /
          (((i + 1 : ℂ) - α) * (((i + 1).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1)) =
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (1 - (α : ℂ)) / (1 - (α : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) +
          ∑' i : ℕ, (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 2 : ℂ) - α) /
            (((i + 2 : ℂ) - α) * (((i + 2).factorial : ℝ) : ℂ))) *
            (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 2) := by
    intro k
    have hs : Summable fun i : ℕ ↦
        (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ ((i + 1 : ℂ) - α) /
          (((i + 1 : ℂ) - α) * (((i + 1).factorial : ℝ) : ℂ))) *
          (Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gc k ^ 2 : ℝ) : ℂ)) ^ (i + 1) := by
      simpa using xiSeries_term_summable_shifted (α := α) (b := b) (h := h) (βSq := βSq)
        (g := Gc k) (ω := ω) hα1 hh (m := 1) le_rfl
    have hsp := tsum_nat_split hs
    refine hsp.trans (congrArg₂ (· + ·) ?_ (tsum_congr fun i ↦ ?_))
    · simp only [Nat.cast_zero, zero_add, Nat.factorial_one, Nat.cast_one, Complex.ofReal_one,
        mul_one, pow_one]
    · push_cast
      ring_nf
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  rw [add_comm]
  congr 1
  simp_rw [← Finset.mul_sum]
  push_cast
  ring

/-- Scaled shift form of `xiSeries` with `meanLosInterferenceUCA`:
`π b⁻¹ λ Ξ(b⁻¹, ω) = π b⁻¹ λ Ξ'(b⁻¹, ω) + j ω μ_h`. -/
theorem scaled_xiSeries_eq_scaled_xiPrimeSeries_add_mean {K : ℕ} (lam : ℝ) {b h βSq : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (Gc : Fin K → ℝ) (ω : ℝ) :
    ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiSeries b⁻¹ b h βSq Gc ω =
      ((Real.pi * b⁻¹ * lam : ℝ) : ℂ) * xiPrimeSeries b⁻¹ b h βSq Gc ω +
        Complex.I * (ω : ℂ) *
          (meanLosInterferenceUCA lam b h βSq (sectoredMeanPowerGain Gc 1) : ℂ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  rw [xiSeries_eq_xiPrimeSeries_add_shift hα1 hh Gc ω, mul_add]
  congr 1
  have hr : 0 < ((h ^ 2) ^ b)⁻¹ := inv_rpow_pos_of_ne hh
  have hpow : (((((h ^ 2) ^ b)⁻¹ : ℝ) : ℂ) ^ (1 - ((b⁻¹ : ℝ) : ℂ))) =
      (((h ^ 2) ^ (1 - b) : ℝ) : ℂ) := by
    rw [show 1 - ((b⁻¹ : ℝ) : ℂ) = ((1 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le]
    congr 1
    rw [Real.inv_rpow (Real.rpow_nonneg (sq_nonneg h) b), ← Real.rpow_neg (Real.rpow_nonneg
      (sq_nonneg h) b), ← Real.rpow_mul (sq_nonneg h)]
    congr 1
    field_simp [hb0.ne']
    ring
  rw [hpow, meanLosInterferenceUCA_def]
  have h1b : (1 - ((b⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    rw [show (1 - ((b⁻¹ : ℝ) : ℂ)) = ((1 - b⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hα1).ne'
  have hbm1 : ((b - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hb).ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  push_cast
  field_simp [h1b, hbm1, hbC]

/-- Aggregate UCA interference variance
`σ_h² = (π λ / (2b - 1)) · (h²)^{1 - 2b} · βSq² · G_avg^{(2)}` from `Characterization.tex:15, 26`,
where `Gavg2 = G_avg^{(2)} = (1 / K) ∑_k G_c(k)⁴`. -/
def ucaInterferenceVariance (lam b h βSq Gavg2 : ℝ) : ℝ :=
  Real.pi * lam * (b⁻¹ / (2 - b⁻¹)) * (h ^ 2) ^ (1 - 2 * b) * βSq ^ 2 * Gavg2

theorem ucaInterferenceVariance_def (lam b h βSq Gavg2 : ℝ) :
    ucaInterferenceVariance lam b h βSq Gavg2 =
      Real.pi * lam * (b⁻¹ / (2 - b⁻¹)) * (h ^ 2) ^ (1 - 2 * b) * βSq ^ 2 * Gavg2 := by
  rfl

theorem ucaInterferenceVariance_eq_div (lam : ℝ) {b : ℝ} (hb0 : b ≠ 0) (h : ℝ)
    (b2 : 2 * b - 1 ≠ 0) (βSq Gavg2 : ℝ) :
    ucaInterferenceVariance lam b h βSq Gavg2 =
      Real.pi * lam / (2 * b - 1) * (h ^ 2) ^ (1 - 2 * b) * βSq ^ 2 * Gavg2 := by
  rw [ucaInterferenceVariance_def]
  have h2b : 2 - b⁻¹ ≠ 0 := by
    intro h0
    apply b2
    have hinv : b⁻¹ = 2 := by linarith
    have hb_half := congrArg Inv.inv hinv
    rw [inv_inv] at hb_half
    linarith
  have hid : b⁻¹ / (2 - b⁻¹) = (2 * b - 1)⁻¹ := by
    field_simp [hb0, b2, h2b]
  rw [hid]
  ring

theorem ucaInterferenceVariance_nonneg {lam b h βSq Gavg2 : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    (hG : 0 ≤ Gavg2) : 0 ≤ ucaInterferenceVariance lam b h βSq Gavg2 := by
  rw [ucaInterferenceVariance_def]
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have h2α : 0 < 2 - b⁻¹ := by linarith
  have hpow : 0 ≤ (h ^ 2) ^ (1 - 2 * b) := Real.rpow_nonneg (sq_nonneg h) _
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  positivity

theorem ucaInterferenceVariance_pos {lam b h βSq Gavg2 : ℝ} (hlam : 0 < lam) (hb : 1 < b)
    (hh : h ≠ 0) (hβ : βSq ≠ 0) (hG : 0 < Gavg2) :
    0 < ucaInterferenceVariance lam b h βSq Gavg2 := by
  rw [ucaInterferenceVariance_def]
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hα0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hα1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have h2α : 0 < 2 - b⁻¹ := by linarith
  have hpow : 0 < (h ^ 2) ^ (1 - 2 * b) := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hβ2 : 0 < βSq ^ 2 := sq_pos_of_ne_zero hβ
  positivity

end Papers.arxiv_2202_10363
