module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06385.QuadraticReduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Real Quadratic Perfect Form Class Criteria

This module proves the real quadratic perfect-form class counting criteria via embedding-ratio
intervals and Galois conjugation:

- `Papers.arxiv_2207_06385.quadratic_unaryHomothetyEquiv_of_ratio_eq`: equal embedding ratios
  imply `UnaryHomothetyEquiv` in a real quadratic field.
- `Papers.arxiv_2207_06385.quadratic_not_isPerfectUnary_of_strict_ratio_btwn`: no perfect unary
  form lies strictly between two forms with equal minimum sharing only `±x₀`.
- `Papers.arxiv_2207_06385.quadratic_perfectUnaryClassCount_eq_one_iff_isUnitReducible`:
  `perfectUnaryClassCount K = 1 ↔ IsUnitReducible K`.
- `Papers.arxiv_2207_06385.quadratic_perfectUnaryClassCount_eq_two_of_two_forms`: fundamental
  interval criterion showing `perfectUnaryClassCount K = 2` from two inequivalent adjacent
  perfect forms bridged by an infinite-order unit.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 4 (Proofs of Theorems 1
  and 2).

## Formalization Notes

None.
-/

public section

open NumberField NumberField.Units Module
open scoped NumberField

namespace Papers.arxiv_2207_06385

section QuadraticPerfectClassCriteria

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

omit [IsTotallyReal K] in
private theorem isPerfectUnary_tp {a : K} (ha : IsPerfectUnary a) : IsTotallyPositive a :=
  ((isPerfectUnary_iff a).mp ha).1

omit [IsTotallyReal K] in
private theorem isReducedUnary_tp {a : K} (ha : IsReducedUnary a) : IsTotallyPositive a :=
  ((isReducedUnary_iff a).mp ha).1

/-- In a totally real quadratic field with embeddings `σ₁ ≠ σ₂`, two totally positive elements
with equal embedding ratio `σ₂ a / σ₁ a = σ₂ b / σ₁ b` are positive rational multiples of one
another, hence `UnaryHomothetyEquiv a b`. -/
theorem quadratic_unaryHomothetyEquiv_of_ratio_eq {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) {a b : K} (ha : IsTotallyPositive a)
    (hb : IsTotallyPositive b) (hratio : σ₂ a / σ₁ a = σ₂ b / σ₁ b) :
    UnaryHomothetyEquiv a b := by
  have hb1 : σ₁ b ≠ 0 := (hb.pos_of_ringHom_real σ₁).ne'
  have hb2 : σ₂ b ≠ 0 := (hb.pos_of_ringHom_real σ₂).ne'
  have ha1 : σ₁ a ≠ 0 := (ha.pos_of_ringHom_real σ₁).ne'
  have hab : σ₁ (a / b) = σ₂ (a / b) := by
    rw [map_div₀, map_div₀]
    field_simp
    have h1 := hratio
    field_simp at h1
    linarith
  let q : ℚ := Algebra.trace ℚ K (a / b) / 2
  have hq_eq : a / b = (q : K) := eq_ratCast_of_ringHom_real_eq hne hcov hab
  have hq_pos : 0 < q := by
    rw [← Rat.cast_pos (K := ℝ)]
    have hσq : (q : ℝ) = σ₁ (a / b) := by rw [← map_ratCast σ₁ q, ← hq_eq]
    rw [hσq, map_div₀]
    exact div_pos (ha.pos_of_ringHom_real σ₁) (hb.pos_of_ringHom_real σ₁)
  refine (unaryHomothetyEquiv_iff a b).mpr ⟨q⁻¹, 1, inv_pos.mpr hq_pos, ?_⟩
  have hmul : a = (q : K) * b := (div_eq_iff (hb.ne_zero_of_ringHom_real σ₁)).mp hq_eq
  calc b = ((q⁻¹ * q : ℚ) : K) * b * 1 := by
        rw [inv_mul_cancel₀ hq_pos.ne', Rat.cast_one, one_mul, mul_one]
    _ = ((q⁻¹ : ℚ) : K) * a * (((1 : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
        rw [hmul, Rat.cast_mul]; simp [mul_assoc]

private theorem exists_zpow_ratio_mem_Icc {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) {u : (𝓞 K)ˣ} (hu : 1 < (σ₁ (u : K)) ^ 2)
    {p b : K} (hp : IsTotallyPositive p) (hb : IsTotallyPositive b) :
    ∃ k : ℤ,
      σ₂ (b * ((u : 𝓞 K) : K) ^ 2) / σ₁ (b * ((u : 𝓞 K) : K) ^ 2) ≤
          σ₂ (p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) /
            σ₁ (p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) ∧
        σ₂ (p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) /
            σ₁ (p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) ≤
          σ₂ b / σ₁ b := by
  have hprod : (σ₁ (u : K)) ^ 2 * (σ₂ (u : K)) ^ 2 = 1 :=
    sq_mul_sq_unit_eq_one_of_two_ringHom_real hne hcov u
  have hσ₂_eq : (σ₂ (u : K)) ^ 2 = ((σ₁ (u : K)) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  let r : ℝ := (σ₁ (u : K)) ^ 2
  let B : ℝ := r ^ 2
  have hrpos : 0 < r := by positivity
  have hBgt : 1 < B := one_lt_pow₀ hu (by norm_num)
  have hBpos : 0 < B := by positivity
  have hlogB : 0 < Real.log B := Real.log_pos hBgt
  let ρb : ℝ := σ₂ b / σ₁ b
  let ρp : ℝ := σ₂ p / σ₁ p
  have hρb : 0 < ρb := div_pos (hb.pos_of_ringHom_real σ₂) (hb.pos_of_ringHom_real σ₁)
  have hρp : 0 < ρp := div_pos (hp.pos_of_ringHom_real σ₂) (hp.pos_of_ringHom_real σ₁)
  let y : ℝ := ρp / ρb
  have hy : 0 < y := div_pos hρp hρb
  let k : ℤ := ⌈Real.log y / Real.log B⌉
  have hceil_lo : (k : ℝ) - 1 < Real.log y / Real.log B := by
    linarith [Int.ceil_lt_add_one (Real.log y / Real.log B)]
  have hceil_hi : Real.log y / Real.log B ≤ k := Int.le_ceil _
  have hmul_lo : ((k : ℝ) - 1) * Real.log B < Real.log y := (lt_div_iff₀ hlogB).mp hceil_lo
  have hmul_hi : Real.log y ≤ (k : ℝ) * Real.log B := (div_le_iff₀ hlogB).mp hceil_hi
  have hexp_lo : B ^ ((k : ℝ) - 1) < y := by
    rw [Real.rpow_def_of_pos hBpos, ← Real.exp_log hy]
    exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact hmul_lo)
  have hexp_hi : y ≤ B ^ (k : ℝ) := by
    rw [Real.rpow_def_of_pos hBpos, ← Real.exp_log hy]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hmul_hi)
  have hpow_z : B ^ (k : ℝ) = B ^ k := Real.rpow_intCast B k
  have hpow_m1 : B ^ ((k : ℝ) - 1) = B ^ k * B⁻¹ := by
    rw [Real.rpow_sub hBpos, Real.rpow_one, hpow_z, div_eq_mul_inv]
  rw [hpow_z] at hexp_hi
  rw [hpow_m1] at hexp_lo
  have hB_inv_lo : B⁻¹ ≤ y * B ^ (-k) := by
    rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (zpow_pos hBpos k), mul_comm]
    exact hexp_lo.le
  have hB_one_hi : y * B ^ (-k) ≤ 1 := by
    rw [zpow_neg, ← div_eq_mul_inv, div_le_one (zpow_pos hBpos k)]
    exact hexp_hi
  have hρ_bu : σ₂ (b * ((u : 𝓞 K) : K) ^ 2) / σ₁ (b * ((u : 𝓞 K) : K) ^ 2) = ρb * B⁻¹ := by
    rw [map_mul, map_pow, map_mul, map_pow, hσ₂_eq]
    have hB : B = r * r := sq r
    dsimp only [ρb, r] at *
    have hb1 : σ₁ b ≠ 0 := (hb.pos_of_ringHom_real σ₁).ne'
    have hu1 : (σ₁ (u : K)) ^ 2 ≠ 0 := hrpos.ne'
    rw [hB]; field_simp
  have hρ_pk : σ₂ (p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) /
      σ₁ (p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) = ρp * B ^ (-k) := by
    rw [map_mul, map_mul, sigma_unit_zpow_sq u k σ₁, sigma_unit_zpow_sq u k σ₂, hσ₂_eq]
    have hBpow : B ^ (-k) = (r ^ k)⁻¹ * (r ^ k)⁻¹ := by
      have hB : B = r ^ (2 : ℤ) := by simp [B]
      rw [hB, ← zpow_mul, mul_comm (2 : ℤ) (-k), zpow_mul, zpow_two, zpow_neg]
    rw [inv_zpow, hBpow]
    dsimp only [ρp, r]
    have hp1 : σ₁ p ≠ 0 := (hp.pos_of_ringHom_real σ₁).ne'
    have hrk : r ^ k ≠ 0 := (zpow_pos hrpos k).ne'
    field_simp
  refine ⟨k, ?_, ?_⟩
  · rw [hρ_bu, hρ_pk]
    have hmul := mul_le_mul_of_nonneg_left hB_inv_lo hρb.le
    dsimp only [y] at hmul
    calc ρb * B⁻¹ ≤ ρb * (ρp / ρb * B ^ (-k)) := hmul
      _ = ρp * B ^ (-k) := by field_simp [hρb.ne']
  · rw [hρ_pk]
    have hmul := mul_le_mul_of_nonneg_left hB_one_hi hρb.le
    dsimp only [y] at hmul
    calc ρp * B ^ (-k) = ρb * (ρp / ρb * B ^ (-k)) := by field_simp [hρb.ne']
      _ ≤ ρb * 1 := hmul
      _ = ρb := mul_one _

/-- No perfect unary form over a real quadratic field lies strictly between two totally positive
forms `a, b` with `unaryMin a = unaryMin b` and `minimalVectors a ∩ minimalVectors b = {x₀, -x₀}`
in embedding-ratio order. -/
theorem quadratic_not_isPerfectUnary_of_strict_ratio_btwn (hdeg : Module.finrank ℚ K = 2)
    {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂) (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂)
    {a b : K} (ha : IsTotallyPositive a) (hb : IsTotallyPositive b)
    {m : ℚ} (hma : unaryMin a = m) (hmb : unaryMin b = m)
    {x₀ : 𝓞 K} (hx₀ : x₀ ≠ 0) (hinter : minimalVectors a ∩ minimalVectors b = {x₀, -x₀})
    (hratio : σ₂ a / σ₁ a < σ₂ b / σ₁ b) {p : K} (hp : IsPerfectUnary p)
    (hlo : σ₂ a / σ₁ a < σ₂ p / σ₁ p) (hhi : σ₂ p / σ₁ p < σ₂ b / σ₁ b) : False := by
  have hx₀_inter : x₀ ∈ minimalVectors a ∩ minimalVectors b := by rw [hinter]; simp
  have hm_pos : 0 < m := hma ▸ unaryMin_pos ha
  have hx₀_trp_pos : 0 < unaryTrace p (x₀ : K) :=
    unaryTrace_pos (isPerfectUnary_tp hp) (RingOfIntegers.coe_ne_zero_iff.mpr hx₀)
  let q : ℚ := m / unaryTrace p (x₀ : K)
  have hq : 0 < q := div_pos hm_pos hx₀_trp_pos
  let p' : K := (q : K) * p
  have hp' : IsPerfectUnary p' := hp.ratCast_mul hq
  have htr_p' : unaryTrace p' (x₀ : K) = m := by
    rw [unaryTrace_ratCast_mul_left]; dsimp only [q]
    field_simp [hx₀_trp_pos.ne']
  have htr_a : unaryTrace a (x₀ : K) = m := ((mem_minimalVectors_iff a x₀).mp hx₀_inter.1).trans hma
  have htr_b : unaryTrace b (x₀ : K) = m := ((mem_minimalVectors_iff b x₀).mp hx₀_inter.2).trans hmb
  let y : K := p' - a
  let d : K := b - a
  have htr_d : unaryTrace d (x₀ : K) = 0 := by simp [d, htr_b, htr_a]
  have htr_y : unaryTrace y (x₀ : K) = 0 := by simp [y, htr_p', htr_a]
  have htr_d_R : σ₁ d * (σ₁ (x₀ : K)) ^ 2 + σ₂ d * (σ₂ (x₀ : K)) ^ 2 = 0 := by
    have := unaryTrace_eq_of_two_ringHom_real hne hcov d (x₀ : K)
    rw [htr_d, Rat.cast_zero] at this
    exact this.symm
  have htr_y_R : σ₁ y * (σ₁ (x₀ : K)) ^ 2 + σ₂ y * (σ₂ (x₀ : K)) ^ 2 = 0 := by
    have := unaryTrace_eq_of_two_ringHom_real hne hcov y (x₀ : K)
    rw [htr_y, Rat.cast_zero] at this
    exact this.symm
  have hx₀1 : σ₁ (x₀ : K) ≠ 0 := (map_ne_zero σ₁).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx₀)
  have hx₀2 : σ₂ (x₀ : K) ≠ 0 := (map_ne_zero σ₂).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx₀)
  have hd1 : σ₁ d ≠ 0 := by
    intro hd10
    rw [hd10, zero_mul, zero_add, mul_eq_zero, sq_eq_zero_iff] at htr_d_R
    have hd20 : σ₂ d = 0 := htr_d_R.resolve_right hx₀2
    have h1 : σ₁ a = σ₁ b := (sub_eq_zero.mp (by simpa [d] using hd10)).symm
    have h2 : σ₂ a = σ₂ b := (sub_eq_zero.mp (by simpa [d] using hd20)).symm
    rw [h1, h2] at hratio
    exact hratio.false
  have hd2 : σ₂ d ≠ 0 := by
    intro hd20
    rw [hd20, zero_mul, add_zero, mul_eq_zero, sq_eq_zero_iff] at htr_d_R
    have hd10 : σ₁ d = 0 := htr_d_R.resolve_right hx₀1
    exact hd1 hd10
  have hcross : σ₁ y * σ₂ d = σ₁ d * σ₂ y := by
    have hsq1 : (σ₁ (x₀ : K)) ^ 2 ≠ 0 := pow_ne_zero 2 hx₀1
    have hzero : (σ₁ y * σ₂ d - σ₁ d * σ₂ y) * (σ₁ (x₀ : K)) ^ 2 = 0 := by
      calc (σ₁ y * σ₂ d - σ₁ d * σ₂ y) * (σ₁ (x₀ : K)) ^ 2
          = σ₂ d * (σ₁ y * (σ₁ (x₀ : K)) ^ 2) - σ₂ y * (σ₁ d * (σ₁ (x₀ : K)) ^ 2) := by ring
        _ = σ₂ d * (-σ₂ y * (σ₂ (x₀ : K)) ^ 2) - σ₂ y * (-σ₂ d * (σ₂ (x₀ : K)) ^ 2) := by
            rw [show σ₁ y * (σ₁ (x₀ : K)) ^ 2 = -σ₂ y * (σ₂ (x₀ : K)) ^ 2 by linarith,
              show σ₁ d * (σ₁ (x₀ : K)) ^ 2 = -σ₂ d * (σ₂ (x₀ : K)) ^ 2 by linarith]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hsq1)
  have hσ_yd : σ₁ (y / d) = σ₂ (y / d) := by
    rw [map_div₀, map_div₀]
    field_simp [hd1, hd2]
    exact hcross
  let lam : ℚ := Algebra.trace ℚ K (y / d) / 2
  have hlam_eq : y / d = (lam : K) := eq_ratCast_of_ringHom_real_eq hne hcov hσ_yd
  have hd_ne : d ≠ 0 := fun h0 ↦ hd1 (by rw [h0, map_zero])
  have hp'_comb : p' = ((1 - lam : ℚ) : K) * a + (lam : K) * b := by
    have hmul : y = (lam : K) * d := (div_eq_iff hd_ne).mp hlam_eq
    have : p' = a + y := by dsimp only [y]; ring
    rw [this, hmul]; dsimp only [d]; push_cast; ring
  have ha1 : 0 < σ₁ a := ha.pos_of_ringHom_real σ₁
  have hb1 : 0 < σ₁ b := hb.pos_of_ringHom_real σ₁
  have hp1 : 0 < σ₁ p := (isPerfectUnary_tp hp).pos_of_ringHom_real σ₁
  have hρ_p' : σ₂ p' / σ₁ p' = σ₂ p / σ₁ p := by
    simp only [p', map_mul, map_ratCast]
    have hqR : (q : ℝ) ≠ 0 := (Rat.cast_pos (K := ℝ).mpr hq).ne'
    field_simp [hqR, hp1.ne']
  have hp'1 : 0 < σ₁ p' := (isPerfectUnary_tp hp').pos_of_ringHom_real σ₁
  have hΔ : 0 < σ₂ b * σ₁ a - σ₁ b * σ₂ a := by
    rw [div_lt_div_iff₀ ha1 hb1] at hratio
    linarith
  have h1 : σ₁ p' = (1 - (lam : ℝ)) * σ₁ a + (lam : ℝ) * σ₁ b := by
    have := congrArg σ₁ hp'_comb
    simpa [map_add, map_mul, map_ratCast] using this
  have h2 : σ₂ p' = (1 - (lam : ℝ)) * σ₂ a + (lam : ℝ) * σ₂ b := by
    have := congrArg σ₂ hp'_comb
    simpa [map_add, map_mul, map_ratCast] using this
  have hlam₀_R : 0 < (lam : ℝ) := by
    have hlo' := hρ_p' ▸ hlo
    rw [div_lt_div_iff₀ ha1 hp'1] at hlo'
    have hid : σ₂ p' * σ₁ a - σ₁ p' * σ₂ a = (lam : ℝ) * (σ₂ b * σ₁ a - σ₁ b * σ₂ a) := by
      rw [h1, h2]; ring
    nlinarith
  have hlam₁_R : (lam : ℝ) < 1 := by
    have hhi' := hρ_p' ▸ hhi
    rw [div_lt_div_iff₀ hp'1 hb1] at hhi'
    have hid : σ₁ p' * σ₂ b - σ₂ p' * σ₁ b = (1 - (lam : ℝ)) * (σ₂ b * σ₁ a - σ₁ b * σ₂ a) := by
      rw [h1, h2]; ring
    nlinarith
  have hlam₀ : 0 < lam := by exact_mod_cast hlam₀_R
  have hlam₁ : lam < 1 := by exact_mod_cast hlam₁_R
  have hvec : minimalVectors p' = minimalVectors a ∩ minimalVectors b := by
    rw [hp'_comb]
    exact minimalVectors_convex_comb ha hb hma hmb hx₀_inter hlam₀ hlam₁
  rw [hinter] at hvec
  have himg : ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors p') = {(x₀ : K) ^ 2} := by
    rw [hvec]; ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> simp, fun h ↦ ⟨x₀, Or.inl rfl, h.symm⟩⟩
  have htop := ((isPerfectUnary_iff_span_sq_eq_top p').mp hp').2
  rw [himg] at htop
  have hle : Module.finrank ℚ K ≤ 1 := by
    rw [← finrank_top ℚ K, ← htop]
    exact (finrank_span_singleton (pow_ne_zero 2 (RingOfIntegers.coe_ne_zero_iff.mpr hx₀))).le
  omega

/-- Every unit reducible real quadratic field has a unique homothety class of perfect unary
forms (`perfectUnaryClassCount K = 1`). -/
theorem quadratic_perfectUnaryClassCount_eq_one_of_isUnitReducible
    (hdeg : Module.finrank ℚ K = 2) (hur : IsUnitReducible K) :
    perfectUnaryClassCount K = 1 := by
  obtain ⟨σ₁⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  obtain ⟨θ, d, hmin, hgen, _⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
  let σ₂ : K →+* ℝ := σ₁.comp (NumberField.quadraticConj hmin hgen).toRingHom
  obtain ⟨hne, hcov, _, _⟩ := exists_ringHom_real_pair_with_conj hdeg hmin hgen σ₁
  have hne' : σ₁ ≠ σ₂ := hne
  have hcov' : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂ := hcov
  obtain ⟨u, hu_gen, hu_gt⟩ := exists_fundamentalUnit_quadratic hdeg σ₁
  have hprod : (σ₁ (u : K)) ^ 2 * (σ₂ (u : K)) ^ 2 = 1 :=
    sq_mul_sq_unit_eq_one_of_two_ringHom_real hne' hcov' u
  have hσ₂_eq : (σ₂ (u : K)) ^ 2 = ((σ₁ (u : K)) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hσ₂_u : σ₁ (u : K) * σ₂ (u : K) = (Algebra.norm ℚ ((u : 𝓞 K) : K) : ℝ) :=
    (norm_eq_mul_of_two_ringHom_real hne' hcov' (u : K)).symm
  have hpm : Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1 :=
    Int.isUnit_iff.mp ((Units.isUnit u).map (Algebra.norm ℤ))
  have hσ₁θ_ne : σ₁ (θ : K) ≠ 0 :=
    (map_ne_zero σ₁).mpr (NumberField.coe_gen_ne_zero hmin)
  let sθ : 𝓞 K := if 0 < σ₁ (θ : K) then θ else -θ
  have hsθ₁ : 0 < σ₁ (sθ : K) := by
    dsimp only [sθ]; split_ifs with h
    · exact h
    · rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap,
        map_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hσ₁θ_ne
  have hsθ₂ : σ₂ (sθ : K) = -σ₁ (sθ : K) := by
    dsimp only [sθ]; split_ifs <;>
      simp [σ₂, RingOfIntegers.coe_eq_algebraMap, NumberField.quadraticConj_gen]
  let b₀ : K := if Algebra.norm ℤ (u : 𝓞 K) = 1 then (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)
    else (sθ : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)
  have huinv1 : σ₁ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (σ₁ (u : K))⁻¹ := sigma_unit_inv u σ₁
  have huinv2 : σ₂ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (σ₂ (u : K))⁻¹ := sigma_unit_inv u σ₂
  have hb₀_tp : IsTotallyPositive b₀ := isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ by
    have hpos1 : 0 < σ₁ b₀ := by
      dsimp only [b₀]; split_ifs with hn1
      · rw [huinv1]; exact inv_pos.mpr (by linarith)
      · rw [map_mul, huinv1]; exact mul_pos hsθ₁ (inv_pos.mpr (by linarith))
    have hpos2 : 0 < σ₂ b₀ := by
      dsimp only [b₀]; split_ifs with hn1
      · have hnorm1 : σ₁ (u : K) * σ₂ (u : K) = 1 := by
          rw [hσ₂_u, ← Algebra.coe_norm_int, hn1]; norm_num
        have hσ₂_pos : 0 < σ₂ (u : K) := by nlinarith
        rw [huinv2]; exact inv_pos.mpr hσ₂_pos
      · have hnm1 : Algebra.norm ℤ (u : 𝓞 K) = -1 := hpm.resolve_left hn1
        have hnormm1 : σ₁ (u : K) * σ₂ (u : K) = -1 := by
          rw [hσ₂_u, ← Algebra.coe_norm_int, hnm1]; norm_num
        have hσ₂_neg : σ₂ (u : K) < 0 := by nlinarith
        rw [map_mul, hsθ₂, huinv2]
        exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hsθ₁) (inv_lt_zero.mpr hσ₂_neg)
    rcases hcov' σ with rfl | rfl <;> assumption
  have hb₀_ratio : σ₂ b₀ = (σ₁ (u : K)) ^ 2 * σ₁ b₀ := by
    dsimp only [b₀]; split_ifs with hn1
    · have hnorm1 : σ₁ (u : K) * σ₂ (u : K) = 1 := by
        rw [hσ₂_u, ← Algebra.coe_norm_int, hn1]; norm_num
      have hu1 : σ₁ (u : K) ≠ 0 := by linarith
      have hu2_eq : σ₂ (u : K) = (σ₁ (u : K))⁻¹ := eq_inv_of_mul_eq_one_right hnorm1
      rw [huinv1, huinv2, hu2_eq, inv_inv]
      field_simp [hu1]
    · have hnm1 : Algebra.norm ℤ (u : 𝓞 K) = -1 := hpm.resolve_left hn1
      have hnormm1 : σ₁ (u : K) * σ₂ (u : K) = -1 := by
        rw [hσ₂_u, ← Algebra.coe_norm_int, hnm1]; norm_num
      have hu1 : σ₁ (u : K) ≠ 0 := by linarith
      have hu2_eq : σ₂ (u : K) = -(σ₁ (u : K))⁻¹ := by
        rw [← inv_neg]
        exact eq_inv_of_mul_eq_one_right (by linarith)
      rw [map_mul, map_mul, hsθ₂, huinv1, huinv2, hu2_eq, inv_neg, inv_inv]
      field_simp [hu1]
  let b₁ : K := b₀ * ((u : 𝓞 K) : K) ^ 2
  have hb₁_tp : IsTotallyPositive b₁ := hb₀_tp.mul (isTotallyPositive_sq
    (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u)))
  have hu_sq_gt : 1 < (σ₁ (u : K)) ^ 2 := one_lt_pow₀ hu_gt (by norm_num)
  have hb₀_red : b₀ ∈ reductionDomain K := by
    rw [mem_reductionDomain_iff]
    refine (isReducedUnary_iff_ratio_bounds hdeg hne' hcov' hu_gen hu_sq_gt hb₀_tp).mpr ⟨?_,
      hb₀_ratio.le⟩
    have h1 : σ₁ b₀ > 0 := hb₀_tp.pos_of_ringHom_real σ₁
    have hinv : ((σ₁ (u : K)) ^ 2)⁻¹ ≤ (σ₁ (u : K)) ^ 2 :=
      (inv_le_one_of_one_le₀ hu_sq_gt.le).trans hu_sq_gt.le
    nlinarith
  have hb₁_red : b₁ ∈ reductionDomain K := by
    rw [mem_reductionDomain_iff]
    refine (isReducedUnary_iff_ratio_bounds hdeg hne' hcov' hu_gen hu_sq_gt hb₁_tp).mpr ?_
    have h1 : σ₁ b₁ = (σ₁ (u : K)) ^ 2 * σ₁ b₀ := by
      dsimp only [b₁]; rw [map_mul, map_pow, mul_comm]
    have h2 : σ₂ b₁ = σ₁ b₀ := by
      simp only [b₁, map_mul, map_pow, hσ₂_eq, hb₀_ratio]
      have hu0 : (σ₁ (u : K)) ^ 2 ≠ 0 := by positivity
      field_simp
    rw [h1, h2]
    have hb0_pos : 0 < σ₁ b₀ := hb₀_tp.pos_of_ringHom_real σ₁
    refine ⟨?_, ?_⟩
    · have hu0 : (σ₁ (u : K)) ^ 2 ≠ 0 := by positivity
      rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    · have hle : 1 ≤ ((σ₁ (u : K)) ^ 2) ^ 2 := one_le_pow₀ hu_sq_gt.le
      nlinarith
  have hmin_b₀ : unaryMin b₀ = Algebra.trace ℚ K b₀ :=
    (isUnitReducible_iff_isReducedUnary.mp hur) b₀ hb₀_red
  have hmin_b₁ : unaryMin b₁ = Algebra.trace ℚ K b₁ :=
    (isUnitReducible_iff_isReducedUnary.mp hur) b₁ hb₁_red
  have htr_b₁ : Algebra.trace ℚ K b₁ = Algebra.trace ℚ K b₀ := by
    apply Rat.cast_injective (α := ℝ)
    rw [trace_eq_add_of_two_ringHom_real hne' hcov' b₁,
      trace_eq_add_of_two_ringHom_real hne' hcov' b₀,
      show σ₁ b₁ = (σ₁ (u : K)) ^ 2 * σ₁ b₀ by dsimp only [b₁]; rw [map_mul, map_pow, mul_comm],
      show σ₂ b₁ = σ₁ b₀ by
        simp only [b₁, map_mul, map_pow, hσ₂_eq, hb₀_ratio]
        have hu0 : (σ₁ (u : K)) ^ 2 ≠ 0 := by positivity
        field_simp, hb₀_ratio]
    ring
  have hmin_eq : unaryMin b₁ = unaryMin b₀ := hmin_b₁.trans (htr_b₁.trans hmin_b₀.symm)
  have hb₀_perf : IsPerfectUnary b₀ :=
    (isPerfectUnary_iff_forall_trace_eq b₀).mpr ⟨hb₀_tp, fun c hc ↦ by
    have h1 : (1 : 𝓞 K) ∈ minimalVectors b₀ := by simp [mem_minimalVectors_iff, hmin_b₀]
    have hu_mem : u.1 ∈ minimalVectors b₀ := by
      rw [mem_minimalVectors_iff, hmin_b₀, unaryTrace_def, ← htr_b₁]
    have hc1 := hc 1 h1
    have hcu := hc u.1 hu_mem
    have htr1 : ((Algebra.trace ℚ K c : ℚ) : ℝ) = ((Algebra.trace ℚ K b₀ : ℚ) : ℝ) := by
      simpa [unaryTrace_one_right, hmin_b₀] using congrArg (Rat.cast (K := ℝ)) hc1
    have htru : ((unaryTrace c (u.1 : K) : ℚ) : ℝ) = ((unaryTrace b₀ (u.1 : K) : ℚ) : ℝ) := by
      have h2 : unaryTrace b₀ (u.1 : K) = unaryMin b₀ :=
        (mem_minimalVectors_iff b₀ u.1).mp hu_mem
      simpa [h2] using congrArg (Rat.cast (K := ℝ)) hcu
    rw [trace_eq_add_of_two_ringHom_real hne' hcov' c,
      trace_eq_add_of_two_ringHom_real hne' hcov' b₀] at htr1
    rw [unaryTrace_eq_of_two_ringHom_real hne' hcov' c (u.1 : K),
      unaryTrace_eq_of_two_ringHom_real hne' hcov' b₀ (u.1 : K), hσ₂_eq] at htru
    have hrne : (σ₁ (u : K)) ^ 2 ≠ ((σ₁ (u : K)) ^ 2)⁻¹ := by
      have : ((σ₁ (u : K)) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu_sq_gt
      linarith
    have hσc1 : σ₁ c = σ₁ b₀ := by
      have heq : (σ₁ c - σ₁ b₀) * ((σ₁ (u : K)) ^ 2 - ((σ₁ (u : K)) ^ 2)⁻¹) = 0 := by
        have hsub : σ₂ c - σ₂ b₀ = -(σ₁ c - σ₁ b₀) := by linarith
        calc (σ₁ c - σ₁ b₀) * ((σ₁ (u : K)) ^ 2 - ((σ₁ (u : K)) ^ 2)⁻¹)
            = (σ₁ c - σ₁ b₀) * (σ₁ (u : K)) ^ 2 + (-(σ₁ c - σ₁ b₀)) * ((σ₁ (u : K)) ^ 2)⁻¹ :=
                by ring
          _ = (σ₁ c * (σ₁ (u : K)) ^ 2 + σ₂ c * ((σ₁ (u : K)) ^ 2)⁻¹) -
                (σ₁ b₀ * (σ₁ (u : K)) ^ 2 + σ₂ b₀ * ((σ₁ (u : K)) ^ 2)⁻¹) := by rw [← hsub]; ring
          _ = 0 := sub_eq_zero.mpr htru
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (sub_ne_zero.mpr hrne))
    exact σ₁.injective hσc1⟩
  have hinter : minimalVectors b₁ ∩ minimalVectors b₀ = {1, -1} := by
    ext x
    rw [Set.mem_inter_iff, mem_minimalVectors_iff, mem_minimalVectors_iff, hmin_b₁, htr_b₁,
      hmin_b₀, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx₁, hx₀⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp [htr_b₁]⟩
    have hx₁R := congrArg (Rat.cast (K := ℝ)) hx₁
    have hx₀R := congrArg (Rat.cast (K := ℝ)) hx₀
    rw [unaryTrace_eq_of_two_ringHom_real hne' hcov' b₁ (x : K),
      trace_eq_add_of_two_ringHom_real hne' hcov' b₀] at hx₁R
    rw [unaryTrace_eq_of_two_ringHom_real hne' hcov' b₀ (x : K),
      trace_eq_add_of_two_ringHom_real hne' hcov' b₀] at hx₀R
    have hσ₁b₁ : σ₁ b₁ = σ₂ b₀ := by dsimp only [b₁]; rw [map_mul, map_pow, hb₀_ratio, mul_comm]
    have hσ₂b₁ : σ₂ b₁ = σ₁ b₀ := by
      simp only [b₁, map_mul, map_pow, hσ₂_eq, hb₀_ratio]
      have hu0 : (σ₁ (u : K)) ^ 2 ≠ 0 := by positivity
      field_simp
    rw [hσ₁b₁, hσ₂b₁] at hx₁R
    have hdiff : (σ₁ b₀ - σ₂ b₀) * ((σ₁ (x : K)) ^ 2 - (σ₂ (x : K)) ^ 2) = 0 := by linarith
    have hne_b₀ : σ₁ b₀ - σ₂ b₀ ≠ 0 := by
      rw [hb₀_ratio]; have := hb₀_tp.pos_of_ringHom_real σ₁; nlinarith
    have hxsq_eq : (σ₁ (x : K)) ^ 2 = (σ₂ (x : K)) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne_b₀)
    have hsum_pos : 0 < σ₁ b₀ + σ₂ b₀ :=
      add_pos (hb₀_tp.pos_of_ringHom_real σ₁) (hb₀_tp.pos_of_ringHom_real σ₂)
    have hxsq1 : (σ₁ (x : K)) ^ 2 = 1 := by
      have hprod0 : (σ₁ b₀ + σ₂ b₀) * ((σ₁ (x : K)) ^ 2 - 1) = 0 := by
        calc (σ₁ b₀ + σ₂ b₀) * ((σ₁ (x : K)) ^ 2 - 1)
            = (σ₁ b₀ * (σ₁ (x : K)) ^ 2 + σ₂ b₀ * (σ₂ (x : K)) ^ 2) - (σ₁ b₀ + σ₂ b₀) := by
                rw [hxsq_eq]; ring
          _ = 0 := sub_eq_zero.mpr hx₀R
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hsum_pos.ne')
    rcases sq_eq_one_iff.mp hxsq1 with h1 | hm1
    · exact Or.inl (RingOfIntegers.ext (σ₁.injective (by simpa using h1)))
    · exact Or.inr (RingOfIntegers.ext (σ₁.injective (by simpa using hm1)))
  refine perfectUnaryClassCount_eq_one_of_forall hb₀_perf fun p hp ↦ ?_
  obtain ⟨k, hklo, hkhi⟩ :=
    exists_zpow_ratio_mem_Icc hne' hcov' hu_sq_gt (isPerfectUnary_tp hp) hb₀_tp
  let p' : K := p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hp' : IsPerfectUnary p' := hp.mul_unit_sq (u ^ k)
  have hequiv : UnaryHomothetyEquiv p p' :=
    (unaryHomothetyEquiv_iff p p').mpr ⟨1, u ^ k, one_pos, by simp [p']⟩
  have hb₁_eq : σ₂ b₁ / σ₁ b₁ = σ₂ (b₀ * ((u : 𝓞 K) : K) ^ 2) / σ₁ (b₀ * ((u : 𝓞 K) : K) ^ 2) :=
    rfl
  rw [← hb₁_eq] at hklo
  rcases eq_or_lt_of_le hklo with hleft | hleft
  · have hb₁p' := quadratic_unaryHomothetyEquiv_of_ratio_eq hne' hcov' hb₁_tp
      (isPerfectUnary_tp hp') hleft
    have hbb₁ : UnaryHomothetyEquiv b₀ b₁ :=
      (unaryHomothetyEquiv_iff b₀ b₁).mpr ⟨1, u, one_pos, by simp [b₁]⟩
    exact unaryHomothetyEquiv_trans hbb₁
      (unaryHomothetyEquiv_trans hb₁p' (unaryHomothetyEquiv_symm hequiv))
  · rcases eq_or_lt_of_le hkhi with hright | hright
    · have hb₀p' := quadratic_unaryHomothetyEquiv_of_ratio_eq hne' hcov' hb₀_tp
        (isPerfectUnary_tp hp') hright.symm
      exact unaryHomothetyEquiv_trans hb₀p' (unaryHomothetyEquiv_symm hequiv)
    · have hrat_lt : σ₂ b₁ / σ₁ b₁ < σ₂ b₀ / σ₁ b₀ := by
        have h1 : σ₁ b₁ = σ₂ b₀ := by dsimp only [b₁]; rw [map_mul, map_pow, hb₀_ratio, mul_comm]
        have h2 : σ₂ b₁ = σ₁ b₀ := by
          simp only [b₁, map_mul, map_pow, hσ₂_eq, hb₀_ratio]
          have hu0 : (σ₁ (u : K)) ^ 2 ≠ 0 := by positivity
          field_simp
        rw [h1, h2, hb₀_ratio]
        have hb0_pos : 0 < σ₁ b₀ := hb₀_tp.pos_of_ringHom_real σ₁
        field_simp [hb0_pos.ne']
        nlinarith [hu_sq_gt]
      exact absurd (quadratic_not_isPerfectUnary_of_strict_ratio_btwn hdeg hne' hcov' hb₁_tp
        hb₀_tp hmin_eq rfl one_ne_zero hinter hrat_lt hp' hleft hright) False.elim

/-- If a real quadratic field satisfies `perfectUnaryClassCount K = 1`, there exists a pair of
homothety-equivalent reduced perfect forms spanning the fundamental ratio interval. -/
theorem quadratic_exists_reduced_perfect_pair_of_count_eq_one
    (hdeg : Module.finrank ℚ K = 2) (hcount : perfectUnaryClassCount K = 1)
    {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂) (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂)
    {u : (𝓞 K)ˣ} (hu : Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤)
    (hu_gt : 1 < (σ₁ (u : K)) ^ 2) :
    ∃ p p' : K, IsPerfectUnary p ∧ IsPerfectUnary p' ∧
      unaryMin p = 2 ∧ unaryMin p' = 2 ∧
      Algebra.trace ℚ K p = 2 ∧ Algebra.trace ℚ K p' = 2 ∧
      σ₂ p / σ₁ p = ((σ₁ (u : K)) ^ 2)⁻¹ ∧ σ₂ p' / σ₁ p' = (σ₁ (u : K)) ^ 2 := by
  obtain ⟨θ, d, hmin, hgen, _⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
  let τ := NumberField.quadraticConj hmin hgen
  obtain ⟨τne, τcov, _, _⟩ := exists_ringHom_real_pair_with_conj hdeg hmin hgen σ₁
  have hσ₂_eq_τ : σ₂ = σ₁.comp τ.toRingHom := by
    rcases τcov σ₂ with h1 | h1
    · exact absurd h1.symm hne
    · exact h1
  obtain ⟨q, hq_perf, hq_min, hq_sub⟩ :=
    exists_isPerfectUnary_min_eq_subset (K := K) isTotallyPositive_one
  have hmin1 : unaryMin (1 : K) = 2 := by rw [unaryMin_one, hdeg]; norm_num
  have hq_min2 : unaryMin q = 2 := hq_min.trans hmin1
  have h1q : (1 : 𝓞 K) ∈ minimalVectors q :=
    hq_sub (by rw [minimalVectors_one]; simp)
  have htr_q : Algebra.trace ℚ K q = 2 := by
    have := (mem_minimalVectors_iff q 1).mp h1q
    simpa [unaryTrace_one_right, hq_min2] using this
  have hq_red : IsReducedUnary q :=
    (isReducedUnary_iff q).mpr ⟨isPerfectUnary_tp hq_perf, fun v ↦ by
    have hv := unaryMin_le (isPerfectUnary_tp hq_perf) (Units.ne_zero v)
    simpa [htr_q, hq_min2, unaryTrace_def] using hv⟩
  let q' : K := τ q
  have htr_q' : Algebra.trace ℚ K q' = 2 := by
    simpa [q', Algebra.trace_eq_of_algEquiv] using htr_q
  have hq'_perf : IsPerfectUnary q' := isPerfectUnary_map_algEquiv τ hq_perf
  have hq'_min2 : unaryMin q' = 2 := (unaryMin_algEquiv τ q).trans hq_min2
  rw [perfectUnaryClassCount_def] at hcount
  have hfin : Finite (PerfectUnaryClass K) := Nat.finite_of_card_ne_zero (hcount ▸ one_ne_zero)
  have hsub : Subsingleton (PerfectUnaryClass K) :=
    (Finite.card_le_one_iff_subsingleton (α := PerfectUnaryClass K)).mp hcount.le
  have hcls : PerfectUnaryClass.mk q hq_perf = PerfectUnaryClass.mk q' hq'_perf :=
    Subsingleton.elim _ _
  obtain ⟨r, v, hrpos, hrv⟩ :=
    (unaryHomothetyEquiv_iff q q').mp ((PerfectUnaryClass.mk_eq_iff hq_perf hq'_perf).mp hcls)
  have hnorm_q' : Algebra.norm ℚ q' = Algebra.norm ℚ q := Algebra.norm_eq_of_algEquiv τ q
  have hv_norm : (Algebra.norm ℚ ((v : 𝓞 K) : K)) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp ((Units.isUnit v).map (Algebra.norm ℤ)) with h1 | hm1
    · rw [← Algebra.coe_norm_int, h1]; norm_num
    · rw [← Algebra.coe_norm_int, hm1]; norm_num
  have hnorm_eq : Algebra.norm ℚ q' = r ^ 2 * Algebra.norm ℚ q := by
    rw [hrv, map_mul, map_mul, map_pow, hv_norm, mul_one, ← eq_ratCast (algebraMap ℚ K) r,
      Algebra.norm_algebraMap, hdeg]
  have hnq_pos : 0 < Algebra.norm ℚ q :=
    norm_pos_of_isTotallyPositive ((isPerfectUnary_tp hq_perf).ne_zero_of_ringHom_real σ₁)
      (isPerfectUnary_tp hq_perf)
  have hr_sq : r ^ 2 = 1 := by nlinarith
  have hr_one : r = 1 := (sq_eq_one_iff.mp hr_sq).resolve_right (by linarith)
  rw [hr_one, Rat.cast_one, one_mul] at hrv
  have hv_mem : v ∈ Subgroup.closure {u} ⊔ NumberField.Units.torsion K := hu ▸ Subgroup.mem_top v
  rw [Subgroup.mem_sup] at hv_mem
  obtain ⟨g, hg, ζ, hζ, rfl⟩ := hv_mem
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp hg
  let w : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp σ₁)
  have hζ_sq : (((ζ : 𝓞 K) : K)) ^ 2 = 1 := by
    rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
      (IsTotallyReal.isReal w) ⟨ζ, hζ⟩ with h1 | hm1
    · rw [show (ζ : (𝓞 K)ˣ) = 1 from h1]; simp
    · rw [show (ζ : (𝓞 K)ˣ) = -1 from hm1]; simp
  have hv_sq : (((u ^ k * ζ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 = (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
    have hcoe : (((u ^ k * ζ : (𝓞 K)ˣ) : 𝓞 K) : K) =
        (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ζ : 𝓞 K) : K) := by
      rw [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul,
        RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
    rw [hcoe, mul_pow, hζ_sq, mul_one]
  rw [hv_sq] at hrv
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp only [zpow_zero, Units.val_one, map_one, one_pow, mul_one] at hrv
    have hq_rat : q = ((Algebra.trace ℚ K q / 2 : ℚ) : K) :=
      eq_ratCast_of_ringHom_real_eq hne hcov (by
        have h1 : σ₂ q = σ₁ q' := by rw [hσ₂_eq_τ]; rfl
        rw [h1, hrv])
    rw [htr_q, show ((2 : ℚ) / 2 : ℚ) = 1 by norm_num, Rat.cast_one] at hq_rat
    rw [hq_rat] at hq_perf
    exact absurd (isPerfectUnary_one_iff.mp hq_perf) (by omega)
  have hprod : (σ₁ (u : K)) ^ 2 * (σ₂ (u : K)) ^ 2 = 1 :=
    sq_mul_sq_unit_eq_one_of_two_ringHom_real hne hcov u
  have hσ₂_eq : (σ₂ (u : K)) ^ 2 = ((σ₁ (u : K)) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  let R : ℝ := (σ₁ (u : K)) ^ 2
  have hR_pos : 0 < R := by positivity
  have hσ₁_q' : σ₁ q' = σ₂ q := by rw [hσ₂_eq_τ]; rfl
  have hσ₂_q' : σ₂ q' = σ₁ q := by
    rw [hσ₂_eq_τ]
    change σ₁ (τ (τ q)) = σ₁ q
    rw [NumberField.quadraticConj_involutive hmin hgen q]
  have hq'_ratio : σ₂ q' / σ₁ q' = (σ₂ q / σ₁ q)⁻¹ := by rw [hσ₁_q', hσ₂_q', inv_div]
  have hq'_mul : σ₂ q' / σ₁ q' = (σ₂ q / σ₁ q) * R ^ (-2 * k) := by
    have h1 := congrArg σ₁ hrv
    have h2 := congrArg σ₂ hrv
    rw [map_mul, sigma_unit_zpow_sq u k σ₁] at h1
    rw [map_mul, sigma_unit_zpow_sq u k σ₂, hσ₂_eq, inv_zpow, ← zpow_neg] at h2
    rw [h1, h2]
    change σ₂ q * R ^ (-k) / (σ₁ q * R ^ k) = σ₂ q / σ₁ q * R ^ (-2 * k)
    have hq1 : σ₁ q ≠ 0 := ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁).ne'
    have hRk : R ^ k ≠ 0 := (zpow_pos hR_pos k).ne'
    rw [show (-2 : ℤ) * k = -k + -k by ring, zpow_add₀ hR_pos.ne', zpow_neg]
    field_simp
  have hratio_sq : (σ₂ q / σ₁ q) ^ 2 = R ^ (2 * k) := by
    have hρ : 0 < σ₂ q / σ₁ q := div_pos ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₂)
      ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁)
    have heq : (σ₂ q / σ₁ q)⁻¹ = (σ₂ q / σ₁ q) * R ^ (-2 * k) := hq'_ratio.symm.trans hq'_mul
    have heq2 : 1 = (σ₂ q / σ₁ q) ^ 2 * R ^ (-2 * k) := by
      calc 1 = (σ₂ q / σ₁ q) * (σ₂ q / σ₁ q)⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
        _ = (σ₂ q / σ₁ q) * ((σ₂ q / σ₁ q) * R ^ (-2 * k)) := by rw [heq]
        _ = (σ₂ q / σ₁ q) ^ 2 * R ^ (-2 * k) := by ring
    calc (σ₂ q / σ₁ q) ^ 2 = ((σ₂ q / σ₁ q) ^ 2 * R ^ (-2 * k)) * R ^ (2 * k) := by
          rw [mul_assoc, ← zpow_add₀ hR_pos.ne', show (-2 : ℤ) * k + 2 * k = 0 by ring, zpow_zero,
            mul_one]
      _ = R ^ (2 * k) := by rw [← heq2, one_mul]
  have hratio_eq : σ₂ q / σ₁ q = R ^ k := by
    have hρ : 0 < σ₂ q / σ₁ q := div_pos ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₂)
      ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁)
    have hRk_pos : 0 < R ^ k := zpow_pos hR_pos k
    have hsq : (σ₂ q / σ₁ q) ^ 2 = (R ^ k) ^ 2 := by
      rw [hratio_sq, ← zpow_natCast (R ^ k) 2, ← zpow_mul, show k * ((2 : ℕ) : ℤ) = 2 * k by ring]
    have hdiff0 : (σ₂ q / σ₁ q - R ^ k) * (σ₂ q / σ₁ q + R ^ k) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right (by linarith))
  have hq_bnds :=
    (isReducedUnary_iff_ratio_bounds hdeg hne hcov hu hu_gt (isPerfectUnary_tp hq_perf)).mp hq_red
  have hRk_lo : R⁻¹ ≤ R ^ k := by
    have h1 := (div_le_div_iff_of_pos_right
      ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁)).mpr hq_bnds.1
    rw [mul_div_cancel_right₀ _ ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁).ne'] at h1
    rwa [← hratio_eq]
  have hRk_hi : R ^ k ≤ R := by
    have h1 := (div_le_div_iff_of_pos_right
      ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁)).mpr hq_bnds.2
    rw [mul_div_cancel_right₀ _ ((isPerfectUnary_tp hq_perf).pos_of_ringHom_real σ₁).ne'] at h1
    rwa [← hratio_eq]
  have hk_cases : k = 1 ∨ k = -1 := by
    have hzpow_lt : ∀ m : ℤ, 1 < m → R < R ^ m := fun m hm ↦ by
      lift m to ℕ using (by omega) with n
      norm_cast at hm
      have : R ^ 1 < R ^ n := pow_lt_pow_right₀ hu_gt hm
      simpa using this
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · have hkn : 1 ≤ -k := by omega
      rcases eq_or_lt_of_le hkn with hk1 | hkgt
      · exact Or.inr (by omega)
      · have hgt1 : R < (R ^ k)⁻¹ := by simpa [zpow_neg] using hzpow_lt (-k) hkgt
        have hmul : R ^ k * R < 1 := by
          calc R ^ k * R < R ^ k * (R ^ k)⁻¹ := mul_lt_mul_of_pos_left hgt1 (zpow_pos hR_pos k)
            _ = 1 := mul_inv_cancel₀ (zpow_pos hR_pos k).ne'
        have hlt_inv : R ^ k < R⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ hR_pos]; exact hmul
        exact absurd hRk_lo hlt_inv.not_ge
    · exact absurd rfl hk_ne
    · have hk1 : 1 ≤ k := by omega
      rcases eq_or_lt_of_le hk1 with hk_eq1 | hkgt
      · exact Or.inl hk_eq1.symm
      · exact absurd hRk_hi (hzpow_lt k hkgt).not_ge
  rcases hk_cases with rfl | rfl
  · refine ⟨q', q, hq'_perf, hq_perf, hq'_min2, hq_min2, htr_q', htr_q, ?_, ?_⟩
    · rw [hq'_ratio, hratio_eq, zpow_one]
    · rw [hratio_eq, zpow_one]
  · refine ⟨q, q', hq_perf, hq'_perf, hq_min2, hq'_min2, htr_q, htr_q', ?_, ?_⟩
    · rw [hratio_eq, zpow_neg_one]
    · rw [hq'_ratio, hratio_eq, zpow_neg_one, inv_inv]

/-- In a real quadratic field, `perfectUnaryClassCount K = 1` implies `IsUnitReducible K`. -/
theorem isUnitReducible_of_quadratic_perfectUnaryClassCount_eq_one
    (hdeg : Module.finrank ℚ K = 2) (hcount : perfectUnaryClassCount K = 1) :
    IsUnitReducible K := by
  obtain ⟨σ₁, σ₂, hne, hcov⟩ := exists_two_ringHom_real_of_finrank_eq_two hdeg
  obtain ⟨u, hu_gen, hu_gt⟩ := exists_fundamentalUnit_quadratic hdeg σ₁
  have hu_sq_gt : 1 < (σ₁ (u : K)) ^ 2 := one_lt_pow₀ hu_gt (by norm_num)
  obtain ⟨p, p', hp, hp', hmin_p, hmin_p', htr_p, htr_p', hrat_p, hrat_p'⟩ :=
    quadratic_exists_reduced_perfect_pair_of_count_eq_one hdeg hcount hne hcov hu_gen hu_sq_gt
  rw [isUnitReducible_iff_isReducedUnary]
  intro a ha_mem
  have ha : IsReducedUnary a := (mem_reductionDomain_iff a).mp ha_mem
  have htr_a_pos : 0 < Algebra.trace ℚ K a := by
    have htr_R : ((Algebra.trace ℚ K a : ℚ) : ℝ) = σ₁ a + σ₂ a :=
      trace_eq_add_of_two_ringHom_real hne hcov a
    exact Rat.cast_pos (K := ℝ).mp (by
      rw [htr_R]; exact add_pos ((isReducedUnary_tp ha).pos_of_ringHom_real σ₁)
        ((isReducedUnary_tp ha).pos_of_ringHom_real σ₂))
  let s : ℚ := 2 / Algebra.trace ℚ K a
  have hs_pos : 0 < s := div_pos (by norm_num) htr_a_pos
  let a' : K := (s : K) * a
  have ha'_red : IsReducedUnary a' := ha.ratCast_mul hs_pos
  have htr_a' : Algebra.trace ℚ K a' = 2 := by
    have h : Algebra.trace ℚ K ((s : K) * a) = s * Algebra.trace ℚ K a := by
      rw [← unaryTrace_one_right, ← unaryTrace_one_right, unaryTrace_ratCast_mul_left]
    rw [show a' = (s : K) * a from rfl, h]
    dsimp only [s]; field_simp [htr_a_pos.ne']
  have hbnds := (isReducedUnary_iff_ratio_bounds hdeg hne hcov hu_gen hu_sq_gt
    (isReducedUnary_tp ha'_red)).mp ha'_red
  set R : ℝ := (σ₁ (u : K)) ^ 2
  have hR_pos : 0 < R := by positivity
  have hp_sum : σ₁ p + σ₂ p = 2 := by
    have h := congrArg (Rat.cast (K := ℝ)) htr_p
    rwa [trace_eq_add_of_two_ringHom_real hne hcov p, Rat.cast_ofNat] at h
  have hp'_sum : σ₁ p' + σ₂ p' = 2 := by
    have h := congrArg (Rat.cast (K := ℝ)) htr_p'
    rwa [trace_eq_add_of_two_ringHom_real hne hcov p', Rat.cast_ofNat] at h
  have ha'_sum : σ₁ a' + σ₂ a' = 2 := by
    have h := congrArg (Rat.cast (K := ℝ)) htr_a'
    rwa [trace_eq_add_of_two_ringHom_real hne hcov a', Rat.cast_ofNat] at h
  have hp_lo : σ₂ p = R⁻¹ * σ₁ p :=
    (div_eq_iff ((isPerfectUnary_tp hp).pos_of_ringHom_real σ₁).ne').mp hrat_p
  have hp'_hi : σ₂ p' = R * σ₁ p' :=
    (div_eq_iff ((isPerfectUnary_tp hp').pos_of_ringHom_real σ₁).ne').mp hrat_p'
  have ha_ge : σ₁ p' ≤ σ₁ a' := by
    have h1 : (1 + R) * σ₁ a' ≥ 2 := by linarith [hbnds.2]
    have h2 : (1 + R) * σ₁ p' = 2 := by linarith
    nlinarith
  have ha_le : σ₁ a' ≤ σ₁ p := by
    have h1 : (1 + R⁻¹) * σ₁ a' ≤ 2 := by linarith [hbnds.1]
    have h2 : (1 + R⁻¹) * σ₁ p = 2 := by linarith
    have h1R : 0 < 1 + R⁻¹ := by positivity
    nlinarith
  have hmin_a' : unaryMin a' = 2 := by
    rcases eq_or_lt_of_le ha_ge with hleft | hleft
    · have h2 : σ₂ a' = σ₂ p' := by linarith
      have ha'_eq : a' = p' := σ₁.injective hleft.symm
      rw [ha'_eq, hmin_p']
    · rcases eq_or_lt_of_le ha_le with hright | hright
      · have ha'_eq : a' = p := σ₁.injective hright
        rw [ha'_eq, hmin_p]
      · let y : K := a' - p'
        let diff : K := p - p'
        have hdiff1 : σ₁ diff ≠ 0 := by
          intro h0; have : σ₁ p = σ₁ p' := sub_eq_zero.mp (by simpa [diff] using h0); linarith
        have hdiff2 : σ₂ diff ≠ 0 := by
          intro h0; have : σ₂ p = σ₂ p' := sub_eq_zero.mp (by simpa [diff] using h0); linarith
        have hsum_y : σ₁ y + σ₂ y = 0 := by
          change σ₁ (a' - p') + σ₂ (a' - p') = 0
          rw [map_sub, map_sub]; linarith
        have hsum_diff : σ₁ diff + σ₂ diff = 0 := by
          change σ₁ (p - p') + σ₂ (p - p') = 0
          rw [map_sub, map_sub]; linarith
        have hσ_yd : σ₁ (y / diff) = σ₂ (y / diff) := by
          rw [map_div₀, map_div₀]
          field_simp [hdiff1, hdiff2]
          rw [show σ₂ diff = -σ₁ diff by linarith, show σ₂ y = -σ₁ y by linarith]
          ring
        let lam : ℚ := Algebra.trace ℚ K (y / diff) / 2
        have hlam_eq : y / diff = (lam : K) := eq_ratCast_of_ringHom_real_eq hne hcov hσ_yd
        have hdiff_ne : diff ≠ 0 := fun h0 ↦ hdiff1 (by rw [h0, map_zero])
        have ha'_comb : a' = ((1 - lam : ℚ) : K) * p' + (lam : K) * p := by
          have hmul : y = (lam : K) * diff := (div_eq_iff hdiff_ne).mp hlam_eq
          have : a' = p' + y := by dsimp only [y]; ring
          rw [this, hmul]; dsimp only [diff]; push_cast; ring
        have hσ1_comb : σ₁ a' = (1 - (lam : ℝ)) * σ₁ p' + (lam : ℝ) * σ₁ p := by
          have := congrArg σ₁ ha'_comb
          simpa [map_add, map_mul, map_ratCast] using this
        have hlam₀_R : 0 < (lam : ℝ) := by nlinarith
        have hlam₁_R : (lam : ℝ) < 1 := by nlinarith
        have hlam₀ : 0 < lam := by exact_mod_cast hlam₀_R
        have hlam₁ : lam < 1 := by exact_mod_cast hlam₁_R
        have h1_p : (1 : 𝓞 K) ∈ minimalVectors p := by
          simp [mem_minimalVectors_iff, hmin_p, ← htr_p]
        have h1_p' : (1 : 𝓞 K) ∈ minimalVectors p' := by
          simp [mem_minimalVectors_iff, hmin_p', ← htr_p']
        rw [ha'_comb]
        exact unaryMin_convex_comb (isPerfectUnary_tp hp') (isPerfectUnary_tp hp) hmin_p' hmin_p
          ⟨h1_p', h1_p⟩ hlam₀ hlam₁
  have htr_a_eq : a = ((s⁻¹ : ℚ) : K) * a' := by
    dsimp only [a']
    rw [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hs_pos.ne', Rat.cast_one, one_mul]
  rw [htr_a_eq, unaryMin_ratCast_mul (inv_pos.mpr hs_pos), hmin_a', ← htr_a_eq]
  have hm := unaryTrace_ratCast_mul_left s⁻¹ a' 1
  rw [unaryTrace_one_right, unaryTrace_one_right, htr_a', ← htr_a_eq] at hm
  exact hm.symm

/-- **Quadratic unit-reducibility/perfection criterion**: in a real quadratic number field `K`,
`perfectUnaryClassCount K = 1` if and only if `IsUnitReducible K`. -/
theorem quadratic_perfectUnaryClassCount_eq_one_iff_isUnitReducible
    (hdeg : Module.finrank ℚ K = 2) :
    perfectUnaryClassCount K = 1 ↔ IsUnitReducible K :=
  ⟨isUnitReducible_of_quadratic_perfectUnaryClassCount_eq_one hdeg,
    quadratic_perfectUnaryClassCount_eq_one_of_isUnitReducible hdeg⟩

/-- **Two-form fundamental interval criterion (`n_K = 2`)**: if `a, b` are inequivalent perfect
unary forms in a real quadratic field with `unaryMin a = unaryMin b`, bridged on opposite sides in
embedding-ratio order by `minimalVectors a ∩ minimalVectors b = {x₁, -x₁}` and
`minimalVectors a ∩ minimalVectors (b * u^2) = {x₂, -x₂}` for an infinite-order unit `u`, then
`perfectUnaryClassCount K = 2`. -/
theorem quadratic_perfectUnaryClassCount_eq_two_of_two_forms (hdeg : Module.finrank ℚ K = 2)
    {σ₁ σ₂ : K →+* ℝ} (hne_emb : σ₁ ≠ σ₂) (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂)
    {a b : K} (ha : IsPerfectUnary a) (hb : IsPerfectUnary b)
    (hne : ¬ UnaryHomothetyEquiv a b) (hmin : unaryMin a = unaryMin b)
    {u : (𝓞 K)ˣ} (hu : 1 < (σ₁ (u : K)) ^ 2) {x₁ x₂ : 𝓞 K} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hinter₁ : minimalVectors a ∩ minimalVectors b = {x₁, -x₁})
    (hinter₂ : minimalVectors a ∩ minimalVectors (b * ((u : 𝓞 K) : K) ^ 2) = {x₂, -x₂})
    (hratio₁ : σ₂ (b * ((u : 𝓞 K) : K) ^ 2) / σ₁ (b * ((u : 𝓞 K) : K) ^ 2) < σ₂ a / σ₁ a)
    (hratio₂ : σ₂ a / σ₁ a < σ₂ b / σ₁ b) :
    perfectUnaryClassCount K = 2 := by
  refine perfectUnaryClassCount_eq_two_of_forall ha hb hne fun p hp ↦ ?_
  obtain ⟨k, hklo, hkhi⟩ := exists_zpow_ratio_mem_Icc hne_emb hcov hu
    (isPerfectUnary_tp hp) (isPerfectUnary_tp hb)
  let p' : K := p * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hp' : IsPerfectUnary p' := hp.mul_unit_sq (u ^ k)
  have hequiv : UnaryHomothetyEquiv p p' :=
    (unaryHomothetyEquiv_iff p p').mpr ⟨1, u ^ k, one_pos, by simp [p']⟩
  let b' : K := b * ((u : 𝓞 K) : K) ^ 2
  have hb' : IsPerfectUnary b' := hb.mul_unit_sq u
  have hmin_b' : unaryMin b' = unaryMin a := (unaryMin_mul_unit_sq b u).trans hmin.symm
  rcases lt_trichotomy (σ₂ p' / σ₁ p') (σ₂ a / σ₁ a) with hlt | heq | hgt
  · rcases eq_or_lt_of_le hklo with hleft | hleft
    · right
      have hb'p' := quadratic_unaryHomothetyEquiv_of_ratio_eq hne_emb hcov
        (isPerfectUnary_tp hb') (isPerfectUnary_tp hp') hleft
      have hbb' : UnaryHomothetyEquiv b b' :=
        (unaryHomothetyEquiv_iff b b').mpr ⟨1, u, one_pos, by simp [b']⟩
      exact unaryHomothetyEquiv_trans hequiv
        (unaryHomothetyEquiv_trans (unaryHomothetyEquiv_symm hb'p') (unaryHomothetyEquiv_symm hbb'))
    · have hinter₂' : minimalVectors b' ∩ minimalVectors a = {x₂, -x₂} := by
        rw [Set.inter_comm]; exact hinter₂
      exact absurd (quadratic_not_isPerfectUnary_of_strict_ratio_btwn hdeg hne_emb hcov
        (isPerfectUnary_tp hb') (isPerfectUnary_tp ha) hmin_b' rfl hx₂ hinter₂' hratio₁ hp' hleft
        hlt) False.elim
  · left
    have hpa := quadratic_unaryHomothetyEquiv_of_ratio_eq hne_emb hcov
      (isPerfectUnary_tp hp') (isPerfectUnary_tp ha) heq
    exact unaryHomothetyEquiv_trans hequiv hpa
  · rcases eq_or_lt_of_le hkhi with hright | hright
    · right
      have hpb := quadratic_unaryHomothetyEquiv_of_ratio_eq hne_emb hcov
        (isPerfectUnary_tp hp') (isPerfectUnary_tp hb) hright
      exact unaryHomothetyEquiv_trans hequiv hpb
    · exact absurd (quadratic_not_isPerfectUnary_of_strict_ratio_btwn hdeg hne_emb hcov
        (isPerfectUnary_tp ha) (isPerfectUnary_tp hb) rfl hmin.symm hx₁ hinter₁ hratio₂ hp' hgt
        hright) False.elim

end QuadraticPerfectClassCriteria

end Papers.arxiv_2207_06385
