module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12982.FrobeniusWeights

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# T-Weights, T-Coweights, Affine Transform, and Cyclic Quotient Congruences

Formalization of Section 5 of Markus Perling, *Unfocused notes on the
Markoff equation and T-Singularities* (`arXiv:2210.12982v1`).

## Main declarations

- `RegularMarkoffTriple.wE`, `RegularMarkoffTriple.wG`, `RegularMarkoffTriple.wF`,
  `RegularMarkoffTriple.vE`, `RegularMarkoffTriple.vG`, `RegularMarkoffTriple.vF`,
  `RegularMarkoffTriple.wE_sq`, `RegularMarkoffTriple.wG_sq`, `RegularMarkoffTriple.wF_sq`
- `affine_transform`, `v_eq_linear`, `tcofactor_lemma`, `t_cofactor_lemma`
- `RegularMarkoffTriple.cyclic_quotient_modEq_g`, `RegularMarkoffTriple.cyclic_quotient_modEq_f`,
  `RegularMarkoffTriple.cyclic_quotient_modEq_e`, `RegularMarkoffTriple.modInvMul_sq_g`,
  `RegularMarkoffTriple.modInvMul_sq_f`, `RegularMarkoffTriple.modInvMul_sq_e`
- `fibonacci_pell_t_weights`

## Source correspondence

- Section 5:
  - Cyclic quotient T-singularity reduction `\frac{1}{g^2}(e^2, f^2) \sim \frac{1}{g^2}(1, gw_g-1)`
    (and `f^2`, `e^2` analogues): `RegularMarkoffTriple.cyclic_quotient_modEq_g`,
    `RegularMarkoffTriple.cyclic_quotient_modEq_f`, `RegularMarkoffTriple.cyclic_quotient_modEq_e`,
    `RegularMarkoffTriple.modInvMul_sq_g`, `RegularMarkoffTriple.modInvMul_sq_f`,
    `RegularMarkoffTriple.modInvMul_sq_e`.
  - Definition and T-coweights: `RegularMarkoffTriple.wE`,
    `RegularMarkoffTriple.wG`, `RegularMarkoffTriple.wF`, `RegularMarkoffTriple.vE`,
    `RegularMarkoffTriple.vG`, `RegularMarkoffTriple.vF`, `RegularMarkoffTriple.wE_sq`,
    `RegularMarkoffTriple.wG_sq`, `RegularMarkoffTriple.wF_sq`.
  - Lemma: `tcofactor_lemma`.
  - Corollary: `affine_transform`, `v_eq_linear`.
  - Lemma: `t_cofactor_lemma`.
  - Lemma: `fibonacci_pell_t_weights`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12982

/-! ### 1. T-weights and T-coweights -/

private lemma dvd_sq_add_nine_of_modEq {a b m w : ℤ} (hcop : IsCoprime a m)
    (hmod : a * w ≡ 3 * b [ZMOD m]) (hsq : m ∣ a ^ 2 + b ^ 2) : m ∣ w ^ 2 + 9 := by
  have hd : m ∣ a * w - 3 * b := dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp hmod)
  have hid : a ^ 2 * (w ^ 2 + 9) =
      (a * w + 3 * b) * (a * w - 3 * b) + 9 * (a ^ 2 + b ^ 2) := by ring
  exact (hcop.pow_left).symm.dvd_of_dvd_mul_left <| hid ▸ dvd_add
    (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hsq 9)

namespace RegularMarkoffTriple
/-- T-weight `w_e` (`-1` if `e = 1`, else `3 f⁻¹ g mod e`). -/
def wE (T : RegularMarkoffTriple) : ℤ := if T.e = 1 then -1 else modInvMul T.f (3 * T.g) T.e
/-- T-weight `w_g = 3 e⁻¹ f mod g`. -/
def wG (T : RegularMarkoffTriple) : ℤ := modInvMul T.e (3 * T.f) T.g
/-- T-weight `w_f = 3 g⁻¹ e mod f`. -/
def wF (T : RegularMarkoffTriple) : ℤ := modInvMul T.g (3 * T.e) T.f
@[simp] theorem wE_of_e_eq_one {T : RegularMarkoffTriple} (he : T.e = 1) : T.wE = -1 := by
  simp [wE, he]
/-- Divisibility `e ∣ w_e² + 9`. -/
theorem wE_sq_add_nine_dvd (T : RegularMarkoffTriple) : T.e ∣ T.wE ^ 2 + 9 := by
  by_cases h1 : T.e = 1
  · simp [wE, h1]
  · simp only [wE, h1, ↓reduceIte]
    exact dvd_sq_add_nine_of_modEq T.isCoprime_ef.symm (modInvMul_modEq T.e_pos T.isCoprime_ef.symm)
      ⟨3 * T.g * T.f - T.e, by linear_combination T.markoff_eq⟩
/-- Divisibility `g ∣ w_g² + 9`. -/
theorem wG_sq_add_nine_dvd (T : RegularMarkoffTriple) : T.g ∣ T.wG ^ 2 + 9 :=
  dvd_sq_add_nine_of_modEq T.isCoprime_eg (modInvMul_modEq T.g_pos T.isCoprime_eg)
    ⟨3 * T.e * T.f - T.g, by linear_combination T.markoff_eq⟩
/-- Divisibility `f ∣ w_f² + 9`. -/
theorem wF_sq_add_nine_dvd (T : RegularMarkoffTriple) : T.f ∣ T.wF ^ 2 + 9 :=
  dvd_sq_add_nine_of_modEq T.isCoprime_gf (modInvMul_modEq T.f_pos T.isCoprime_gf)
    ⟨3 * T.e * T.g - T.f, by linear_combination T.markoff_eq⟩
/-- T-coweight `v_e = (w_e² + 9) / e`. -/
def vE (T : RegularMarkoffTriple) : ℤ := (T.wE ^ 2 + 9) / T.e
/-- T-coweight `v_g = (w_g² + 9) / g`. -/
def vG (T : RegularMarkoffTriple) : ℤ := (T.wG ^ 2 + 9) / T.g
/-- T-coweight `v_f = (w_f² + 9) / f`. -/
def vF (T : RegularMarkoffTriple) : ℤ := (T.wF ^ 2 + 9) / T.f
/-- Defining identity `w_e² = -9 + v_e * e`. -/
theorem wE_sq (T : RegularMarkoffTriple) : T.wE ^ 2 = -9 + T.vE * T.e := by
  have h := Int.ediv_mul_cancel T.wE_sq_add_nine_dvd; change T.vE * T.e = T.wE ^ 2 + 9 at h; omega
/-- Defining identity `w_g² = -9 + v_g * g`. -/
theorem wG_sq (T : RegularMarkoffTriple) : T.wG ^ 2 = -9 + T.vG * T.g := by
  have h := Int.ediv_mul_cancel T.wG_sq_add_nine_dvd; change T.vG * T.g = T.wG ^ 2 + 9 at h; omega
/-- Defining identity `w_f² = -9 + v_f * f`. -/
theorem wF_sq (T : RegularMarkoffTriple) : T.wF ^ 2 = -9 + T.vF * T.f := by
  have h := Int.ediv_mul_cancel T.wF_sq_add_nine_dvd; change T.vF * T.f = T.wF ^ 2 + 9 at h; omega
end RegularMarkoffTriple

/-! ### 2. Affine transform, mutation laws, and T-cofactor equations -/

/-- Affine transform `w_x = 3 r_x - x` for every `RegularMarkoffTriple`. -/
theorem affine_transform (T : RegularMarkoffTriple) :
    T.wE = 3 * T.rE - T.e ∧ T.wG = 3 * T.rG - T.g ∧ T.wF = 3 * T.rF - T.f := by
  have hb := T.weight_bounds
  rw [RegularMarkoffTriple.rE_def, RegularMarkoffTriple.rG_def, RegularMarkoffTriple.rF_def] at hb
  have mkW : ∀ {a b m r : ℤ}, 0 < m → IsCoprime a m → a * r ≡ b [ZMOD m] →
      m < 3 * r → r < m - r → modInvMul a (3 * b) m = 3 * r - m :=
    fun {a b m r} hm hc hmod h1 h2 ↦ by
      have hmd : m ∣ b - a * r := Int.modEq_iff_dvd.mp hmod
      refine (eq_modInvMul_of_modEq hm hc (by omega) (by omega) (Int.modEq_iff_dvd.mpr ?_)).symm
      rw [show 3 * b - a * (3 * r - m) = 3 * (b - a * r) + m * a by ring]
      exact dvd_add (dvd_mul_of_dvd_right hmd 3) ⟨a, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [RegularMarkoffTriple.wE]
    split_ifs with h1
    · rw [RegularMarkoffTriple.rE_of_e_eq_one h1, h1]; ring
    · rw [RegularMarkoffTriple.rE_def]
      exact mkW T.e_pos T.isCoprime_ef.symm (modInvMul_modEq T.e_pos T.isCoprime_ef.symm)
        (hb.2.2.2.1.resolve_left h1) hb.1
  · rw [RegularMarkoffTriple.rG_def]
    exact mkW T.g_pos T.isCoprime_eg (modInvMul_modEq T.g_pos T.isCoprime_eg)
      hb.2.2.2.2.1 hb.2.1
  · rcases eq_or_lt_of_le T.two_le_f with hf2 | hf2
    · have hf2' : T.f = 2 := hf2.symm
      have hr1 : T.rF = 1 := by have := T.rF_pos; have := T.rF_lt; omega
      have hodd : ∀ x : ℤ, IsCoprime x 2 → x % 2 = 1 := fun x ⟨u, v, huv⟩ ↦ by
        rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx
        · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hx
          have : (2 : ℤ) ∣ 1 := ⟨u * k + v, by linear_combination -huv⟩; omega
        · exact hx
      have he2 : T.e % 2 = 1 := hodd T.e (hf2' ▸ T.isCoprime_ef)
      have hg2 : T.g % 2 = 1 := hodd T.g (hf2' ▸ T.isCoprime_gf)
      change modInvMul T.g (3 * T.e) T.f = 3 * T.rF - T.f
      exact (eq_modInvMul_of_modEq T.f_pos T.isCoprime_gf (by omega) (by omega) <| by
        rw [hf2', hr1]; exact Int.modEq_iff_dvd.mpr ⟨(3 * T.e - T.g) / 2, by omega⟩).symm
    · rw [RegularMarkoffTriple.rF_def]
      exact mkW T.f_pos T.isCoprime_gf (modInvMul_modEq T.f_pos T.isCoprime_gf)
        hb.2.2.2.2.2 (hb.2.2.1 hf2)

/-- Linear expression `v_x = 9 s_x - 6 r_x + x` for T-coweights of a `RegularMarkoffTriple`. -/
theorem v_eq_linear (T : RegularMarkoffTriple) :
    T.vE = 9 * T.sE - 6 * T.rE + T.e ∧ T.vG = 9 * T.sG - 6 * T.rG + T.g ∧
    T.vF = 9 * T.sF - 6 * T.rF + T.f := by
  obtain ⟨hwE, hwG, hwF⟩ := affine_transform T
  refine ⟨mul_right_cancel₀ T.e_pos.ne' ?_, mul_right_cancel₀ T.g_pos.ne' ?_,
    mul_right_cancel₀ T.f_pos.ne' ?_⟩
  · have h1 := T.wE_sq; have h2 := T.rE_sq; rw [hwE] at h1; linear_combination -h1 + 9 * h2
  · have h1 := T.wG_sq; have h2 := T.rG_sq; rw [hwG] at h1; linear_combination -h1 + 9 * h2
  · have h1 := T.wF_sq; have h2 := T.rF_sq; rw [hwF] at h1; linear_combination -h1 + 9 * h2

/-- T-weight and T-coweight mutation laws, slope monotonicity, and half-bounds. -/
theorem tcofactor_lemma (T : RegularMarkoffTriple) :
    (T.leftMut.wE = T.wE ∧ T.leftMut.wF = T.wG ∧ T.leftMut.wG = 3 * T.e * T.wG - T.wF ∧
     T.leftMut.vE = T.vE ∧ T.leftMut.vF = T.vG ∧ T.leftMut.vG = 3 * T.e * T.vG - T.vF) ∧
    (T.rightMut.wF = T.wF ∧ T.rightMut.wE = T.wG ∧ T.rightMut.wG = 3 * T.f * T.wG - T.wE ∧
     T.rightMut.vF = T.vF ∧ T.rightMut.vE = T.vG ∧ T.rightMut.vG = 3 * T.f * T.vG - T.vE) ∧
    ((T.wE : ℚ) / T.e < (T.wG : ℚ) / T.g ∧ (T.wG : ℚ) / T.g < (T.wF : ℚ) / T.f) ∧
    (T.wE < T.e - T.wE ∧ T.wG < T.g - T.wG ∧ (2 < T.f → T.wF < T.f - T.wF)) := by
  obtain ⟨hwE, hwG, hwF⟩ := affine_transform T
  obtain ⟨hwLE, hwLG, hwLF⟩ := affine_transform T.leftMut
  obtain ⟨hwRE, hwRG, hwRF⟩ := affine_transform T.rightMut
  obtain ⟨hvE, hvG, hvF⟩ := v_eq_linear T
  obtain ⟨hvLE, hvLG, hvLF⟩ := v_eq_linear T.leftMut
  obtain ⟨hvRE, hvRG, hvRF⟩ := v_eq_linear T.rightMut
  have hLw := T.leftMut_weights; have hRw := T.rightMut_weights
  have hs := T.slopes_lt; have hb := T.weight_bounds
  have hsl : ∀ a b r₁ r₂ : ℤ, 0 < a → 0 < b → (r₁ : ℚ) / a < (r₂ : ℚ) / b →
      ((3 * r₁ - a : ℤ) : ℚ) / a < ((3 * r₂ - b : ℤ) : ℚ) / b := fun a b r₁ r₂ ha hb h ↦ by
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast
    have h1 : (3 * (r₁ : ℚ) - a) / a = 3 * ((r₁ : ℚ) / a) - 1 := by field_simp
    have h2 : (3 * (r₂ : ℚ) - b) / b = 3 * ((r₂ : ℚ) / b) - 1 := by field_simp
    linarith
  exact ⟨⟨by rw [hwLE, hwE, hLw.1, T.leftMut_e], by rw [hwLF, hwG, hLw.2.1, T.leftMut_f],
    by rw [hwLG, hwG, hwF, hLw.2.2, T.leftMut_g]; ring,
    by rw [hvLE, hvE, hLw.1, T.leftMut_sE, T.leftMut_e],
    by rw [hvLF, hvG, hLw.2.1, T.leftMut_sF, T.leftMut_f],
    by rw [hvLG, hvG, hvF, hLw.2.2, T.leftMut_sG, T.leftMut_g]; ring⟩,
   ⟨by rw [hwRF, hwF, hRw.1, T.rightMut_f], by rw [hwRE, hwG, hRw.2.1, T.rightMut_e],
    by rw [hwRG, hwG, hwE, hRw.2.2, T.rightMut_g]; ring,
    by rw [hvRF, hvF, hRw.1, T.rightMut_sF, T.rightMut_f],
    by rw [hvRE, hvG, hRw.2.1, T.rightMut_sE, T.rightMut_e],
    by rw [hvRG, hvG, hvE, hRw.2.2, T.rightMut_sG, T.rightMut_g]; ring⟩,
   ⟨by rw [hwE, hwG]; exact hsl T.e T.g T.rE T.rG T.e_pos T.g_pos hs.1,
    by rw [hwG, hwF]; exact hsl T.g T.f T.rG T.rF T.g_pos T.f_pos hs.2⟩,
   by rw [hwE]; have := hb.1; omega, by rw [hwG]; have := hb.2.1; omega,
   fun h2 ↦ by rw [hwF]; have := hb.2.2.1 h2; omega⟩

/-- T-weight cofactor equations and linear/bilinear T-coweight identities. -/
theorem t_cofactor_lemma (T : RegularMarkoffTriple) :
    (T.g * T.wF - T.f * T.wG = 3 * T.e ∧ T.e * T.wG - T.g * T.wE = 3 * T.f ∧
      T.e * T.wF - T.f * T.wE = 3 * T.parentG) ∧
    (T.parentG * T.wG = T.e * T.wE + T.f * T.wF) ∧
    (T.f * T.vE = T.wE * T.wF + 3 * (T.wG - 3 * T.f * T.wE) ∧
      T.e * T.vF = T.wE * T.wF + 3 * (3 * T.e * T.wF - T.wG)) := by
  obtain ⟨hwE, hwG, hwF⟩ := affine_transform T
  have hc1 := T.cofactor_g_rF_sub_f_rG; have hc2 := T.cofactor_e_rG_sub_g_rE
  have hc3 := T.cofactor_e_rF_sub_f_rE
  have h1 : T.g * T.wF - T.f * T.wG = 3 * T.e := by rw [hwF, hwG]; linear_combination 3 * hc1
  have h2 : T.e * T.wG - T.g * T.wE = 3 * T.f := by rw [hwG, hwE]; linear_combination 3 * hc2
  have h3 : T.e * T.wF - T.f * T.wE = 3 * T.parentG := by rw [hwF, hwE]; linear_combination 3 * hc3
  have h4 : T.parentG * T.wG = T.e * T.wE + T.f * T.wF := by
    have : 3 * (T.parentG * T.wG) = 3 * (T.e * T.wE + T.f * T.wF) := by
      linear_combination -T.wG * h3 + T.wE * h1 + T.wF * h2
    omega
  have h5 : T.f * T.vE = T.wE * T.wF + 3 * (T.wG - 3 * T.f * T.wE) := by
    refine mul_left_cancel₀ T.e_pos.ne' ?_
    linear_combination -T.f * T.wE_sq - T.wE * h3 - 3 * h2 - 3 * T.wE * T.parentG_def
  have h6 : T.e * T.vF = T.wE * T.wF + 3 * (3 * T.e * T.wF - T.wG) := by
    refine mul_left_cancel₀ T.f_pos.ne' ?_
    linear_combination -T.e * T.wF_sq + T.wF * h3 - 3 * h1 + 3 * T.wF * T.parentG_def
  exact ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩

/-! ### 3. Cyclic quotient T-singularity congruences modulo `g²`, `f²`, and `e²` -/

namespace RegularMarkoffTriple
/-- Positivity `0 < w_g` and upper bound `w_g < g` for every `RegularMarkoffTriple`. -/
theorem wG_bounds (T : RegularMarkoffTriple) : 0 < T.wG ∧ T.wG < T.g := by
  have hb := T.weight_bounds; rw [(affine_transform T).2.1]
  exact ⟨by have := hb.2.2.2.2.1; omega, by have := hb.2.1; omega⟩
/-- Positivity `0 < w_f` and upper bound `w_f < f` for every `RegularMarkoffTriple`. -/
theorem wF_bounds (T : RegularMarkoffTriple) : 0 < T.wF ∧ T.wF < T.f := by
  have hb := T.weight_bounds; rw [(affine_transform T).2.2]
  refine ⟨by have := hb.2.2.2.2.2; omega, ?_⟩
  rcases eq_or_lt_of_le T.two_le_f with hf2 | hf2
  · have := T.rF_lt; omega
  · have := hb.2.2.1 hf2; omega
/-- For `1 < e`, `0 < w_e` and `w_e < e`. -/
theorem wE_bounds_of_one_lt_e {T : RegularMarkoffTriple} (he : 1 < T.e) :
    0 < T.wE ∧ T.wE < T.e := by
  have hb := T.weight_bounds; rw [(affine_transform T).1]
  exact ⟨by have := hb.2.2.2.1.resolve_left (by omega); omega, by have := hb.1; omega⟩
/-- Cyclic quotient T-singularity congruence `e² (g w_g - 1) ≡ f² [ZMOD g²]`. -/
theorem cyclic_quotient_modEq_g (T : RegularMarkoffTriple) :
    T.e ^ 2 * (T.g * T.wG - 1) ≡ T.f ^ 2 [ZMOD T.g ^ 2] :=
  Int.modEq_iff_dvd.mpr ⟨-T.e * T.wE - 1,
    by linear_combination T.markoff_eq - T.e * T.g * (t_cofactor_lemma T).1.2.1⟩
/-- Cyclic quotient T-singularity congruence `g² (f w_f - 1) ≡ e² [ZMOD f²]`. -/
theorem cyclic_quotient_modEq_f (T : RegularMarkoffTriple) :
    T.g ^ 2 * (T.f * T.wF - 1) ≡ T.e ^ 2 [ZMOD T.f ^ 2] :=
  Int.modEq_iff_dvd.mpr ⟨-T.g * T.wG - 1,
    by linear_combination T.markoff_eq - T.f * T.g * (t_cofactor_lemma T).1.1⟩
/-- Cyclic quotient T-singularity congruence `f² (e w_e - 1) ≡ g² [ZMOD e²]`. -/
theorem cyclic_quotient_modEq_e (T : RegularMarkoffTriple) :
    T.f ^ 2 * (T.e * T.wE - 1) ≡ T.g ^ 2 [ZMOD T.e ^ 2] :=
  Int.modEq_iff_dvd.mpr ⟨9 * T.f ^ 2 - T.f * T.wF - 1, by
    linear_combination T.markoff_eq + T.e * T.f * (t_cofactor_lemma T).1.2.2 +
      3 * T.e * T.f * T.parentG_def⟩
/-- Canonical reduced residue `e⁻² f² mod g² = g w_g - 1`. -/
theorem modInvMul_sq_g (T : RegularMarkoffTriple) :
    modInvMul (T.e ^ 2) (T.f ^ 2) (T.g ^ 2) = T.g * T.wG - 1 := by
  obtain ⟨hw0, hw1⟩ := T.wG_bounds; have hg5 := T.five_le_g
  exact (eq_modInvMul_of_modEq (sq_pos_of_pos T.g_pos) (T.isCoprime_eg.pow)
    (by nlinarith) (by nlinarith) T.cyclic_quotient_modEq_g).symm
/-- Canonical reduced residue `g⁻² e² mod f² = f w_f - 1`. -/
theorem modInvMul_sq_f (T : RegularMarkoffTriple) :
    modInvMul (T.g ^ 2) (T.e ^ 2) (T.f ^ 2) = T.f * T.wF - 1 := by
  obtain ⟨hw0, hw1⟩ := T.wF_bounds; have hf2 := T.two_le_f
  exact (eq_modInvMul_of_modEq (sq_pos_of_pos T.f_pos) (T.isCoprime_gf.pow)
    (by nlinarith) (by nlinarith) T.cyclic_quotient_modEq_f).symm
/-- For `1 < e`, canonical reduced residue `f⁻² g² mod e² = e w_e - 1`. -/
theorem modInvMul_sq_e {T : RegularMarkoffTriple} (he : 1 < T.e) :
    modInvMul (T.f ^ 2) (T.g ^ 2) (T.e ^ 2) = T.e * T.wE - 1 := by
  obtain ⟨hw0, hw1⟩ := T.wE_bounds_of_one_lt_e he
  exact (eq_modInvMul_of_modEq (sq_pos_of_pos T.e_pos) (T.isCoprime_ef.symm.pow)
    (by nlinarith) (by nlinarith) T.cyclic_quotient_modEq_e).symm
end RegularMarkoffTriple

/-! ### 4. Fibonacci and Pell branch T-weights and T-coweights -/

/-- Explicit T-weights, differences, and T-coweights on the Fibonacci and Pell branches. -/
theorem fibonacci_pell_t_weights {n : ℕ} (hn : 2 ≤ n) :
    (let T := markoffAt (List.replicate (n - 2) .L)
     T.e = 1 ∧ T.g = Nat.fib (2 * n + 1) ∧ T.f = Nat.fib (2 * n - 1) ∧
     T.wE = -1 ∧ T.wG = fibInt (2 * (n : ℤ) - 3) ∧ T.wF = fibInt (2 * (n : ℤ) - 5) ∧
     T.e - T.wE = 2 ∧ T.g - T.wG = lucasInt (2 * (n : ℤ) - 1) ∧
       T.f - T.wF = lucasInt (2 * (n : ℤ) - 3) ∧
     T.vE = 10 ∧ T.vG = fibInt (2 * (n : ℤ) - 7) ∧ T.vF = fibInt (2 * (n : ℤ) - 9)) ∧
    (let T := markoffAt (List.replicate (n - 1) .R)
     T.e = pell (2 * n - 1) ∧ T.g = pell (2 * n + 1) ∧ T.f = 2 ∧
     T.wE = pellS (2 * (n : ℤ) - 3) ∧ T.wG = pellS (2 * (n : ℤ) - 1) ∧ T.wF = 1 ∧
     T.e - T.wE = pellQ (2 * (n : ℤ) - 3) ∧ T.g - T.wG = pellQ (2 * (n : ℤ) - 1) ∧
       T.f - T.wF = 1 ∧
     T.vE = pellR (2 * (n : ℤ) - 5) ∧ T.vG = pellR (2 * (n : ℤ) - 3) ∧ T.vF = 5) := by
  have fsh : ∀ s k : ℤ, fibInt (k + 2 + s) = 1 * fibInt (k + 1 + s) + fibInt (k + s) := fun s k ↦ by
    rw [one_mul, show k + 2 + s = (k + s) + 2 by ring, show k + 1 + s = (k + s) + 1 by ring]
    exact fibInt_add_two (k + s)
  have lsh : ∀ s k : ℤ, lucasInt (k + 2 + s) = 1 * lucasInt (k + 1 + s) + lucasInt (k + s) :=
    fun s k ↦ by
      rw [one_mul, show k + 2 + s = (k + s) + 2 by ring, show k + 1 + s = (k + s) + 1 by ring]
      exact lucasInt_add_two (k + s)
  have psh : ∀ s k : ℤ, pellInt (k + 2 + s) = 2 * pellInt (k + 1 + s) + pellInt (k + s) :=
    fun s k ↦ by
      rw [show k + 2 + s = (k + s) + 2 by ring, show k + 1 + s = (k + s) + 1 by ring]
      exact pellInt_add_two (k + s)
  have hfib : ∀ k : ℤ, 3 * fibInt (k - 2) - fibInt k = fibInt (k - 4) ∧
      fibInt k - fibInt (k - 4) = lucasInt (k - 2) ∧
      9 * fibInt (k - 4) - 6 * fibInt (k - 2) + fibInt k = fibInt (k - 8) := fun k ↦ by
    have h1 := eq_of_two_step_rec (c := 1) (f := fun m ↦ 3 * fibInt (m + 2) - fibInt (m + 4))
      (g := fun m ↦ fibInt (m + 0))
      (fun m ↦ by linear_combination 3 * fsh 2 m - fsh 4 m) (fsh 0) rfl rfl (k - 4)
    have h2 := eq_of_two_step_rec (c := 1) (f := fun m ↦ fibInt (m + 4) - fibInt (m + 0))
      (g := fun m ↦ lucasInt (m + 2))
      (fun m ↦ by linear_combination fsh 4 m - fsh 0 m) (lsh 2) rfl rfl (k - 4)
    have h3 := eq_of_two_step_rec (c := 1)
      (f := fun m ↦ 9 * fibInt (m + 4) - 6 * fibInt (m + 6) + fibInt (m + 8))
      (g := fun m ↦ fibInt (m + 0))
      (fun m ↦ by linear_combination 9 * fsh 4 m - 6 * fsh 6 m + fsh 8 m) (fsh 0) rfl rfl (k - 8)
    ring_nf at h1 h2 h3 ⊢; exact ⟨h1, h2, h3⟩
  have hpell : ∀ k : ℤ, 3 * pellInt (k - 1) - pellInt k = pellS (k - 2) ∧
      pellInt k - pellS (k - 2) = pellQ (k - 2) ∧
      9 * pellInt (k - 2) - 6 * pellInt (k - 1) + pellInt k = pellR (k - 4) := fun k ↦ by
    have h1 := eq_of_two_step_rec (c := 2) (f := fun m ↦ 3 * pellInt (m + 1) - pellInt (m + 2))
      (g := pellS) (fun m ↦ by linear_combination 3 * psh 1 m - psh 2 m)
      pellS_add_two rfl rfl (k - 2)
    have h2 := eq_of_two_step_rec (c := 2) (f := fun m ↦ 2 * pellInt (m + 2) - 3 * pellInt (m + 1))
      (g := pellQ) (fun m ↦ by linear_combination 2 * psh 2 m - 3 * psh 1 m)
      pellQ_add_two rfl rfl (k - 2)
    have h3 := eq_of_two_step_rec (c := 2)
      (f := fun m ↦ 9 * pellInt (m + 2) - 6 * pellInt (m + 3) + pellInt (m + 4))
      (g := pellR) (fun m ↦ by linear_combination 9 * psh 2 m - 6 * psh 3 m + psh 4 m)
      pellR_add_two rfl rfl (k - 4)
    ring_nf at h1 h2 h3 ⊢
    exact ⟨h1, by linear_combination h1 + h2, h3⟩
  have cf : ∀ m : ℕ, ∀ z : ℤ, (m : ℤ) = z → (Nat.fib m : ℤ) = fibInt z := by
    rintro m z rfl; exact (fibInt_ofNat m).symm
  have cp : ∀ m : ℕ, ∀ z : ℤ, (m : ℤ) = z → (pell m : ℤ) = pellInt z := by
    rintro m z rfl; exact (pellInt_ofNat m).symm
  constructor
  · set T := markoffAt (List.replicate (n - 2) .L)
    have hm := markoffAt_replicate_L (n - 2); have hw := markoffAt_replicate_L_weights (n - 2)
    obtain ⟨hwE, hwG, hwF⟩ := affine_transform T; obtain ⟨hvE, hvG, hvF⟩ := v_eq_linear T
    rw [show 2 * (n - 2) + 5 = 2 * n + 1 by omega, show 2 * (n - 2) + 3 = 2 * n - 1 by omega] at hm
    rw [show 2 * (n - 2) + 3 = 2 * n - 1 by omega, show 2 * (n - 2) + 1 = 2 * n - 3 by omega] at hw
    have hg : T.g = fibInt (2 * (n : ℤ) + 1) := hm.2.1.trans (cf _ _ (by omega))
    have hf : T.f = fibInt (2 * (n : ℤ) - 1) := hm.2.2.trans (cf _ _ (by omega))
    have hrG : T.rG = fibInt (2 * (n : ℤ) - 1) := hw.2.1.trans (cf _ _ (by omega))
    have hrF : T.rF = fibInt (2 * (n : ℤ) - 3) := hw.2.2.1.trans (cf _ _ (by omega))
    have hsG : T.sG = fibInt (2 * (n : ℤ) - 3) := hw.2.2.2.2.1.trans (cf _ _ (by omega))
    have hsF : T.sF = fibInt (2 * (n : ℤ) - 5) := hw.2.2.2.2.2.trans (by congr 1; omega)
    have ht1 := hfib (2 * (n : ℤ) + 1); have ht2 := hfib (2 * (n : ℤ) - 1)
    rw [show 2 * (n : ℤ) + 1 - 2 = 2 * n - 1 by omega,
        show 2 * (n : ℤ) + 1 - 4 = 2 * n - 3 by omega,
        show 2 * (n : ℤ) + 1 - 8 = 2 * n - 7 by omega] at ht1
    rw [show 2 * (n : ℤ) - 1 - 2 = 2 * n - 3 by omega,
        show 2 * (n : ℤ) - 1 - 4 = 2 * n - 5 by omega,
        show 2 * (n : ℤ) - 1 - 8 = 2 * n - 9 by omega] at ht2
    have hwE' : T.wE = -1 := by rw [hwE, hw.1, hm.1]; rfl
    exact ⟨hm.1, hm.2.1, hm.2.2, hwE', by rw [hwG, hrG, hg]; exact ht1.1,
      by rw [hwF, hrF, hf]; exact ht2.1, by rw [hm.1, hwE']; norm_num,
      by rw [hg, hwG, hrG, hg]; exact ht1.1 ▸ ht1.2.1,
      by rw [hf, hwF, hrF, hf]; exact ht2.1 ▸ ht2.2.1,
      by rw [hvE, hw.2.2.2.1, hw.1, hm.1]; rfl,
      by rw [hvG, hsG, hrG, hg]; exact ht1.2.2, by rw [hvF, hsF, hrF, hf]; exact ht2.2.2⟩
  · set T := markoffAt (List.replicate (n - 1) .R)
    have hm := markoffAt_replicate_R (n - 1); have hw := markoffAt_replicate_R_weights (n - 1)
    dsimp only at hw
    obtain ⟨hwE, hwG, hwF⟩ := affine_transform T; obtain ⟨hvE, hvG, hvF⟩ := v_eq_linear T
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show 2 * (n - 1) + 3 = 2 * n + 1 by omega] at hm
    rw [show 2 * (n - 1) + 2 = 2 * n by omega, show 2 * (n - 1) + 1 = 2 * n - 1 by omega,
        show 2 * (n - 1) = 2 * n - 2 by omega] at hw
    have he : T.e = pellInt (2 * (n : ℤ) - 1) := hm.1.trans (cp _ _ (by omega))
    have hg : T.g = pellInt (2 * (n : ℤ) + 1) := hm.2.1.trans (cp _ _ (by omega))
    have hrE : T.rE = pellInt (2 * (n : ℤ) - 2) := hw.1.trans (cp _ _ (by omega))
    have hrG : T.rG = pellInt (2 * (n : ℤ)) := hw.2.1.trans (cp _ _ (by omega))
    have hsE : T.sE = pellInt (2 * (n : ℤ) - 3) := hw.2.2.2.1.trans (by congr 1; omega)
    have hsG : T.sG = pellInt (2 * (n : ℤ) - 1) := hw.2.2.2.2.1.trans (cp _ _ (by omega))
    have ht1 := hpell (2 * (n : ℤ) - 1); have ht2 := hpell (2 * (n : ℤ) + 1)
    rw [show 2 * (n : ℤ) - 1 - 1 = 2 * n - 2 by omega,
        show 2 * (n : ℤ) - 1 - 2 = 2 * n - 3 by omega,
        show 2 * (n : ℤ) - 1 - 4 = 2 * n - 5 by omega] at ht1
    rw [show 2 * (n : ℤ) + 1 - 1 = 2 * n by omega,
        show 2 * (n : ℤ) + 1 - 2 = 2 * n - 1 by omega,
        show 2 * (n : ℤ) + 1 - 4 = 2 * n - 3 by omega] at ht2
    have hwF' : T.wF = 1 := by rw [hwF, hw.2.2.1, hm.2.2]; rfl
    exact ⟨hm.1, hm.2.1, hm.2.2, by rw [hwE, hrE, he]; exact ht1.1,
      by rw [hwG, hrG, hg]; exact ht2.1, hwF',
      by rw [he, hwE, hrE, he]; exact ht1.1 ▸ ht1.2.1,
      by rw [hg, hwG, hrG, hg]; exact ht2.1 ▸ ht2.2.1, by rw [hm.2.2, hwF']; norm_num,
      by rw [hvE, hsE, hrE, he]; exact ht1.2.2, by rw [hvG, hsG, hrG, hg]; exact ht2.2.2,
      by rw [hvF, hw.2.2.2.2.2, hw.2.2.1, hm.2.2]; rfl⟩

end Papers.arxiv_2210_12982
