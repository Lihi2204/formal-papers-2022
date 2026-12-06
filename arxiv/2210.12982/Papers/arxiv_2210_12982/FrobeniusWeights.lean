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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2210_12982.MarkoffTree

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Frobenius Weights, Coweights, Slope Monotonicity, Sharp Bounds, and Growth
Section 3.1 of Markus Perling (`arXiv:2210.12982v1`).
## Main declarations & source correspondence
- Equation: `modInvMul`, `RegularMarkoffTriple.rE/.rG/.rF`,
  `.sE/.sG/.sF`, `.cofactor_g_rF_sub_f_rG`, `.cofactor_e_rG_sub_g_rE`, `.cofactor_e_rF_sub_f_rE`.
- Lemma & Corollary:
  `RegularMarkoffTriple.leftMut_weights`, `.rightMut_weights`, `.leftMut_sG`, `.rightMut_sG`,
  `.slopes_lt`, `.weight_bounds`, `slope_interval_of_prefix`, `slope_strictMono_lex`,
  `left_mutation_tfae`.
- Fibonacci/Pell weights, Lemma & Lemma:
  `recSeq`, `fibInt`, `lucasInt`, `pellInt`, `pellQ`, `pellR`, `pellS`,
  `markoffAt_replicate_L_weights`, `markoffAt_replicate_R_weights`, `delta1`, `delta2`,
  `somewhat_sharp_bound_of_markoff`, `somewhat_sharp_bound`, `branchSeq`, `branch_eq_markoffAt`,
  `growth_lemma`.
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2210_12982

/-! ### 1. Modular inverse multiplication and Frobenius weights/coweights -/
/-- Canonical residue in `[0, m)` of `a⁻¹ * b` modulo `m` (returns `0` when `m = 1`). -/
def modInvMul (a b m : ℤ) : ℤ := (((a : ZMod m.natAbs)⁻¹ * (b : ZMod m.natAbs)).val : ℤ)
/-- `modInvMul a b m` is nonnegative. -/
theorem modInvMul_nonneg (a b m : ℤ) : 0 ≤ modInvMul a b m := Int.natCast_nonneg _
/-- For `0 < m`, `modInvMul a b m < m`. -/
theorem modInvMul_lt {a b m : ℤ} (hm : 0 < m) : modInvMul a b m < m := by
  have : NeZero m.natAbs := ⟨by omega⟩; have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
  rw [modInvMul, ← hnat]; exact_mod_cast ZMod.val_lt ((a : ZMod m.natAbs)⁻¹ * (b : ZMod m.natAbs))
@[simp] theorem modInvMul_one (a b : ℤ) : modInvMul a b 1 = 0 := by
  have := modInvMul_nonneg a b 1; have := modInvMul_lt (a := a) (b := b) zero_lt_one; omega
/-- Congruence `a * modInvMul a b m ≡ b [ZMOD m]` when `IsCoprime a m`. -/
theorem modInvMul_modEq {a b m : ℤ} (hm : 0 < m) (hcop : IsCoprime a m) :
    a * modInvMul a b m ≡ b [ZMOD m] := by
  have : NeZero m.natAbs := ⟨by omega⟩; have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
  have hcast : ((b - a * modInvMul a b m : ℤ) : ZMod m.natAbs) = 0 := by
    push_cast [modInvMul]; rw [ZMod.natCast_zmod_val, ← mul_assoc,
      ZMod.intCast_mul_inv_eq_one (hnat ▸ hcop), one_mul, sub_self]
  exact Int.modEq_iff_dvd.mpr <| hnat ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
/-- Uniqueness characterization of `modInvMul a b m` as the residue in `[0, m)`. -/
theorem eq_modInvMul_of_modEq {a b m r : ℤ} (hm : 0 < m) (hcop : IsCoprime a m)
    (hr0 : 0 ≤ r) (hrm : r < m) (hmod : a * r ≡ b [ZMOD m]) : r = modInvMul a b m := by
  obtain ⟨k, hk⟩ := hcop.symm.dvd_of_dvd_mul_left (show m ∣ a * (r - modInvMul a b m) by
    simpa [mul_sub] using dvd_sub (Int.modEq_iff_dvd.mp (modInvMul_modEq (b := b) hm hcop))
      (Int.modEq_iff_dvd.mp hmod))
  have := modInvMul_nonneg a b m; have := modInvMul_lt (a := a) (b := b) hm
  rcases (by omega : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k) with h | rfl | h <;> nlinarith
private lemma dvd_sq_add_one_of_modEq {a b m r : ℤ} (hcop : IsCoprime a m)
    (hmod : a * r ≡ b [ZMOD m]) (hsq : m ∣ a ^ 2 + b ^ 2) : m ∣ r ^ 2 + 1 := by
  have hd : m ∣ a * r - b := dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp hmod)
  exact (hcop.pow_left).symm.dvd_of_dvd_mul_left <|
    (show a ^ 2 * (r ^ 2 + 1) = (a * r + b) * (a * r - b) + (a ^ 2 + b ^ 2) by ring) ▸
      dvd_add (dvd_mul_of_dvd_right hd _) hsq
private lemma eq_zero_of_dvd_of_dvd_of_lt {a b X : ℤ} (hcop : IsCoprime a b) (hda : a ∣ X)
    (hdb : b ∣ X) (hlo : -(a * b) < X) (hhi : X < a * b) : X = 0 := by
  obtain ⟨k, hk⟩ := hcop.mul_dvd hda hdb
  rcases (by omega : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k) with h | rfl | h <;> nlinarith

namespace RegularMarkoffTriple
/-- Frobenius weight `r_e` (`0` when `e = 1`, else `f⁻¹ g mod e`). -/
def rE (T : RegularMarkoffTriple) : ℤ := modInvMul T.f T.g T.e
/-- Defining equation for `rE`. -/
theorem rE_def (T : RegularMarkoffTriple) : T.rE = modInvMul T.f T.g T.e := by rfl
/-- Frobenius weight `r_g = e⁻¹ f mod g`. -/
def rG (T : RegularMarkoffTriple) : ℤ := modInvMul T.e T.f T.g
/-- Defining equation for `rG`. -/
theorem rG_def (T : RegularMarkoffTriple) : T.rG = modInvMul T.e T.f T.g := by rfl
/-- Frobenius weight `r_f = g⁻¹ e mod f`. -/
def rF (T : RegularMarkoffTriple) : ℤ := modInvMul T.g T.e T.f
/-- Defining equation for `rF`. -/
theorem rF_def (T : RegularMarkoffTriple) : T.rF = modInvMul T.g T.e T.f := by rfl
@[simp] theorem rE_of_e_eq_one {T : RegularMarkoffTriple} (he : T.e = 1) : T.rE = 0 := by
  simp [rE, he]
/-- Frobenius coweight `s_e = (r_e² + 1) / e`. -/
def sE (T : RegularMarkoffTriple) : ℤ := (T.rE ^ 2 + 1) / T.e
/-- Frobenius coweight `s_g = (r_g² + 1) / g`. -/
def sG (T : RegularMarkoffTriple) : ℤ := (T.rG ^ 2 + 1) / T.g
/-- Frobenius coweight `s_f = (r_f² + 1) / f`. -/
def sF (T : RegularMarkoffTriple) : ℤ := (T.rF ^ 2 + 1) / T.f
section
variable (T : RegularMarkoffTriple)
/-- Nonnegativity `0 ≤ r_e`. -/
theorem rE_nonneg : 0 ≤ T.rE := modInvMul_nonneg _ _ _
/-- Nonnegativity `0 ≤ r_g`. -/
theorem rG_nonneg : 0 ≤ T.rG := modInvMul_nonneg _ _ _
/-- Nonnegativity `0 ≤ r_f`. -/
theorem rF_nonneg : 0 ≤ T.rF := modInvMul_nonneg _ _ _
/-- Upper bound `r_e < e`. -/
theorem rE_lt : T.rE < T.e := modInvMul_lt T.e_pos
/-- Upper bound `r_g < g`. -/
theorem rG_lt : T.rG < T.g := modInvMul_lt T.g_pos
/-- Upper bound `r_f < f`. -/
theorem rF_lt : T.rF < T.f := modInvMul_lt T.f_pos
private lemma modInvMul_pos_of_lt {a b m : ℤ} (hm : 1 < m) (ha : IsCoprime a m)
    (hb : IsCoprime b m) : 0 < modInvMul a b m :=
  (modInvMul_nonneg a b m).lt_of_ne' fun h0 ↦ by
    have hmod : a * modInvMul a b m ≡ b [ZMOD m] := modInvMul_modEq (by omega) ha
    rw [h0, mul_zero] at hmod; rcases Int.isUnit_iff.mp (hb.symm.isUnit_of_dvd' dvd_rfl
      (Int.modEq_zero_iff_dvd.mp hmod.symm)) with h | h <;> omega
/-- Strict positivity `0 < r_f`. -/
theorem rF_pos : 0 < T.rF := modInvMul_pos_of_lt T.one_lt_f T.isCoprime_gf T.isCoprime_ef
/-- Strict positivity `0 < r_g`. -/
theorem rG_pos : 0 < T.rG :=
  modInvMul_pos_of_lt (by linarith [T.two_lt_g]) T.isCoprime_eg T.isCoprime_gf.symm
private lemma sq_eq_neg_one_add_ediv {a b m : ℤ} (hm : 0 < m) (hcop : IsCoprime a m)
    (hsq : m ∣ a ^ 2 + b ^ 2) :
    modInvMul a b m ^ 2 = -1 + ((modInvMul a b m ^ 2 + 1) / m) * m := by
  have h := Int.ediv_mul_cancel (dvd_sq_add_one_of_modEq hcop (modInvMul_modEq hm hcop) hsq); omega
/-- Defining identity `r_e² = -1 + s_e * e`. -/
theorem rE_sq : T.rE ^ 2 = -1 + T.sE * T.e := sq_eq_neg_one_add_ediv T.e_pos T.isCoprime_ef.symm
  ⟨3 * T.g * T.f - T.e, by linear_combination T.markoff_eq⟩
/-- Defining identity `r_g² = -1 + s_g * g`. -/
theorem rG_sq : T.rG ^ 2 = -1 + T.sG * T.g := sq_eq_neg_one_add_ediv T.g_pos T.isCoprime_eg
  ⟨3 * T.e * T.f - T.g, by linear_combination T.markoff_eq⟩
/-- Defining identity `r_f² = -1 + s_f * f`. -/
theorem rF_sq : T.rF ^ 2 = -1 + T.sF * T.f := sq_eq_neg_one_add_ediv T.f_pos T.isCoprime_gf
  ⟨3 * T.e * T.g - T.f, by linear_combination T.markoff_eq⟩
/-- Coprimality of `r_e` and `e`. -/
theorem isCoprime_rE_e : IsCoprime T.rE T.e := ⟨-T.rE, T.sE, by linear_combination -T.rE_sq⟩
/-- Coprimality of `r_g` and `g`. -/
theorem isCoprime_rG_g : IsCoprime T.rG T.g := ⟨-T.rG, T.sG, by linear_combination -T.rG_sq⟩
/-- Coprimality of `r_f` and `f`. -/
theorem isCoprime_rF_f : IsCoprime T.rF T.f := ⟨-T.rF, T.sF, by linear_combination -T.rF_sq⟩
private lemma cofactor_aux {x y z rx ry : ℤ} (hxy : IsCoprime x y) (hxz : IsCoprime x z)
    (hm : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) (hmx : x ∣ y - z * rx) (hmy : y ∣ z - x * ry)
    (hlo : -(x * y) < x * ry - y * rx - z) (hhi : x * ry - y * rx - z < x * y) :
    x * ry - y * rx = z := by
  have h1 : x ∣ x * ry - y * rx - z := hxz.dvd_of_dvd_mul_left <|
    (show z * (x * ry - y * rx - z) = z * x * ry + y * (y - z * rx) - (y ^ 2 + z ^ 2) by ring) ▸
      dvd_sub (dvd_add ⟨z * ry, by ring⟩ (dvd_mul_of_dvd_right hmx _))
        ⟨3 * y * z - x, by linear_combination hm⟩
  have h2 : y ∣ x * ry - y * rx - z := by
    rw [show x * ry - y * rx - z = -(z - x * ry) - y * rx by ring]
    exact dvd_sub (dvd_neg.mpr hmy) ⟨rx, rfl⟩
  have hz0 := eq_zero_of_dvd_of_dvd_of_lt hxy h1 h2 hlo hhi; omega
/-- Second cofactor equation `e * r_g - g * r_e = f`. -/
theorem cofactor_e_rG_sub_g_rE : T.e * T.rG - T.g * T.rE = T.f :=
  cofactor_aux T.isCoprime_eg T.isCoprime_ef T.markoff_eq
    (Int.modEq_iff_dvd.mp (modInvMul_modEq T.e_pos T.isCoprime_ef.symm))
    (Int.modEq_iff_dvd.mp (modInvMul_modEq T.g_pos T.isCoprime_eg))
    (by have := T.rE_lt
        nlinarith [show T.rE + 1 ≤ T.e by omega, T.rG_nonneg, T.f_lt_g, T.e_pos, T.g_pos])
    (by nlinarith [T.rE_nonneg, T.rG_lt, T.e_pos, T.f_pos, T.g_pos])
/-- First cofactor equation `g * r_f - f * r_g = e`. -/
theorem cofactor_g_rF_sub_f_rG : T.g * T.rF - T.f * T.rG = T.e :=
  cofactor_aux T.isCoprime_gf T.isCoprime_eg.symm (by linear_combination T.markoff_eq)
    (Int.modEq_iff_dvd.mp (modInvMul_modEq T.g_pos T.isCoprime_eg))
    (Int.modEq_iff_dvd.mp (modInvMul_modEq T.f_pos T.isCoprime_gf))
    (by have := T.rG_lt; nlinarith [show T.rG + 1 ≤ T.g by omega,
        show 1 ≤ T.rF from T.rF_pos, T.e_lt_g, T.f_pos, T.g_pos])
    (by nlinarith [T.rF_lt, T.rG_nonneg, T.e_pos, T.f_pos, T.g_pos])
/-- Third cofactor equation `e * r_f - f * r_e = 3ef - g`. -/
theorem cofactor_e_rF_sub_f_rE : T.e * T.rF - T.f * T.rE = T.parentG :=
  mul_left_cancel₀ T.g_pos.ne' (by linear_combination T.e * T.cofactor_g_rF_sub_f_rG +
    T.f * T.cofactor_e_rG_sub_g_rE - T.g_mul_parentG)
/-- Left mutation transformation formulas for Frobenius weights. -/
theorem leftMut_weights :
    T.leftMut.rE = T.rE ∧ T.leftMut.rF = T.rG ∧ T.leftMut.rG = 3 * T.e * T.rG - T.rF := by
  have hc1 := T.cofactor_g_rF_sub_f_rG; have hc2 := T.cofactor_e_rG_sub_g_rE
  have hc3 := T.cofactor_e_rF_sub_f_rE; rw [parentG_def] at hc3
  refine ⟨(eq_modInvMul_of_modEq T.leftMut.e_pos T.leftMut.isCoprime_ef.symm T.rE_nonneg T.rE_lt <|
      Int.modEq_iff_dvd.mpr ⟨3 * T.g - T.rG, by
        simp only [leftMut_e, leftMut_f, leftMut_g]; linear_combination hc2⟩).symm,
    (eq_modInvMul_of_modEq T.leftMut.f_pos T.leftMut.isCoprime_gf T.rG_nonneg T.rG_lt <|
      Int.modEq_iff_dvd.mpr ⟨T.rF - 3 * T.e * T.rG, by
        simp only [leftMut_e, leftMut_f, leftMut_g]; linear_combination -hc1⟩).symm, ?_⟩
  have hid : T.e * (3 * T.e * T.rG - T.rF) - T.leftMut.g * T.rE = T.g := by
    simp only [leftMut_g]; linear_combination 3 * T.e * hc2 - hc3
  have hle := le_mul_of_one_le_right T.leftMut.g_pos.le (by have := T.rE_lt; omega : 1 ≤ T.e - T.rE)
  have h0 : 0 ≤ 3 * T.e * T.rG - T.rF := (pos_of_mul_pos_right
    (by nlinarith [T.leftMut.g_pos, T.rE_nonneg, T.g_pos, hid]) T.e_pos.le).le
  have hlt := lt_of_mul_lt_mul_left (by linarith [hid, hle, show T.g < T.leftMut.g from
    T.leftMut.f_lt_g] : T.e * (3 * T.e * T.rG - T.rF) < T.e * T.leftMut.g) T.e_pos.le
  exact (eq_modInvMul_of_modEq T.leftMut.g_pos T.leftMut.isCoprime_eg h0 hlt <|
    Int.modEq_iff_dvd.mpr ⟨-T.rE, by simp only [leftMut_e, leftMut_f]
                                     linear_combination -hid⟩).symm
/-- Right mutation transformation formulas for Frobenius weights. -/
theorem rightMut_weights :
    T.rightMut.rF = T.rF ∧ T.rightMut.rE = T.rG ∧ T.rightMut.rG = 3 * T.f * T.rG - T.rE := by
  have hc1 := T.cofactor_g_rF_sub_f_rG; have hc2 := T.cofactor_e_rG_sub_g_rE
  have hc3 := T.cofactor_e_rF_sub_f_rE; rw [parentG_def] at hc3
  refine ⟨(eq_modInvMul_of_modEq T.rightMut.f_pos T.rightMut.isCoprime_gf T.rF_nonneg T.rF_lt <|
      Int.modEq_iff_dvd.mpr ⟨3 * T.e + T.rE - 3 * T.g * T.rF, by
        simp only [rightMut_e, rightMut_f, rightMut_g]; linear_combination hc3⟩).symm,
    (eq_modInvMul_of_modEq T.rightMut.e_pos T.rightMut.isCoprime_ef.symm T.rG_nonneg T.rG_lt <|
      Int.modEq_iff_dvd.mpr ⟨3 * T.f - T.rF, by
        simp only [rightMut_e, rightMut_f, rightMut_g]; linear_combination hc1⟩).symm, ?_⟩
  have hid : T.f * (3 * T.f * T.rG - T.rE) - T.rightMut.g * T.rF = -T.g := by
    simp only [rightMut_g]; linear_combination -3 * T.f * hc1 + hc3
  have h0 : 0 ≤ 3 * T.f * T.rG - T.rE := (pos_of_mul_pos_right
    (by nlinarith [T.rF_pos, T.g_pos, show T.g < T.rightMut.g from T.rightMut.e_lt_g])
    T.f_pos.le).le
  have hlt := lt_of_mul_lt_mul_left (by nlinarith [T.rF_lt, T.rightMut.g_pos, T.g_pos, hid] :
    T.f * (3 * T.f * T.rG - T.rE) < T.f * T.rightMut.g) T.f_pos.le
  refine (eq_modInvMul_of_modEq T.rightMut.g_pos T.rightMut.isCoprime_eg h0 hlt ?_).symm
  rw [Int.modEq_iff_dvd]; refine T.rightMut.isCoprime_gf.dvd_of_dvd_mul_left ?_
  rw [rightMut_e, rightMut_f, show T.f * (T.f - T.g * (3 * T.f * T.rG - T.rE)) =
      (T.g ^ 2 + T.f ^ 2) - T.g * (T.f * (3 * T.f * T.rG - T.rE) + T.g) by ring]
  exact dvd_sub ⟨T.e, by simp only [rightMut_g]; linear_combination T.markoff_eq⟩
    (dvd_mul_of_dvd_right ⟨T.rF, by linear_combination hid⟩ _)
private lemma mut_sG_aux {x y z ry rz sy sz x' sx' : ℤ}
    (hy : 0 < y) (hz : 0 < z) (hx' : 0 < x') (hx'd : x' = 3 * x * y - z)
    (hm : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) (hc : (y * rz - z * ry) ^ 2 = x ^ 2)
    (h1 : ry ^ 2 = -1 + sy * y) (h2 : rz ^ 2 = -1 + sz * z)
    (h3 : (3 * x * ry - rz) ^ 2 = -1 + sx' * x') : sx' = 3 * x * sy - sz := by
  have hmul : y * z * (-3 * x - 2 * ry * rz + y * sz + z * sy) = 0 := by
    linear_combination -y ^ 2 * h2 - z ^ 2 * h1 + hc + hm
  have h0 : -3 * x - 2 * ry * rz + y * sz + z * sy = 0 := by nlinarith [mul_pos hy hz]
  exact mul_left_cancel₀ hx'.ne' (by
    rw [hx'd] at h3 ⊢; linear_combination -h3 + 9 * x ^ 2 * h1 + h2 + 3 * x * h0)
/-- Left mutation recurrence `s_F = 3 e s_g - s_f` for Frobenius coweights. -/
theorem leftMut_sG : T.leftMut.sG = 3 * T.e * T.sG - T.sF := by
  have h3 := T.leftMut.rG_sq; rw [T.leftMut_weights.2.2] at h3
  exact mut_sG_aux T.g_pos T.f_pos T.leftMut.g_pos rfl T.markoff_eq
    (by rw [T.cofactor_g_rF_sub_f_rG]) T.rG_sq T.rF_sq h3
/-- Right mutation recurrence `s_E = 3 f s_g - s_e` for Frobenius coweights. -/
theorem rightMut_sG : T.rightMut.sG = 3 * T.f * T.sG - T.sE := by
  have h3 := T.rightMut.rG_sq; rw [T.rightMut_weights.2.2] at h3
  exact mut_sG_aux T.g_pos T.e_pos T.rightMut.g_pos (by simp [rightMut_g]; ring)
    (by linear_combination T.markoff_eq)
    (by have := T.cofactor_e_rG_sub_g_rE; rw [show T.g * T.rE - T.e * T.rG = -T.f by omega]; ring)
    T.rG_sq T.rE_sq h3
@[simp] theorem leftMut_sE : T.leftMut.sE = T.sE := by simp [sE, T.leftMut_weights.1]
@[simp] theorem leftMut_sF : T.leftMut.sF = T.sG := by simp [sF, sG, T.leftMut_weights.2.1]
@[simp] theorem rightMut_sF : T.rightMut.sF = T.sF := by simp [sF, T.rightMut_weights.1]
@[simp] theorem rightMut_sE : T.rightMut.sE = T.sG := by simp [sE, sG, T.rightMut_weights.2.1]
/-- Strict slope monotonicity `r_e / e < r_g / g < r_f / f`. -/
theorem slopes_lt :
    (T.rE : ℚ) / T.e < (T.rG : ℚ) / T.g ∧ (T.rG : ℚ) / T.g < (T.rF : ℚ) / T.f := by
  have he : (0 : ℚ) < T.e := by exact_mod_cast T.e_pos
  have hg : (0 : ℚ) < T.g := by exact_mod_cast T.g_pos
  have hf : (0 : ℚ) < T.f := by exact_mod_cast T.f_pos
  have h1 : (T.e : ℚ) * T.rG - T.g * T.rE = T.f := by exact_mod_cast T.cofactor_e_rG_sub_g_rE
  have h2 : (T.g : ℚ) * T.rF - T.f * T.rG = T.e := by exact_mod_cast T.cofactor_g_rF_sub_f_rG
  exact ⟨(div_lt_div_iff₀ he hg).mpr (by linarith), (div_lt_div_iff₀ hg hf).mpr (by linarith)⟩
end
end RegularMarkoffTriple
/-! ### 2. Weight half-bounds and slope ordering across the Markoff tree -/
private lemma rootTriple_weights :
    RegularMarkoffTriple.rootTriple.rE = 0 ∧ RegularMarkoffTriple.rootTriple.rG = 2 ∧
    RegularMarkoffTriple.rootTriple.rF = 1 ∧ RegularMarkoffTriple.rootTriple.sE = 1 ∧
    RegularMarkoffTriple.rootTriple.sG = 1 ∧ RegularMarkoffTriple.rootTriple.sF = 1 := by
  have hrE := RegularMarkoffTriple.rE_of_e_eq_one (T := RegularMarkoffTriple.rootTriple) rfl
  have hrG : RegularMarkoffTriple.rootTriple.rG = 2 := (eq_modInvMul_of_modEq (a := 1) (b := 2)
    (m := 5) (r := 2) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hrF : RegularMarkoffTriple.rootTriple.rF = 1 := (eq_modInvMul_of_modEq (a := 5) (b := 1)
    (m := 2) (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  exact ⟨hrE, hrG, hrF, by dsimp [RegularMarkoffTriple.sE]; rw [hrE]; rfl,
    by dsimp [RegularMarkoffTriple.sG]; rw [hrG]; rfl,
    by dsimp [RegularMarkoffTriple.sF]; rw [hrF]; rfl⟩
private lemma tree_weight_bounds (p : TreePath) :
    let T := markoffAt p
    T.rE < T.e - T.rE ∧ T.rG < T.g - T.rG ∧ (2 < T.f → T.rF < T.f - T.rF) ∧
    (T.e = 1 ∨ T.e < 3 * T.rE) ∧ T.g < 3 * T.rG ∧ T.f < 3 * T.rF := by
  induction p using List.reverseRecOn with
  | nil => obtain ⟨h1, h2, h3, -⟩ := rootTriple_weights; dsimp only; rw [markoffAt_nil, h1, h2, h3]
           decide
  | append_singleton p d ih =>
    dsimp only at ih ⊢; rcases ih with ⟨ih1, ih2, ih3, il1, il2, il3⟩; set T := markoffAt p
    cases d
    · rw [markoffAt_snoc_L]; have hw := T.leftMut_weights
      have hc1 := T.leftMut.cofactor_g_rF_sub_f_rG; have hc2 := T.leftMut.cofactor_e_rG_sub_g_rE
      simp only [hw.1, hw.2.1, RegularMarkoffTriple.leftMut_e,
        RegularMarkoffTriple.leftMut_f] at hc1 hc2
      have hhalf : T.leftMut.rG < T.leftMut.g - T.leftMut.rG := by
        have := lt_of_mul_lt_mul_left (by nlinarith [T.e_pos, T.leftMut.g_pos] :
          T.g * (2 * T.leftMut.rG) < T.g * T.leftMut.g) T.g_pos.le; omega
      have hthird : T.leftMut.g < 3 * T.leftMut.rG := by
        rcases eq_or_ne T.e 1 with he1 | hene
        · rw [he1, T.rE_of_e_eq_one he1] at hc2
          have := T.f_pos; simp only [RegularMarkoffTriple.leftMut_g, he1, mul_one] at hc2 ⊢; omega
        · have := il1.resolve_left hene; exact lt_of_mul_lt_mul_left
            (by nlinarith [T.leftMut.g_pos, T.g_pos] : T.e * T.leftMut.g < T.e * (3 * T.leftMut.rG))
            T.e_pos.le
      exact ⟨by simpa [T, hw.1] using ih1, hhalf, fun _ ↦ by simpa [T, hw.2.1] using ih2,
        by simpa [T, hw.1] using il1, hthird, by simpa [T, hw.2.1] using il2⟩
    · rw [markoffAt_snoc_R]; have hw := T.rightMut_weights
      have hc1 := T.rightMut.cofactor_g_rF_sub_f_rG; have hc2 := T.rightMut.cofactor_e_rG_sub_g_rE
      simp only [hw.1, hw.2.1, RegularMarkoffTriple.rightMut_e,
        RegularMarkoffTriple.rightMut_f] at hc1 hc2
      have hrf : 2 * T.rF ≤ T.f := by
        rcases eq_or_lt_of_le T.two_le_f with hf2 | hf2 <;>
          [(have := T.rF_lt; omega); (have := ih3 hf2; omega)]
      have hhalf : T.rightMut.rG < T.rightMut.g - T.rightMut.rG := by
        have := lt_of_mul_lt_mul_left (by nlinarith [T.rightMut.g_pos, T.g_pos] :
          T.f * (2 * T.rightMut.rG) < T.f * T.rightMut.g) T.f_pos.le; omega
      have hthird := lt_of_mul_lt_mul_left (by nlinarith [T.rightMut.g_pos, T.f_pos] :
        T.g * T.rightMut.g < T.g * (3 * T.rightMut.rG)) T.g_pos.le
      exact ⟨by simpa [T, hw.2.1] using ih2, hhalf, fun hf2 ↦ by simpa [T, hw.1] using ih3 hf2,
        Or.inr (by simpa [T, hw.2.1] using il2), hthird, by simpa [T, hw.1] using il3⟩
/-- Half-bounds and `1/3` lower bounds on Frobenius weights `r_e, r_g, r_f`. -/
theorem RegularMarkoffTriple.weight_bounds (T : RegularMarkoffTriple) :
    T.rE < T.e - T.rE ∧ T.rG < T.g - T.rG ∧ (2 < T.f → T.rF < T.f - T.rF) ∧
    (T.e = 1 ∨ T.e < 3 * T.rE) ∧ T.g < 3 * T.rG ∧ T.f < 3 * T.rF := by
  obtain ⟨p, rfl⟩ := T.mem_range_markoffAt; exact tree_weight_bounds p
/-- Slope interval containment for any subtree rooted at `u`. -/
theorem slope_interval_of_prefix (u v : TreePath) :
    let U := markoffAt u; let T := markoffAt (u ++ v)
    (U.rE : ℚ) / U.e ≤ (T.rE : ℚ) / T.e ∧ (T.rE : ℚ) / T.e < (T.rG : ℚ) / T.g ∧
    (T.rG : ℚ) / T.g < (T.rF : ℚ) / T.f ∧ (T.rF : ℚ) / T.f ≤ (U.rF : ℚ) / U.f := by
  induction v generalizing u with
  | nil => have hs := (markoffAt u).slopes_lt; dsimp only; rw [List.append_nil]
           exact ⟨le_rfl, hs.1, hs.2, le_rfl⟩
  | cons d v ih =>
    dsimp only; rw [show u ++ d :: v = (u ++ [d]) ++ v by simp]
    have hs := (markoffAt u).slopes_lt; rcases ih (u ++ [d]) with ⟨h1, h2, h3, h4⟩
    cases d
    · have hw := (markoffAt u).leftMut_weights; simp only [markoffAt_snoc_L,
        RegularMarkoffTriple.leftMut_e, RegularMarkoffTriple.leftMut_f, hw.1, hw.2.1] at h1 h4
      exact ⟨h1, h2, h3, h4.trans hs.2.le⟩
    · have hw := (markoffAt u).rightMut_weights; simp only [markoffAt_snoc_R,
        RegularMarkoffTriple.rightMut_e, RegularMarkoffTriple.rightMut_f, hw.1, hw.2.1] at h1 h4
      exact ⟨hs.1.le.trans h1, h2, h3, h4⟩
private lemma slope_strictMono_lex_aux (u p q : TreePath) (hlen : p.length = q.length)
    (hlex : List.Lex (· < ·) p q) : ((markoffAt (u ++ p)).rG : ℚ) / (markoffAt (u ++ p)).g <
      ((markoffAt (u ++ q)).rG : ℚ) / (markoffAt (u ++ q)).g := by
  induction p generalizing u q with
  | nil => cases q <;> [cases hlex; simp at hlen]
  | cons a p ih => cases q with
    | nil => simp at hlen
    | cons b q => cases hlex with
      | rel hab =>
        obtain ⟨rfl, rfl⟩ := (TreeDir.lt_iff a b).mp hab
        have hL := slope_interval_of_prefix (u ++ [.L]) p
        have hR := slope_interval_of_prefix (u ++ [.R]) q
        have hwL := (markoffAt u).leftMut_weights; have hwR := (markoffAt u).rightMut_weights
        simp only [List.append_assoc, List.singleton_append] at hL hR
        rw [markoffAt_snoc_L, RegularMarkoffTriple.leftMut_f, hwL.2.1] at hL
        rw [markoffAt_snoc_R, RegularMarkoffTriple.rightMut_e, hwR.2.1] at hR
        exact hL.2.2.1.trans (hL.2.2.2.trans_lt (hR.1.trans_lt hR.2.1))
      | cons h => rw [show u ++ a :: p = (u ++ [a]) ++ p by simp,
                    show u ++ a :: q = (u ++ [a]) ++ q by simp]
                  exact ih (u ++ [a]) q (by simpa using hlen) h
/-- Strict monotonicity of `r_g / g` in `(0, 1/2)` across level `n` in lexicographic order. -/
theorem slope_strictMono_lex {p q : TreePath} (hlen : p.length = q.length)
    (hlex : List.Lex (· < ·) p q) :
    0 < ((markoffAt p).rG : ℚ) / (markoffAt p).g ∧
    ((markoffAt p).rG : ℚ) / (markoffAt p).g < ((markoffAt q).rG : ℚ) / (markoffAt q).g ∧
    ((markoffAt q).rG : ℚ) / (markoffAt q).g < 1 / 2 := by
  have hq := (markoffAt q).weight_bounds
  exact ⟨div_pos (by exact_mod_cast (markoffAt p).rG_pos) (by exact_mod_cast (markoffAt p).g_pos),
    by simpa using slope_strictMono_lex_aux [] p q hlen hlex,
    (div_lt_div_iff₀ (by exact_mod_cast (markoffAt q).g_pos) (by norm_num)).mpr
      (by exact_mod_cast (by have := hq.2.1; omega : (markoffAt q).rG * 2 < 1 * (markoffAt q).g))⟩
private lemma modInvMul_swap_of_dvd_sq_add_sq {a b m : ℤ} (hm : 1 < m)
    (ha : IsCoprime a m) (hb : IsCoprime b m) (hsq : m ∣ a ^ 2 + b ^ 2) :
    modInvMul b a m = m - modInvMul a b m := by
  let r := modInvMul a b m; have hr_pos : 0 < r := RegularMarkoffTriple.modInvMul_pos_of_lt hm ha hb
  have hr_lt : r < m := modInvMul_lt (by omega)
  have hd1 : m ∣ a * r - b :=
    dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp (modInvMul_modEq (by omega) ha))
  have hdvd : m ∣ a * (b * (m - r) - a) :=
    (show a * (b * (m - r) - a) = a * b * m - b * (a * r - b) - (a ^ 2 + b ^ 2) by ring) ▸
      dvd_sub (dvd_sub ⟨a * b, by ring⟩ (dvd_mul_of_dvd_right hd1 b)) hsq
  exact (eq_modInvMul_of_modEq (by omega) hb (by omega) (by omega) <| Int.modEq_iff_dvd.mpr
    (by rw [show a - b * (m - r) = -(b * (m - r) - a) by ring]
        exact dvd_neg.mpr (ha.symm.dvd_of_dvd_mul_left hdvd))).symm
/-- Left-mutation orientation characterization for ordered regular Markoff solutions
`2 < m₁ < m₂ < m₃`. -/
theorem left_mutation_tfae {m₁ m₂ m₃ : ℤ} (hm1 : 2 < m₁) (hm12 : m₁ < m₂) (hm23 : m₂ < m₃)
    (heq : m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 = 3 * m₁ * m₂ * m₃) :
    let r₁ := modInvMul m₂ m₃ m₁; let r₂ := modInvMul m₃ m₁ m₂; let r₃ := modInvMul m₁ m₂ m₃
    List.TFAE [∃ p : TreePath, (markoffAt (p ++ [.L])).e = m₁ ∧
        (markoffAt (p ++ [.L])).g = m₃ ∧ (markoffAt (p ++ [.L])).f = m₂,
      r₁ < m₁ - r₁, r₂ < m₂ - r₂, r₃ < m₃ - r₃] := by
  intro r₁ r₂ r₃; have hmem : (∃ p : TreePath, (markoffAt (p ++ [.L])).e = m₁ ∧
      (markoffAt (p ++ [.L])).g = m₃ ∧ (markoffAt (p ++ [.L])).f = m₂) ↔
      InMarkoffTree m₁ m₃ m₂ := by
    refine ⟨fun ⟨p, h1, h2, h3⟩ ↦ by have hin := (markoffAt (p ++ [.L])).in_tree; rwa [h1, h2, h3]
      at hin, fun ht ↦ ?_⟩
    obtain ⟨p, hp⟩ := (RegularMarkoffTriple.ofInMarkoffTree ht).mem_range_markoffAt
    cases p using List.reverseRecOn with
    | nil => have h1 : (markoffAt []).e = 1 := rfl; rw [hp] at h1; dsimp at h1; omega
    | append_singleton q d => cases d <;>
        [exact ⟨q, congrArg RegularMarkoffTriple.e hp, congrArg RegularMarkoffTriple.g hp,
          congrArg RegularMarkoffTriple.f hp⟩;
         (have hfe := markoffAt_snoc_R_f_lt_e q; rw [hp] at hfe; dsimp at hfe; omega)]
  rcases inMarkoffTree_or_swap (by omega : 0 < m₁) (by omega : 0 < m₂) (hm12.trans hm23) hm23
      (by omega : 2 < m₃) (by linear_combination heq) with ht | ht
  · let T : RegularMarkoffTriple := ⟨m₁, m₃, m₂, by omega, by omega, hm12.trans hm23, hm23,
      by omega, by linear_combination heq, ht⟩
    have hb := T.weight_bounds; have c1 := hmem.mpr ht; have c3 := hb.2.2.1 (by dsimp [T]; omega)
    tfae_have 1 ↔ 2 := ⟨fun _ ↦ hb.1, fun _ ↦ c1⟩
    tfae_have 1 ↔ 3 := ⟨fun _ ↦ c3, fun _ ↦ c1⟩
    tfae_have 1 ↔ 4 := ⟨fun _ ↦ hb.2.1, fun _ ↦ c1⟩
    tfae_finish
  · let T₂ : RegularMarkoffTriple := ⟨m₂, m₃, m₁, by omega, by omega, hm23, hm12.trans hm23,
      by omega, by linear_combination heq, ht⟩
    have hT₂ : T₂.rE = m₂ - r₂ ∧ T₂.rG = m₃ - r₃ ∧ T₂.rF = m₁ - r₁ :=
      ⟨modInvMul_swap_of_dvd_sq_add_sq (by dsimp [T₂]; omega) T₂.isCoprime_eg.symm
        T₂.isCoprime_ef.symm ⟨3 * m₁ * m₃ - m₂, by dsimp [T₂]; linear_combination heq⟩,
       modInvMul_swap_of_dvd_sq_add_sq (by dsimp [T₂]; omega) T₂.isCoprime_gf.symm T₂.isCoprime_eg
        ⟨3 * m₁ * m₂ - m₃, by dsimp [T₂]; linear_combination heq⟩,
       modInvMul_swap_of_dvd_sq_add_sq (by dsimp [T₂]; omega) T₂.isCoprime_ef T₂.isCoprime_gf
        ⟨3 * m₂ * m₃ - m₁, by dsimp [T₂]; linear_combination heq⟩⟩
    have hb := T₂.weight_bounds; rw [hT₂.1, hT₂.2.1, hT₂.2.2] at hb; dsimp [T₂] at hb
    have nc1 := fun h ↦ T₂.not_inMarkoffTree_swap (hmem.mp h); have hh1 := hb.2.2.1 hm1
    tfae_have 1 ↔ 2 := iff_of_false nc1 (by omega)
    tfae_have 1 ↔ 3 := iff_of_false nc1 (by omega)
    tfae_have 1 ↔ 4 := iff_of_false nc1 (by omega)
    tfae_finish

/-! ### 3. Bi-infinite Fibonacci/Pell sequences and outer branch weights -/
/-- Forward two-step recurrence `x_{n+2} = c x_{n+1} + x_n` on `ℕ`. -/
@[expose] def recNat (c a₀ a₁ : ℤ) : ℕ → ℤ
  | 0 => a₀ | 1 => a₁ | n + 2 => c * recNat c a₀ a₁ (n + 1) + recNat c a₀ a₁ n
/-- Bi-infinite linear recurrence `x_{k+2} = c x_{k+1} + x_k` on `ℤ` from `a₀, a₁`. -/
@[expose] def recSeq (c a₀ a₁ : ℤ) : ℤ → ℤ
  | Int.ofNat n => recNat c a₀ a₁ n | Int.negSucc n => recNat (-c) a₀ (a₁ - c * a₀) (n + 1)
@[simp] theorem recSeq_zero (c a₀ a₁ : ℤ) : recSeq c a₀ a₁ 0 = a₀ := rfl
@[simp] theorem recSeq_one (c a₀ a₁ : ℤ) : recSeq c a₀ a₁ 1 = a₁ := rfl
/-- Two-step recurrence `recSeq c a₀ a₁ (k + 2) = c * recSeq c a₀ a₁ (k + 1) + recSeq c a₀ a₁ k`. -/
theorem recSeq_add_two (c a₀ a₁ k : ℤ) :
    recSeq c a₀ a₁ (k + 2) = c * recSeq c a₀ a₁ (k + 1) + recSeq c a₀ a₁ k := by
  rcases k with n | (_ | _ | n)
  · rfl
  · change a₁ = c * a₀ + (a₁ - c * a₀); ring
  · change a₀ = c * (a₁ - c * a₀) + (-c * (a₁ - c * a₀) + a₀); ring
  · rw [show Int.negSucc (n + 2) + 2 = Int.negSucc n by omega,
        show Int.negSucc (n + 2) + 1 = Int.negSucc (n + 1) by omega]; dsimp [recSeq, recNat]; ring
private lemma eq_recSeq_of_rec {c : ℤ} {f : ℤ → ℤ}
    (hrec : ∀ k, f (k + 2) = c * f (k + 1) + f k) (k : ℤ) : f k = recSeq c (f 0) (f 1) k := by
  have hpair : ∀ m : ℤ, f m = recSeq c (f 0) (f 1) m ∧
      f (m + 1) = recSeq c (f 0) (f 1) (m + 1) := fun m ↦ by
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih => exact ⟨ih.2, by rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega,
        hrec, recSeq_add_two, ih.1, ih.2]⟩
    | pred n ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have hf := hrec (-(n : ℤ) - 1); have hr := recSeq_add_two c (f 0) (f 1) (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 2 = -(n : ℤ) + 1 by omega,
          show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hf hr
      linarith [ih.2, show c * f (-↑n) = c * recSeq c (f 0) (f 1) (-↑n) by rw [ih.1]]
  exact (hpair k).1
/-- Two bi-infinite sequences with `x_{k+2} = c x_{k+1} + x_k` and equal `x₀, x₁` coincide. -/
theorem eq_of_two_step_rec {c : ℤ} {f g : ℤ → ℤ}
    (hf : ∀ k, f (k + 2) = c * f (k + 1) + f k) (hg : ∀ k, g (k + 2) = c * g (k + 1) + g k)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (k : ℤ) : f k = g k :=
  (eq_recSeq_of_rec hf k).trans (by rw [h0, h1, ← eq_recSeq_of_rec hg k])
/-- Bi-infinite Fibonacci sequence `F_k` on `ℤ`. -/
@[expose] def fibInt (k : ℤ) : ℤ := recSeq 1 0 1 k
/-- Bi-infinite Lucas sequence `L_k` on `ℤ` (`L₀ = 2, L₁ = 1`). -/
@[expose] def lucasInt (k : ℤ) : ℤ := recSeq 1 2 1 k
/-- Bi-infinite Pell sequence `P_k` on `ℤ`. -/
@[expose] def pellInt (k : ℤ) : ℤ := recSeq 2 0 1 k
/-- Companion sequence `Q_k` (`Q₀ = 1, Q₁ = 4, Q_{k+2} = 2 Q_{k+1} + Q_k`). -/
@[expose] def pellQ (k : ℤ) : ℤ := recSeq 2 1 4 k
/-- Companion sequence `R_k` (`R₀ = 0, R₁ = 2, R_{k+2} = 2 R_{k+1} + R_k`). -/
@[expose] def pellR (k : ℤ) : ℤ := recSeq 2 0 2 k
/-- Companion NSW/Pell-Lucas half-sequence `S_k` (`S₀ = 1, S₁ = 1, S_{k+2} = 2 S_{k+1} + S_k`). -/
@[expose] def pellS (k : ℤ) : ℤ := recSeq 2 1 1 k
/-- Two-step Fibonacci recurrence on `ℤ`. -/
theorem fibInt_add_two (k : ℤ) : fibInt (k + 2) = fibInt (k + 1) + fibInt k := by
  simpa [fibInt] using recSeq_add_two 1 0 1 k
/-- Two-step Lucas recurrence on `ℤ`. -/
theorem lucasInt_add_two (k : ℤ) : lucasInt (k + 2) = lucasInt (k + 1) + lucasInt k := by
  simpa [lucasInt] using recSeq_add_two 1 2 1 k
/-- Two-step Pell recurrence on `ℤ`. -/
theorem pellInt_add_two (k : ℤ) : pellInt (k + 2) = 2 * pellInt (k + 1) + pellInt k :=
  recSeq_add_two 2 0 1 k
/-- Two-step `Q_k` recurrence on `ℤ`. -/
theorem pellQ_add_two (k : ℤ) : pellQ (k + 2) = 2 * pellQ (k + 1) + pellQ k :=
  recSeq_add_two 2 1 4 k
/-- Two-step `R_k` recurrence on `ℤ`. -/
theorem pellR_add_two (k : ℤ) : pellR (k + 2) = 2 * pellR (k + 1) + pellR k :=
  recSeq_add_two 2 0 2 k
/-- Two-step `S_k` recurrence on `ℤ`. -/
theorem pellS_add_two (k : ℤ) : pellS (k + 2) = 2 * pellS (k + 1) + pellS k :=
  recSeq_add_two 2 1 1 k
/-- `fibInt` agrees with `Nat.fib` on `ℕ`. -/
theorem fibInt_ofNat (n : ℕ) : fibInt n = Nat.fib n := by
  induction n using Nat.twoStepInduction with | zero => rfl | one => rfl | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, fibInt_add_two,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ih0, ih1, Nat.fib_add_two]
    push_cast; ring
/-- `pellInt` agrees with `pell` on `ℕ`. -/
theorem pellInt_ofNat (n : ℕ) : pellInt n = pell n := by
  induction n using Nat.twoStepInduction with | zero => rfl | one => rfl | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, pellInt_add_two,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ih0, ih1, pell_add_two]
    push_cast; ring
private lemma fibInt_neg1 : fibInt (-1) = 1 := rfl
private lemma pellInt_neg1 : pellInt (-1) = 1 := rfl
private lemma fib_step_31 (m : ℕ) :
    3 * (Nat.fib (2 * m + 3) : ℤ) - Nat.fib (2 * m + 1) = Nat.fib (2 * (m + 1) + 3) := by
  have h := fib_add_four (2 * m + 1); have := Nat.fib_mono (show 2 * m + 1 ≤ 2 * m + 3 by omega)
  rw [show 2 * m + 1 + 4 = 2 * (m + 1) + 3 by rfl, show 2 * m + 1 + 2 = 2 * m + 3 by rfl] at h
  omega
private lemma pell_step_61 (m : ℕ) :
    6 * (pell (2 * m + 2) : ℤ) - pell (2 * m) = pell (2 * (m + 1) + 2) ∧
    6 * (pell (2 * m + 3) : ℤ) - pell (2 * m + 1) = pell (2 * (m + 1) + 3) := by
  have h1 := pell_add_four (2 * m); have h2 := pell_add_four (2 * m + 1)
  have hp1 := pell_add_two (2 * m); have hp2 := pell_add_two (2 * m + 1)
  have hp3 := pell_add_two (2 * m + 2); rw [show 2 * m + 4 = 2 * (m + 1) + 2 by rfl] at h1
  rw [show 2 * m + 1 + 4 = 2 * (m + 1) + 3 by rfl, show 2 * m + 1 + 2 = 2 * m + 3 by rfl] at h2
  rw [show 2 * m + 1 + 2 = 2 * m + 3 by rfl, show 2 * m + 1 + 1 = 2 * m + 2 by rfl] at hp2
  rw [show 2 * m + 2 + 2 = 2 * m + 4 by rfl, show 2 * m + 2 + 1 = 2 * m + 3 by rfl] at hp3; omega
/-- Weights and coweights on the Fibonacci branch `L^n`. -/
theorem markoffAt_replicate_L_weights (n : ℕ) :
    let T := markoffAt (List.replicate n .L)
    T.rE = 0 ∧ T.rG = Nat.fib (2 * n + 3) ∧ T.rF = Nat.fib (2 * n + 1) ∧
    T.sE = 1 ∧ T.sG = Nat.fib (2 * n + 1) ∧ T.sF = fibInt (2 * (n : ℤ) - 1) := by
  induction n with
  | zero =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rootTriple_weights
    dsimp only; rw [List.replicate_zero, markoffAt_nil, h1, h2, h3, h4, h5, h6]
    exact ⟨rfl, by decide, by decide, rfl, by decide,
      by rw [show 2 * ((0 : ℕ) : ℤ) - 1 = -1 by ring, fibInt_neg1]⟩
  | succ n ih =>
    dsimp only at ih ⊢; rcases ih with ⟨irE, irG, irF, isE, isG, isF⟩
    let T := markoffAt (List.replicate n .L); have hw := T.leftMut_weights
    have hm := markoffAt_replicate_L n; rw [List.replicate_succ', markoffAt_snoc_L]
    have hsG' : T.leftMut.sG = Nat.fib (2 * (n + 1) + 1) := by
      rw [T.leftMut_sG, show T.e = 1 from hm.1, isG, isF, mul_one]
      cases n with | zero => norm_num [fibInt_neg1]; decide | succ k =>
        rw [show 2 * ((k + 1 : ℕ) : ℤ) - 1 = ↑(2 * k + 1) by push_cast; ring, fibInt_ofNat,
          show 2 * (k + 1) + 1 = 2 * k + 3 by rfl, show 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 3 by
          rfl]; exact fib_step_31 k
    exact ⟨by rw [hw.1, irE], by rw [hw.2.2, show T.e = 1 from hm.1, irG, irF]; exact fib_step_31 n,
      by rw [hw.2.1, irG]; rfl, by rw [T.leftMut_sE, isE], hsG',
      by rw [T.leftMut_sF, isG, show 2 * ((n + 1 : ℕ) : ℤ) - 1 = ↑(2 * n + 1) by
        push_cast; ring, fibInt_ofNat]⟩
/-- Weights and coweights on the Pell branch `R^n`. -/
theorem markoffAt_replicate_R_weights (n : ℕ) :
    let T := markoffAt (List.replicate n .R)
    T.rE = pell (2 * n) ∧ T.rG = pell (2 * n + 2) ∧ T.rF = 1 ∧
    T.sE = pellInt (2 * (n : ℤ) - 1) ∧ T.sG = pell (2 * n + 1) ∧ T.sF = 1 := by
  induction n with
  | zero =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rootTriple_weights
    dsimp only; rw [List.replicate_zero, markoffAt_nil, h1, h2, h3, h4, h5, h6]
    exact ⟨by decide, by decide, rfl,
      by rw [show 2 * ((0 : ℕ) : ℤ) - 1 = -1 by ring, pellInt_neg1], by decide, rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢; rcases ih with ⟨irE, irG, irF, isE, isG, isF⟩
    let T := markoffAt (List.replicate n .R); have hw := T.rightMut_weights
    have hm := markoffAt_replicate_R n; rw [List.replicate_succ', markoffAt_snoc_R]
    have hsG' : T.rightMut.sG = pell (2 * (n + 1) + 1) := by
      rw [T.rightMut_sG, show T.f = 2 from hm.2.2, isG, isE]
      cases n with | zero => norm_num [pellInt_neg1]; decide | succ k =>
        rw [show 2 * ((k + 1 : ℕ) : ℤ) - 1 = ↑(2 * k + 1) by push_cast; ring, pellInt_ofNat,
          show 2 * (k + 1) + 1 = 2 * k + 3 by rfl, show 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 3 by
          rfl]; simpa [mul_assoc] using (pell_step_61 k).2
    exact ⟨by rw [hw.2.1, irG]; rfl,
      by rw [hw.2.2, show T.f = 2 from hm.2.2, irG, irE]; exact (pell_step_61 n).1,
      by rw [hw.1, irF], by rw [T.rightMut_sE, isG, show 2 * ((n + 1 : ℕ) : ℤ) - 1 =
        ↑(2 * n + 1) by push_cast; ring, pellInt_ofNat], hsG', by rw [T.rightMut_sF, isF]⟩

/-! ### 4. Sharp bounds and growth recurrences -/
/-- Discriminant `Δ_x = 9x² - 4`. -/
noncomputable def delta1 (x : ℝ) : ℝ := 9 * x ^ 2 - 4
/-- Defining equation for `delta1`. -/
theorem delta1_def (x : ℝ) : delta1 x = 9 * x ^ 2 - 4 := by rfl
/-- Two-variable Markoff bound `Δ_{x,y} = (x √Δ_y + y √Δ_x) / 2`. -/
noncomputable def delta2 (x y : ℝ) : ℝ := (x * Real.sqrt (delta1 y) + y * Real.sqrt (delta1 x)) / 2
/-- Defining equation for `delta2`. -/
theorem delta2_def (x y : ℝ) :
    delta2 x y = (x * Real.sqrt (delta1 y) + y * Real.sqrt (delta1 x)) / 2 := by rfl
private lemma delta1_ge_five {x : ℝ} (hx : 1 ≤ x) : 5 ≤ delta1 x := by rw [delta1]; nlinarith
private lemma somewhat_sharp_bound_aux {e g f G : ℝ} (he1 : 1 ≤ e) (hf1 : 1 ≤ f)
    (hg5 : 5 ≤ g) (hG0 : 0 < G) (h5ef : 5 * e * f ≤ 2 * g)
    (hsum : g + G = 3 * e * f) (hprod : g * G = e ^ 2 + f ^ 2) :
    (delta2 e f - e * f / g < g ∧ g < delta2 e f ∧ delta2 e f < g + 1) ∧
    (delta2 e f - 2 / (3 * g) < delta2 e f - 2 / (9 * e * f) ∧
      delta2 e f - 2 / (9 * e * f) < g) ∧
    g + 2 * (e * f) / (g * Real.sqrt (delta1 e) * Real.sqrt (delta1 f)) < delta2 e f := by
  let A := Real.sqrt (delta1 e); let B := Real.sqrt (delta1 f); let D := delta2 e f
  have hA2 : A ^ 2 = 9 * e ^ 2 - 4 := Real.sq_sqrt (by linarith [delta1_ge_five he1])
  have hB2 : B ^ 2 = 9 * f ^ 2 - 4 := Real.sq_sqrt (by linarith [delta1_ge_five hf1])
  have hA_gt2 : 2 < A := by
    nlinarith [Real.sqrt_nonneg (delta1 e), hA2, show 1 ≤ e ^ 2 by nlinarith]
  have hB_gt2 : 2 < B := by
    nlinarith [Real.sqrt_nonneg (delta1 f), hB2, show 1 ≤ f ^ 2 by nlinarith]
  have hAB2 : (A * B) ^ 2 = 9 * (g - G) ^ 2 + 16 := by
    rw [mul_pow, hA2, hB2]; linear_combination 36 * hprod + 9 * (by rw [hsum]; ring :
      9 * e ^ 2 * f ^ 2 = (g + G) ^ 2)
  have hAB4 : 4 < A * B := by nlinarith only [hA_gt2, hB_gt2]
  have hAB_gt : 3 * (g - G) < A * B := by nlinarith only [hAB2, hAB4]
  have h4D2 : 4 * (D ^ 2 - g ^ 2) = 2 * e * f * (A * B - 3 * (g - G)) := by
    have hDdef : 2 * D = e * B + f * A := by simp [D, delta2, A, B]; ring
    linear_combination (2 * D + e * B + f * A) * hDdef + e ^ 2 * hB2 + f ^ 2 * hA2 +
      4 * hprod + (-6 * e * f - 4 * g) * hsum
  have hD_pos : 0 < D := by dsimp only [D, delta2]; positivity
  have hef0 : 0 < e * f := mul_pos (by linarith only [he1]) (by linarith only [hf1])
  have hgG : 0 < g - G := by linarith only [h5ef, hef0, hsum]
  have hg_lt_D : g < D := by nlinarith only [h4D2, hAB_gt, hef0, hD_pos, hg5]
  have hden_pos : 0 < A * B + 3 * (g - G) := by linarith only [hAB4, hgG]
  have hfac : (A * B - 3 * (g - G)) * (A * B + 3 * (g - G)) = 16 := by linear_combination hAB2
  have hD2_eq : D ^ 2 - g ^ 2 = 8 * e * f / (A * B + 3 * (g - G)) := by
    field_simp
    linear_combination (1 / 4 : ℝ) * (A * B + 3 * (g - G)) * h4D2 + (1 / 2 : ℝ) * e * f * hfac
  have hi1 : D - e * f / g < g := by
    have hlt1 : D ^ 2 - g ^ 2 < 2 * e * f := by
      rw [hD2_eq, div_lt_iff₀ hden_pos]
      nlinarith only [show 4 < A * B + 3 * (g - G) by linarith only [hAB4, hgG], hef0]
    have hsq : (g + e * f / g) ^ 2 = g ^ 2 + 2 * e * f + (e * f / g) ^ 2 := by field_simp; ring
    have hpos_efg : 0 < (e * f / g) ^ 2 := sq_pos_of_pos (div_pos hef0 (by linarith only [hg5]))
    have hd : D < g + e * f / g :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [hlt1, hsq, hpos_efg])
    linarith only [hd]
  have hlt1 : D < g + 1 := by
    have hef1 : e * f / g < 1 := (div_lt_one (by linarith only [hg5])).mpr
      (by linarith only [h5ef, hef0])
    linarith only [hi1, hef1]
  have hii1 : D - 2 / (3 * g) < D - 2 / (9 * e * f) := by
    linarith only [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by linarith only [hg5])
      (by linarith only [hsum, hG0] : 3 * g < 9 * e * f)]
  have hii2 : D - 2 / (9 * e * f) < g := by
    have hltA : D ^ 2 - g ^ 2 < 4 * e * f / (3 * (g - G)) := by
      rw [hD2_eq, div_lt_div_iff₀ hden_pos (by linarith only [hgG])]
      nlinarith only [show 6 * (g - G) < A * B + 3 * (g - G) by linarith only [hAB_gt], hef0]
    have hltB : 4 * e * f / (3 * (g - G)) < 4 * g / (9 * e * f) := by
      rw [div_lt_div_iff₀ (by linarith only [hgG]) (by positivity)]
      have h3ef : 3 * e ^ 2 * f ^ 2 < g * (g - G) := by nlinarith only [h5ef, he1, hf1, hG0, hsum,
        hprod, hg5]
      linarith only [show 4 * e * f * (9 * e * f) = 12 * (3 * e ^ 2 * f ^ 2) by ring,
        show 4 * g * (3 * (g - G)) = 12 * (g * (g - G)) by ring, h3ef]
    have hsq : (g + 2 / (9 * e * f)) ^ 2 =
        g ^ 2 + 4 * g / (9 * e * f) + (2 / (9 * e * f)) ^ 2 := by field_simp; ring
    have hd : D < g + 2 / (9 * e * f) := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by linarith only [hltA, hltB, hsq, (by positivity : 0 < (2 / (9 * e * f)) ^ 2)])
    linarith only [hd]
  have hiii : g + 2 * (e * f) / (g * A * B) < D := by
    have hA_lt : A < 3 * e := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [hA2])
    have hB_lt : B < 3 * f := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith only [hB2])
    have hDg_sq : e * f * (A * B) < (D + g) ^ 2 := by
      have h1 : A * B < 9 * e * f := by nlinarith only [hA_lt, hB_lt, hA_gt2, hB_gt2]
      have h3 : (3 * e * f) ^ 2 < (D + g) ^ 2 := by
        simpa [sq] using mul_self_lt_mul_self (by positivity)
          (by nlinarith only [h5ef, hg_lt_D, he1, hf1] : 3 * e * f < D + g)
      linarith only [h3, mul_lt_mul_of_pos_left h1 hef0,
        show e * f * (9 * e * f) = (3 * e * f) ^ 2 by ring]
    have hDg : 0 < D + g := by linarith only [hD_pos, hg5]
    have hnum_pos : 0 < 4 * g * (A * B) - (D + g) * (A * B + 3 * (g - G)) := by
      let X := A * B + 3 * (g - G)
      have hefx : X ^ 2 * (D ^ 2 - g ^ 2) - 8 * e * f * X = 0 := by
        linear_combination (1 / 4 : ℝ) * X ^ 2 * h4D2 + (1 / 2 : ℝ) * e * f * X * hfac
      have hid : (4 * g * (A * B) - (D + g) * X) * ((D + g) * X) =
          16 * ((D + g) ^ 2 - e * f * (A * B)) := by
        linear_combination (2 * g * (D + g)) * hfac - hefx - 4 * h4D2
      nlinarith only [hid, hDg_sq, mul_pos hDg hden_pos]
    have hDg_eq : D - g = 8 * e * f / ((D + g) * (A * B + 3 * (g - G))) := by
      rw [eq_div_iff (mul_ne_zero hDg.ne' hden_pos.ne'), show (D - g) * ((D + g) *
        (A * B + 3 * (g - G))) = (D ^ 2 - g ^ 2) * (A * B + 3 * (g - G)) by ring, hD2_eq,
        div_mul_cancel₀ _ hden_pos.ne']
    have hdiv : 2 * (e * f) / (g * (A * B)) < D - g := by
      rw [hDg_eq, div_lt_div_iff₀ (by positivity) (mul_pos hDg hden_pos)]
      nlinarith only [hnum_pos, hef0]
    rw [mul_assoc g A B]; linarith only [hdiv]
  exact ⟨⟨hi1, hg_lt_D, hlt1⟩, ⟨hii1, hii2⟩, hiii⟩
/-- Sharp bounds on `g` in terms of `Δ_{e,f}` for any unoriented regular Markoff triple. -/
theorem somewhat_sharp_bound_of_markoff {e g f : ℤ} (he : 0 < e) (hf : 0 < f) (heg : e < g)
    (hfg : f < g) (hg2 : 2 < g) (heq : e ^ 2 + g ^ 2 + f ^ 2 = 3 * e * g * f) :
    (delta2 e f - (e * f : ℝ) / g < g ∧ (g : ℝ) < delta2 e f ∧ Int.floor (delta2 e f) = g) ∧
    (delta2 e f - 2 / (3 * g) < delta2 e f - 2 / (9 * e * f) ∧
      delta2 e f - 2 / (9 * e * f) < g) ∧
    (g : ℝ) + 2 * (e * f : ℝ) /
      (g * Real.sqrt (delta1 e) * Real.sqrt (delta1 f)) < delta2 e f := by
  obtain ⟨hprod, hGpos, _⟩ := parentG_bounds_of_markoff he hf heg hfg hg2 heq
  have h := somewhat_sharp_bound_aux (e := e) (g := g) (f := f) (G := (3 * e * f - g : ℤ))
    (by exact_mod_cast he) (by exact_mod_cast hf)
    (by exact_mod_cast five_le_g_of_markoff he hf heg hfg hg2 heq) (by exact_mod_cast hGpos)
    (by exact_mod_cast five_mul_ef_le_two_g_of_markoff he hf heg hfg hg2 heq)
    (by exact_mod_cast (by ring : (g + (3 * e * f - g) : ℤ) = 3 * e * f)) (by exact_mod_cast hprod)
  exact ⟨⟨h.1.1, h.1.2.1, Int.floor_eq_iff.mpr ⟨h.1.2.1.le, by exact_mod_cast h.1.2.2⟩⟩,
    h.2.1, h.2.2⟩
/-- Sharp bounds on `g` in terms of `Δ_{e,f}` for every `RegularMarkoffTriple`. -/
theorem somewhat_sharp_bound (T : RegularMarkoffTriple) :
    (delta2 T.e T.f - (T.e * T.f : ℝ) / T.g < T.g ∧ (T.g : ℝ) < delta2 T.e T.f ∧
      Int.floor (delta2 T.e T.f) = T.g) ∧
    (delta2 T.e T.f - 2 / (3 * T.g) < delta2 T.e T.f - 2 / (9 * T.e * T.f) ∧
      delta2 T.e T.f - 2 / (9 * T.e * T.f) < T.g) ∧
    (T.g : ℝ) + 2 * (T.e * T.f : ℝ) /
      (T.g * Real.sqrt (delta1 T.e) * Real.sqrt (delta1 T.f)) < delta2 T.e T.f :=
  somewhat_sharp_bound_of_markoff T.e_pos T.f_pos T.e_lt_g T.f_lt_g T.two_lt_g T.markoff_eq
/-- Linear recurrence `x_{i+2} = 3n x_{i+1} - x_i` along outer subtree branches. -/
def branchSeq (n x₀ x₁ : ℤ) : ℕ → ℤ
  | 0 => x₀ | 1 => x₁ | i + 2 => 3 * n * branchSeq n x₀ x₁ (i + 1) - branchSeq n x₀ x₁ i
@[simp] theorem branchSeq_zero (n x₀ x₁ : ℤ) : branchSeq n x₀ x₁ 0 = x₀ := by rfl
@[simp] theorem branchSeq_one (n x₀ x₁ : ℤ) : branchSeq n x₀ x₁ 1 = x₁ := by rfl
/-- Two-step recurrence for `branchSeq`. -/
theorem branchSeq_add_two (n x₀ x₁ : ℤ) (i : ℕ) :
    branchSeq n x₀ x₁ (i + 2) = 3 * n * branchSeq n x₀ x₁ (i + 1) - branchSeq n x₀ x₁ i := by
  rfl
/-- Right-branch Markoff numbers `E_i` starting at `T`. -/
def branchE (T : RegularMarkoffTriple) : ℕ → ℤ := branchSeq T.f T.g T.rightMut.g
/-- Left-branch Markoff numbers `F_i` starting at `T`. -/
def branchF (T : RegularMarkoffTriple) : ℕ → ℤ := branchSeq T.e T.g T.leftMut.g
/-- Right-branch weights `r_{E_i}` starting at `T`. -/
def branchRE (T : RegularMarkoffTriple) : ℕ → ℤ := branchSeq T.f T.rG (3 * T.f * T.rG - T.rE)
/-- Left-branch weights `r_{F_i}` starting at `T`. -/
def branchRF (T : RegularMarkoffTriple) : ℕ → ℤ := branchSeq T.e T.rG (3 * T.e * T.rG - T.rF)
/-- Right-branch coweights `s_{E_i}` starting at `T`. -/
def branchSE (T : RegularMarkoffTriple) : ℕ → ℤ := branchSeq T.f T.sG (3 * T.f * T.sG - T.sE)
/-- Left-branch coweights `s_{F_i}` starting at `T`. -/
def branchSF (T : RegularMarkoffTriple) : ℕ → ℤ := branchSeq T.e T.sG (3 * T.e * T.sG - T.sF)
/-- Branch sequences agree with `markoffAt (p ++ replicate i R)` and `L`. -/
theorem branch_eq_markoffAt (p : TreePath) (i : ℕ) :
    let T := markoffAt p
    let TR := markoffAt (p ++ List.replicate i .R); let TL := markoffAt (p ++ List.replicate i .L)
    TR.g = branchE T i ∧ TR.rG = branchRE T i ∧ TR.sG = branchSE T i ∧
    TL.g = branchF T i ∧ TL.rG = branchRF T i ∧ TL.sG = branchSF T i := by
  have hR : ∀ k, let TR := markoffAt (p ++ List.replicate (k + 1) .R); let T := markoffAt p
      TR.e = branchE T k ∧ TR.g = branchE T (k + 1) ∧ TR.f = T.f ∧
      TR.rE = branchRE T k ∧ TR.rG = branchRE T (k + 1) ∧ TR.rF = T.rF ∧
      TR.sE = branchSE T k ∧ TR.sG = branchSE T (k + 1) ∧ TR.sF = T.sF := fun k ↦ by
    induction k with
    | zero => have hw := (markoffAt p).rightMut_weights
              simp [branchE, branchRE, branchSE, hw.1, hw.2.1, hw.2.2, (markoffAt p).rightMut_sG]
    | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc, markoffAt_snoc_R]
      set TR := markoffAt (p ++ List.replicate (k + 1) .R); have hw := TR.rightMut_weights
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨by rw [RegularMarkoffTriple.rightMut_e, h2],
        by simp only [RegularMarkoffTriple.rightMut_g, h1, h2, h3, branchE, branchSeq_add_two]
           ring, by rw [RegularMarkoffTriple.rightMut_f, h3], by rw [hw.2.1, h5],
        by simp only [hw.2.2, h3, h4, h5, branchRE, branchSeq_add_two], by rw [hw.1, h6],
        by rw [TR.rightMut_sE, h8], by simp only [TR.rightMut_sG, h3, h7, h8, branchSE,
          branchSeq_add_two], by rw [TR.rightMut_sF, h9]⟩
  have hL : ∀ k, let TL := markoffAt (p ++ List.replicate (k + 1) .L); let T := markoffAt p
      TL.e = T.e ∧ TL.g = branchF T (k + 1) ∧ TL.f = branchF T k ∧
      TL.rE = T.rE ∧ TL.rG = branchRF T (k + 1) ∧ TL.rF = branchRF T k ∧
      TL.sE = T.sE ∧ TL.sG = branchSF T (k + 1) ∧ TL.sF = branchSF T k := fun k ↦ by
    induction k with
    | zero => have hw := (markoffAt p).leftMut_weights
              simp [branchF, branchRF, branchSF, hw.1, hw.2.1, hw.2.2, (markoffAt p).leftMut_sG]
    | succ k ih =>
      rw [List.replicate_succ', ← List.append_assoc, markoffAt_snoc_L]
      set TL := markoffAt (p ++ List.replicate (k + 1) .L); have hw := TL.leftMut_weights
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨by rw [RegularMarkoffTriple.leftMut_e, h1],
        by simp only [RegularMarkoffTriple.leftMut_g, h1, h2, h3, branchF, branchSeq_add_two],
        by rw [RegularMarkoffTriple.leftMut_f, h2], by rw [hw.1, h4],
        by simp only [hw.2.2, h1, h5, h6, branchRF, branchSeq_add_two], by rw [hw.2.1, h5],
        by rw [TL.leftMut_sE, h7], by simp only [TL.leftMut_sG, h1, h8, h9, branchSF,
          branchSeq_add_two], by rw [TL.leftMut_sF, h8]⟩
  cases i with
  | zero => simp [branchE, branchRE, branchSE, branchF, branchRF, branchSF]
  | succ k => exact ⟨(hR k).2.1, (hR k).2.2.2.2.1, (hR k).2.2.2.2.2.2.2.1,
      (hL k).2.1, (hL k).2.2.2.2.1, (hL k).2.2.2.2.2.2.2.1⟩
private lemma branchSeq_binet_int {n x₀ x₁ xm1 : ℤ} (hn : 1 ≤ n)
    (hx : x₁ = 3 * n * x₀ - xm1) (i : ℕ) : (branchSeq n x₀ x₁ i : ℝ) =
      ((x₀ + (x₁ - xm1 : ℝ) / Real.sqrt (delta1 n)) / 2) *
        ((3 * n + Real.sqrt (delta1 n)) / 2) ^ i +
      ((x₀ - (x₁ - xm1 : ℝ) / Real.sqrt (delta1 n)) / 2) *
        ((3 * n - Real.sqrt (delta1 n)) / 2) ^ i := by
  let s := Real.sqrt (delta1 n); let pP : ℝ := (3 * n + s) / 2; let pM : ℝ := (3 * n - s) / 2
  have hd : 0 < delta1 n := by linarith [delta1_ge_five (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hsq : s ^ 2 = 9 * (n : ℝ) ^ 2 - 4 := Real.sq_sqrt hd.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hpP : pP ^ 2 = 3 * n * pP - 1 := by dsimp [pP]; linear_combination (1 / 4 : ℝ) * hsq
  have hpM : pM ^ 2 = 3 * n * pM - 1 := by dsimp [pM]; linear_combination (1 / 4 : ℝ) * hsq
  change (branchSeq n x₀ x₁ i : ℝ) =
    ((x₀ + (x₁ - xm1 : ℝ) / s) / 2) * pP ^ i + ((x₀ - (x₁ - xm1 : ℝ) / s) / 2) * pM ^ i
  induction i using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp only [branchSeq_one]; rw [hx]; push_cast; dsimp [pP, pM]; field_simp; ring
  | more k ih0 ih1 =>
    simp only [branchSeq_add_two, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [ih0, ih1, pow_add, pow_add, pow_add, pow_add, pow_one, pow_one, hpP, hpM]; ring
/-- Closed-form Binet expressions for `E_i, F_i, r_{E_i}, r_{F_i}, s_{E_i}, s_{F_i}`. -/
theorem growth_lemma (T : RegularMarkoffTriple) (i : ℕ) :
    let sf : ℝ := Real.sqrt (delta1 T.f); let se : ℝ := Real.sqrt (delta1 T.e)
    let pPlus : ℝ := (3 * T.f + sf) / 2; let pMinus : ℝ := (3 * T.f - sf) / 2
    let qPlus : ℝ := (3 * T.e + se) / 2; let qMinus : ℝ := (3 * T.e - se) / 2
    ((branchE T i : ℝ) = ((T.g + (T.rightMut.g - T.e : ℝ) / sf) / 2) * pPlus ^ i +
        ((T.g - (T.rightMut.g - T.e : ℝ) / sf) / 2) * pMinus ^ i) ∧
    ((branchF T i : ℝ) = ((T.g + (T.leftMut.g - T.f : ℝ) / se) / 2) * qPlus ^ i +
        ((T.g - (T.leftMut.g - T.f : ℝ) / se) / 2) * qMinus ^ i) ∧
    ((branchRE T i : ℝ) = ((T.rG + ((3 * T.f * T.rG - T.rE : ℤ) - T.rE : ℝ) / sf) / 2) *
        pPlus ^ i + ((T.rG - ((3 * T.f * T.rG - T.rE : ℤ) - T.rE : ℝ) / sf) / 2) * pMinus ^ i) ∧
    ((branchRF T i : ℝ) = ((T.rG + ((3 * T.e * T.rG - T.rF : ℤ) - T.rF : ℝ) / se) / 2) *
        qPlus ^ i + ((T.rG - ((3 * T.e * T.rG - T.rF : ℤ) - T.rF : ℝ) / se) / 2) * qMinus ^ i) ∧
    ((branchSE T i : ℝ) = ((T.sG + ((3 * T.f * T.sG - T.sE : ℤ) - T.sE : ℝ) / sf) / 2) *
        pPlus ^ i + ((T.sG - ((3 * T.f * T.sG - T.sE : ℤ) - T.sE : ℝ) / sf) / 2) * pMinus ^ i) ∧
    ((branchSF T i : ℝ) = ((T.sG + ((3 * T.e * T.sG - T.sF : ℤ) - T.sF : ℝ) / se) / 2) *
        qPlus ^ i + ((T.sG - ((3 * T.e * T.sG - T.sF : ℤ) - T.sF : ℝ) / se) / 2) * qMinus ^ i) :=
  ⟨branchSeq_binet_int T.f_pos (by simp [RegularMarkoffTriple.rightMut_g]; ring) i,
   branchSeq_binet_int T.e_pos (by simp [RegularMarkoffTriple.leftMut_g]) i,
   branchSeq_binet_int T.f_pos rfl i, branchSeq_binet_int T.e_pos rfl i,
   branchSeq_binet_int T.f_pos rfl i, branchSeq_binet_int T.e_pos rfl i⟩
end Papers.arxiv_2210_12982
