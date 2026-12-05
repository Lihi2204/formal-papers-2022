module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2212_09852.ModularMonoids

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Case $k = 3$: Quaternion Group $Q_8$ and Entrywise Congruences mod $3$

This module formalizes in Lean under standard Lean axioms the $k = 3$ case of Remark 2.4
(`qmarkoff.tex`, lines 531–550) from Sébastien Labbé, Mélodie
Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds*
(`arXiv:2212.09852v4`).

## Main declarations

- **Cyclotomic arithmetic at $\zeta_3$**: `re_zeta_three`, `im_zeta_three`, `zeta_three_sq`,
  `zeta_three_cube`, `eq_zero_of_add_mul_zeta_three_eq_zero`.
- **Quaternion group isomorphism**: `qMuNormalizedMonoid_three_equiv`,
  `isFiniteGroupSubmonoid_qMuMonoid_three`.
- **Entrywise characterization modulo $3$**: `mu_mod_three_eq_zero_iff_qMu_zeta_three`,
  `mu_mod_three_eq_one_iff_qMu_zeta_three`, `mu_mod_three_eq_two_iff_qMu_zeta_three`.

## Source correspondence

- `qmarkoff.tex`, Section 2 (Remark 2.4, lines 531–550; specifically
  lines 534, 538, and 545–550).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Cyclotomic Arithmetic at $\zeta_3$ -/

/-- The real part of $\zeta_3$ equals $-1 / 2$. -/
@[simp, grind =]
theorem re_zeta_three : (zeta 3).re = -1 / 2 := by
  rw [zeta_def]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

/-- The imaginary part of $\zeta_3$ equals $\sqrt{3} / 2$. -/
@[simp, grind =]
theorem im_zeta_three : (zeta 3).im = Real.sqrt 3 / 2 := by
  rw [zeta_def]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

/-- Minimal cyclotomic relation $\zeta_3^2 = -\zeta_3 - 1$. -/
theorem zeta_three_sq : zeta 3 ^ 2 = -zeta 3 - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
      re_zeta_three, im_zeta_three]; linarith
  · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.one_im,
      re_zeta_three, im_zeta_three]; ring

/-- Cube identity $\zeta_3^3 = 1$. -/
theorem zeta_three_cube : zeta 3 ^ 3 = 1 := zeta_pow_self (by decide)

private lemma zeta_three_inv : (zeta 3)⁻¹ = -zeta 3 - 1 := by
  rw [← zeta_three_sq]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', zeta_three_cube]

/-- $\mathbb{R}$-linear independence of $\{1, \zeta_3\}$ in $\mathbb{C}$. -/
theorem eq_zero_of_add_mul_zeta_three_eq_zero {a b : ℝ}
    (h : (a : ℂ) + (b : ℂ) * zeta 3 = 0) : a = 0 ∧ b = 0 := by
  have him : b * (Real.sqrt 3 / 2) = 0 := by simpa [im_zeta_three] using congrArg Complex.im h
  have hb : b = 0 := (mul_eq_zero.mp him).resolve_right (by positivity)
  subst hb
  exact ⟨by simpa using congrArg Complex.re h, rfl⟩

/-! ### 2. Isomorphism `qMuNormalizedMonoid 3 ≃* QuaternionGroup 2` -/

private lemma qMuNormalized_three_false :
    qMuNormalized 3 [false] = Matrix.of ![![zeta 3 + 1, -zeta 3 - 1], ![1, -zeta 3 - 1]] := by
  rw [qMuNormalized_singleton_false, qMuGen_false, zeta_three_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
    ring_nf <;> simp only [zeta_three_cube, zeta_three_sq] <;> ring

private lemma qMuNormalized_three_true :
    qMuNormalized 3 [true] = Matrix.of ![![-zeta 3, -1], ![-zeta 3, zeta 3]] := by
  rw [qMuNormalized_singleton_true, qMuGen_true, zeta_three_inv]
  have h4 : zeta 3 ^ 4 = zeta 3 := by rw [pow_succ', zeta_three_cube, mul_one]
  have h5 : zeta 3 ^ 5 = zeta 3 ^ 2 := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, zeta_three_cube, one_mul]
  have h6 : zeta 3 ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, zeta_three_cube, one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
    ring_nf <;> simp only [h6, h5, h4, zeta_three_cube, zeta_three_sq] <;> ring

private lemma qMuNormalized_three_false_sq : qMuNormalized 3 [false] ^ 2 = -1 := by
  rw [sq, qMuNormalized_three_false, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero] <;>
    ring_nf <;> rw [zeta_three_sq] <;> ring

private lemma qMuNormalized_three_false_cube :
    qMuNormalized 3 [false] ^ 3 = -qMuNormalized 3 [false] := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, qMuNormalized_three_false_sq, neg_one_mul]

private lemma qMuNormalized_three_false_pow_four : qMuNormalized 3 [false] ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, qMuNormalized_three_false_sq, neg_one_sq]

private lemma qMuNormalized_three_false_pow_mod (n : ℕ) :
    qMuNormalized 3 [false] ^ n = qMuNormalized 3 [false] ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, qMuNormalized_three_false_pow_four, one_pow, one_mul]

private lemma qMuNormalized_three_true_sq : qMuNormalized 3 [true] ^ 2 = -1 := by
  rw [sq, qMuNormalized_three_true, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero] <;>
    ring_nf <;> rw [zeta_three_sq] <;> ring

private lemma qMuNormalized_three_comm :
    qMuNormalized 3 [false] * qMuNormalized 3 [true] =
      qMuNormalized 3 [true] * qMuNormalized 3 [false] ^ 3 := by
  rw [qMuNormalized_three_false_cube, mul_neg, qMuNormalized_three_false,
    qMuNormalized_three_true, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.neg_apply] <;>
    ring_nf <;> rw [zeta_three_sq] <;> ring

private lemma qMuNormalized_three_pow_mul_true (n : ℕ) :
    qMuNormalized 3 [false] ^ n * qMuNormalized 3 [true] =
      qMuNormalized 3 [true] * qMuNormalized 3 [false] ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, qMuNormalized_three_comm, mul_assoc,
      ← pow_add, show 3 + 3 * n = 3 * (n + 1) by omega]

private noncomputable def quatToQMu3 (q : QuaternionGroup 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  match q with
  | QuaternionGroup.a i => qMuNormalized 3 [false] ^ i.val
  | QuaternionGroup.xa i => qMuNormalized 3 [true] * qMuNormalized 3 [false] ^ i.val

private lemma quatToQMu3_one : quatToQMu3 1 = 1 := by
  change qMuNormalized 3 [false] ^ (0 : ZMod (2 * 2)).val = 1
  simp

private lemma zmod4_val_sub_eq :
    ∀ i j : ZMod (2 * 2), (j - i).val % 4 = (3 * i.val + j.val) % 4 := by
  decide

private lemma zmod4_val_two_add_sub_eq :
    ∀ i j : ZMod (2 * 2), (((2 : ℕ) : ZMod (2 * 2)) + j - i).val % 4 =
      (2 + j.val + 3 * i.val) % 4 := by
  decide

private lemma quatToQMu3_mul (x y : QuaternionGroup 2) :
    quatToQMu3 (x * y) = quatToQMu3 x * quatToQMu3 y := by
  rcases x with i | i <;> rcases y with j | j
  · simp only [QuaternionGroup.a_mul_a, quatToQMu3, ZMod.val_add]
    rw [← pow_add, qMuNormalized_three_false_pow_mod]
    conv_rhs => rw [qMuNormalized_three_false_pow_mod]
    congr 1
    exact Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 * 2)
  · simp only [QuaternionGroup.a_mul_xa, quatToQMu3]
    rw [← mul_assoc, qMuNormalized_three_pow_mul_true, mul_assoc, ← pow_add,
      qMuNormalized_three_false_pow_mod]
    conv_rhs => rw [qMuNormalized_three_false_pow_mod]
    rw [zmod4_val_sub_eq]
  · simp only [QuaternionGroup.xa_mul_a, quatToQMu3, ZMod.val_add]
    rw [mul_assoc, ← pow_add, qMuNormalized_three_false_pow_mod]
    conv_rhs => rw [qMuNormalized_three_false_pow_mod]
    congr 2
    exact Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 * 2)
  · simp only [QuaternionGroup.xa_mul_xa, quatToQMu3]
    rw [qMuNormalized_three_false_pow_mod, zmod4_val_two_add_sub_eq,
      ← qMuNormalized_three_false_pow_mod,
      show 2 + j.val + 3 * i.val = 2 + (3 * i.val + j.val) by omega, pow_add, pow_add,
      qMuNormalized_three_false_sq, ← qMuNormalized_three_true_sq, sq, mul_assoc,
      ← mul_assoc (qMuNormalized 3 [true]) (qMuNormalized 3 [false] ^ (3 * i.val)),
      ← qMuNormalized_three_pow_mul_true, mul_assoc, mul_assoc]

private lemma qMuNormalized_three_gen1_mul_gen0 :
    qMuNormalized 3 [true] * qMuNormalized 3 [false] =
      Matrix.of ![![0, zeta 3], ![zeta 3 + 1, 0]] := by
  rw [qMuNormalized_three_true, qMuNormalized_three_false, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    ring_nf <;> rw [zeta_three_sq] <;> ring

private lemma quatToQMu3_eq_one_iff (x : QuaternionGroup 2) : quatToQMu3 x = 1 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; exact quatToQMu3_one⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hx
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hx
  rcases x with i | i
  · have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := ZMod.val_lt i; omega
    rcases hi with hi | hi | hi | hi
    · have hi0 : i = 0 := (ZMod.val_eq_zero i).mp hi
      subst hi0; rfl
    · exfalso
      simp only [quatToQMu3, hi, pow_one, qMuNormalized_three_false, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne
        (by decide : (0 : Fin 2) ≠ 1)] at h01
      have hlin : ((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * zeta 3 = 0 := by
        push_cast; linear_combination h01
      have := (eq_zero_of_add_mul_zeta_three_eq_zero hlin).1; norm_num at this
    · exfalso
      simp only [quatToQMu3, hi, qMuNormalized_three_false_sq, Matrix.neg_apply,
        Matrix.one_apply_eq] at h00
      norm_num at h00
    · exfalso
      simp only [quatToQMu3, hi] at h01
      rw [qMuNormalized_three_false_cube, qMuNormalized_three_false] at h01
      simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      have hlin : ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * zeta 3 = 0 := by
        push_cast; linear_combination h01
      have := (eq_zero_of_add_mul_zeta_three_eq_zero hlin).1; norm_num at this
  · have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := ZMod.val_lt i; omega
    exfalso
    rcases hi with hi | hi | hi | hi
    · simp only [quatToQMu3, hi, pow_zero, mul_one, qMuNormalized_three_true, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne
        (by decide : (0 : Fin 2) ≠ 1)] at h01
      norm_num at h01
    · simp only [quatToQMu3, hi, pow_one, qMuNormalized_three_gen1_mul_gen0, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne
        (by decide : (0 : Fin 2) ≠ 1)] at h01
      exact zeta_ne_zero 3 h01
    · simp only [quatToQMu3, hi, qMuNormalized_three_false_sq, mul_neg, mul_one,
        qMuNormalized_three_true, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      norm_num at h01
    · simp only [quatToQMu3, hi] at h01
      rw [qMuNormalized_three_false_cube, mul_neg, qMuNormalized_three_gen1_mul_gen0] at h01
      simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      exact zeta_ne_zero 3 (neg_eq_zero.mp h01)

private lemma exists_quat_eq_of_mem_qMuNormalizedMonoid_three {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ qMuNormalizedMonoid 3) : ∃ q : QuaternionGroup 2, quatToQMu3 q = M := by
  rw [qMuNormalizedMonoid_def] at hM
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨QuaternionGroup.a 1, ?_⟩
      change qMuNormalized 3 [false] ^ (1 : ZMod (2 * 2)).val = _
      rw [show (1 : ZMod (2 * 2)).val = 1 by rfl, pow_one, qMuNormalized_singleton_false]
    · refine ⟨QuaternionGroup.xa 0, ?_⟩
      change qMuNormalized 3 [true] * qMuNormalized 3 [false] ^ (0 : ZMod (2 * 2)).val = _
      rw [ZMod.val_zero, pow_zero, mul_one, qMuNormalized_singleton_true]
  | one => exact ⟨1, quatToQMu3_one⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨q₁, rfl⟩ := ih₁
    obtain ⟨q₂, rfl⟩ := ih₂
    exact ⟨q₁ * q₂, quatToQMu3_mul q₁ q₂⟩

/-- The normalized monoid at $k = 3$ is isomorphic to the quaternion group $Q_8$
(`QuaternionGroup 2`). -/
noncomputable def qMuNormalizedMonoid_three_equiv :
    qMuNormalizedMonoid 3 ≃* QuaternionGroup 2 :=
  (MulEquiv.ofBijective
    ({ toFun := fun q ↦
        ⟨quatToQMu3 q, by
          rcases q with i | i
          · exact (qMuNormalizedMonoid 3).pow_mem
              (qMuNormalized_mem_qMuNormalizedMonoid 3 [false]) i.val
          · exact (qMuNormalizedMonoid 3).mul_mem
              (qMuNormalized_mem_qMuNormalizedMonoid 3 [true])
              ((qMuNormalizedMonoid 3).pow_mem
                (qMuNormalized_mem_qMuNormalizedMonoid 3 [false]) i.val)⟩
       map_one' := Subtype.ext quatToQMu3_one
       map_mul' := fun x y ↦ Subtype.ext (quatToQMu3_mul x y) } :
      QuaternionGroup 2 →* qMuNormalizedMonoid 3)
    (by
      constructor
      · intro x y heq
        have hxy : quatToQMu3 x = quatToQMu3 y := congrArg Subtype.val heq
        have hmul : quatToQMu3 (x * y⁻¹) = 1 := by
          calc quatToQMu3 (x * y⁻¹)
              = quatToQMu3 x * quatToQMu3 y⁻¹ := quatToQMu3_mul x y⁻¹
            _ = quatToQMu3 y * quatToQMu3 y⁻¹ := by rw [hxy]
            _ = quatToQMu3 (y * y⁻¹) := (quatToQMu3_mul y y⁻¹).symm
            _ = 1 := by rw [mul_inv_cancel]; exact quatToQMu3_one
        exact mul_inv_eq_one.mp ((quatToQMu3_eq_one_iff (x * y⁻¹)).mp hmul)
      · rintro ⟨M, hM⟩
        obtain ⟨q, hq⟩ := exists_quat_eq_of_mem_qMuNormalizedMonoid_three hM
        exact ⟨q, Subtype.ext hq⟩)).symm

/-- For $k = 3$, both `qMuNormalizedMonoid 3` and `qMuMonoid 3` are finite groups. -/
theorem isFiniteGroupSubmonoid_qMuMonoid_three :
    IsFiniteGroupSubmonoid (qMuNormalizedMonoid 3) ∧ IsFiniteGroupSubmonoid (qMuMonoid 3) :=
  isFiniteGroupSubmonoid_qMuMonoid_of_norm_equiv (by decide) qMuNormalizedMonoid_three_equiv

/-! ### 3. Entrywise Characterization Modulo $3$ -/

private lemma quatToQMu3_entry_mem (q : QuaternionGroup 2) (i j : Fin 2) :
    quatToQMu3 q i j ∈ ({0, 1, zeta 3, zeta 3 ^ 2, -1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ) := by
  have hnsq : -(zeta 3 ^ 2) = zeta 3 + 1 := by rw [zeta_three_sq]; ring
  have hsq : zeta 3 ^ 2 = -zeta 3 - 1 := zeta_three_sq
  have hset : ({0, 1, zeta 3, zeta 3 ^ 2, -1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ) =
      {0, 1, zeta 3, -zeta 3 - 1, -1, -zeta 3, zeta 3 + 1} := by
    rw [hnsq, hsq]
  rw [hset]
  rcases q with k | k
  all_goals
    have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by have := ZMod.val_lt k; omega
    rcases hk with hk | hk | hk | hk
    all_goals
      simp only [quatToQMu3, hk]
      try rw [qMuNormalized_three_false_sq]
      try rw [qMuNormalized_three_false_cube]
      try rw [pow_zero]
      try rw [pow_one]
      try rw [mul_one]
      try rw [mul_neg]
      try rw [mul_one]
      try rw [qMuNormalized_three_gen1_mul_gen0]
      try rw [qMuNormalized_three_false]
      try rw [qMuNormalized_three_true]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply, Matrix.neg_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one,
          one_ne_zero, Set.mem_insert_iff, Set.mem_singleton_iff, or_true, true_or]
      all_goals
        first
        | (left; ring1)
        | (right; left; ring1)
        | (right; right; left; ring1)
        | (right; right; right; left; ring1)
        | (right; right; right; right; right; right; ring1)

private lemma qMu_zeta_three_entry_mem (w : List Bool) (i j : Fin 2) :
    qMu (zeta 3) w i j ∈
      ({0, 1, zeta 3, zeta 3 ^ 2, -1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ) := by
  have hpow4 : zeta 3 ^ 2 * zeta 3 ^ 2 = zeta 3 := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 by rfl, pow_succ, zeta_three_cube, one_mul]
  have hm := qMu_eq_zeta_smul_qMuNormalized 3 w
  obtain ⟨q, hq⟩ := qMuNormalizedMonoid_three_equiv.symm.surjective
    ⟨qMuNormalized 3 w, qMuNormalized_mem_qMuNormalizedMonoid 3 w⟩
  have hmat : qMuNormalized 3 w = quatToQMu3 q := (congrArg Subtype.val hq).symm
  rw [hmat, zeta_pow_eq_mod (by decide : (3 : ℕ) ≠ 0)] at hm
  rw [hm]
  have hent := quatToQMu3_entry_mem q i j
  set r := (w.length + countOne w) % 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  change zeta 3 ^ r * quatToQMu3 q i j ∈
    ({0, 1, zeta 3, zeta 3 ^ 2, -1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ)
  rcases hr with hr | hr | hr <;> rw [hr]
  · simpa using hent
  · rw [pow_one]
    rcases hent with h | h | h | h | h | h | h <;> rw [h]
    · simp
    · simp
    · simp [sq]
    · rw [← pow_succ', zeta_three_cube]; simp
    · simp
    · simp [sq]
    · rw [mul_neg, ← pow_succ', zeta_three_cube]; simp
  · rcases hent with h | h | h | h | h | h | h <;> rw [h]
    · simp
    · simp
    · rw [mul_comm, ← pow_succ', zeta_three_cube]; simp
    · rw [hpow4]; simp
    · simp
    · rw [mul_neg, mul_comm (zeta 3 ^ 2), ← pow_succ', zeta_three_cube]; simp
    · rw [mul_neg, hpow4]; simp

private lemma mod_three_eq_of_eval_zeta_three_eq (p r : Polynomial ℤ)
    (heq : Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) p =
      Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) r) :
    p.eval 1 % 3 = r.eval 1 % 3 := by
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hΦ_monic : Φ.Monic := by dsimp only [Φ]; monicity!
  have hΦ_deg : Φ.natDegree = 2 := by dsimp only [Φ]; compute_degree!
  have hΦ_eval : Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) Φ = 0 := by
    dsimp only [Φ]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    linear_combination zeta_three_sq
  have hΦ_one : Φ.eval 1 = 3 := by dsimp only [Φ]; simp
  set d := p - r
  set q := d /ₘ Φ
  set rem := d %ₘ Φ
  have hdiv : rem + Φ * q = d := Polynomial.modByMonic_add_div d Φ
  have hrem_deg : rem.degree < Φ.degree := Polynomial.degree_modByMonic_lt d hΦ_monic
  have hrem_natDeg : rem.natDegree < 2 := by
    by_cases hr0 : rem = 0
    · simp [hr0]
    · have := Polynomial.natDegree_lt_natDegree hr0 hrem_deg
      omega
  have hrem_eq : rem = Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X := by
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
    · interval_cases n <;> simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hrem_natDeg]; simp
    · have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_trans hrem_natDeg hn2)]
      simp [h0, h1]
  have hd_eval : Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) d = 0 := by
    dsimp only [d]; rw [Polynomial.eval₂_sub, heq, sub_self]
  have hrem_eval :
      ((rem.coeff 0 : ℝ) : ℂ) + ((rem.coeff 1 : ℝ) : ℂ) * zeta 3 = 0 := by
    have h0 := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3)) hdiv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hΦ_eval, zero_mul, add_zero, hd_eval] at h0
    rw [hrem_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at h0
    simpa using h0
  obtain ⟨hc0, hc1⟩ := eq_zero_of_add_mul_zeta_three_eq_zero hrem_eval
  have hrem0 : rem = 0 := by
    rw [hrem_eq, show rem.coeff 0 = 0 by exact_mod_cast hc0,
      show rem.coeff 1 = 0 by exact_mod_cast hc1]
    simp
  have h1 := congrArg (Polynomial.eval 1) hdiv
  rw [hrem0, zero_add, Polynomial.eval_mul, hΦ_one] at h1
  have hsub : p.eval 1 - r.eval 1 = 3 * q.eval 1 := by
    dsimp only [d] at h1; rw [Polynomial.eval_sub] at h1; exact h1.symm
  omega

private lemma mu_mod_three_of_qMu_zeta_three_eq (w : List Bool) (i j : Fin 2)
    (r : Polynomial ℤ)
    (heq : qMu (zeta 3) w i j = Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) r) :
    mu w i j % 3 = r.eval 1 % 3 := by
  have hp : Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) (polyMu w i j) =
      Polynomial.eval₂ (Int.castRingHom ℂ) (zeta 3) r := by
    rw [eval₂_polyMu, heq]
  rw [← eval_one_polyMu_eq_mu]
  exact mod_three_eq_of_eval_zeta_three_eq (polyMu w i j) r hp

private lemma cube_eq_one_of_mem_zeta_three_pos {z : ℂ}
    (hz : z ∈ ({1, zeta 3, zeta 3 ^ 2} : Set ℂ)) : z ^ 3 = 1 := by
  rcases hz with rfl | rfl | rfl
  · norm_num
  · exact zeta_three_cube
  · rw [← pow_mul, mul_comm, pow_mul, zeta_three_cube, one_pow]

private lemma cube_eq_neg_one_of_mem_zeta_three_neg {z : ℂ}
    (hz : z ∈ ({-1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ)) : z ^ 3 = -1 := by
  rcases hz with rfl | rfl | rfl
  · norm_num
  · rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, zeta_three_cube]; ring
  · rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, ← pow_mul, show 2 * 3 = 3 * 2 by rfl,
      pow_mul, zeta_three_cube]; norm_num

private lemma zeta_three_val_disjoint (w : List Bool) (i j : Fin 2) :
    (qMu (zeta 3) w i j = 0 ∧ mu w i j % 3 = 0) ∨
      (qMu (zeta 3) w i j ∈ ({1, zeta 3, zeta 3 ^ 2} : Set ℂ) ∧ mu w i j % 3 = 1) ∨
      (qMu (zeta 3) w i j ∈ ({-1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ) ∧ mu w i j % 3 = 2) := by
  rcases qMu_zeta_three_entry_mem w i j with h | h | h | h | h | h | h
  · left
    exact ⟨h, by simpa using mu_mod_three_of_qMu_zeta_three_eq w i j 0 (by simpa using h)⟩
  · right; left
    exact ⟨by simp [h], by simpa using mu_mod_three_of_qMu_zeta_three_eq w i j 1 (by simpa using h)⟩
  · right; left
    exact ⟨by simp [h],
      by simpa using mu_mod_three_of_qMu_zeta_three_eq w i j Polynomial.X (by simpa using h)⟩
  · right; left
    refine ⟨by simp [h], ?_⟩
    have hm := mu_mod_three_of_qMu_zeta_three_eq w i j (Polynomial.X ^ 2) (by simpa using h)
    simpa [Polynomial.eval_pow] using hm
  · right; right
    exact ⟨by simp [h],
      by simpa using mu_mod_three_of_qMu_zeta_three_eq w i j (-1) (by simpa using h)⟩
  · right; right
    exact ⟨by simp [h],
      by simpa using mu_mod_three_of_qMu_zeta_three_eq w i j (-Polynomial.X) (by simpa using h)⟩
  · right; right
    refine ⟨by simp [h], ?_⟩
    have hm := mu_mod_three_of_qMu_zeta_three_eq w i j (-(Polynomial.X ^ 2)) (by simpa using h)
    simpa [Polynomial.eval_pow] using hm

/-- Entrywise characterization modulo $3$: $\mu_1(w)_{ij} \equiv 0 \pmod 3 \iff
\mu_{\zeta_3}(w)_{ij} = 0$. -/
theorem mu_mod_three_eq_zero_iff_qMu_zeta_three (w : List Bool) (i j : Fin 2) :
    mu w i j % 3 = 0 ↔ qMu (zeta 3) w i j = 0 := by
  rcases zeta_three_val_disjoint w i j with ⟨hz, hm⟩ | ⟨hz, hm⟩ | ⟨hz, hm⟩
  · exact ⟨fun _ ↦ hz, fun _ ↦ hm⟩
  · refine ⟨fun h0 ↦ by omega, fun h0 ↦ ?_⟩
    have hc := cube_eq_one_of_mem_zeta_three_pos hz
    rw [h0] at hc; norm_num at hc
  · refine ⟨fun h0 ↦ by omega, fun h0 ↦ ?_⟩
    have hc := cube_eq_neg_one_of_mem_zeta_three_neg hz
    rw [h0] at hc; norm_num at hc

/-- Entrywise characterization modulo $3$: $\mu_1(w)_{ij} \equiv 1 \pmod 3 \iff
\mu_{\zeta_3}(w)_{ij} \in \{1, \zeta_3, \zeta_3^2\}$. -/
theorem mu_mod_three_eq_one_iff_qMu_zeta_three (w : List Bool) (i j : Fin 2) :
    mu w i j % 3 = 1 ↔ qMu (zeta 3) w i j ∈ ({1, zeta 3, zeta 3 ^ 2} : Set ℂ) := by
  rcases zeta_three_val_disjoint w i j with ⟨hz, hm⟩ | ⟨hz, hm⟩ | ⟨hz, hm⟩
  · refine ⟨fun h1 ↦ by omega, fun hmem ↦ ?_⟩
    have hc := cube_eq_one_of_mem_zeta_three_pos hmem
    rw [hz] at hc; norm_num at hc
  · exact ⟨fun _ ↦ hz, fun _ ↦ hm⟩
  · refine ⟨fun h1 ↦ by omega, fun hmem ↦ ?_⟩
    have h1 := cube_eq_one_of_mem_zeta_three_pos hmem
    have h2 := cube_eq_neg_one_of_mem_zeta_three_neg hz
    rw [h1] at h2; norm_num at h2

/-- Entrywise characterization modulo $3$: $\mu_1(w)_{ij} \equiv 2 \pmod 3 \iff
\mu_{\zeta_3}(w)_{ij} \in \{-1, -\zeta_3, -\zeta_3^2\}$. -/
theorem mu_mod_three_eq_two_iff_qMu_zeta_three (w : List Bool) (i j : Fin 2) :
    mu w i j % 3 = 2 ↔ qMu (zeta 3) w i j ∈ ({-1, -zeta 3, -(zeta 3 ^ 2)} : Set ℂ) := by
  rcases zeta_three_val_disjoint w i j with ⟨hz, hm⟩ | ⟨hz, hm⟩ | ⟨hz, hm⟩
  · refine ⟨fun h2 ↦ by omega, fun hmem ↦ ?_⟩
    have hc := cube_eq_neg_one_of_mem_zeta_three_neg hmem
    rw [hz] at hc; norm_num at hc
  · refine ⟨fun h2 ↦ by omega, fun hmem ↦ ?_⟩
    have h1 := cube_eq_one_of_mem_zeta_three_pos hz
    have h2 := cube_eq_neg_one_of_mem_zeta_three_neg hmem
    rw [h1] at h2; norm_num at h2
  · exact ⟨fun _ ↦ hz, fun _ ↦ hm⟩

end Papers.arxiv_2212_09852
