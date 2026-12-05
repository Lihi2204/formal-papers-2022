module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15260.PastroPolynomials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Bispectrality of the Pastro Polynomials

Formalization of the bispectral properties of the Pastro polynomials $P_n(x; a, b; q)$ over an
arbitrary field under standard Lean axioms, following Section 4 of
V. V. Chea, L. Vinet, M. Zaimi, and A. Zhedanov, *An algebraic treatment of the Pastro polynomials
on the real line* (`main.tex`, `arXiv:2210.15260v1`).

The bispectrality is formulated via two generalized eigenvalue problems (GEVPs) for the triplet
$(X, Y, Z)$:
1. A second-order $q$-difference equation in the variable $x$ arising from
   $Y P_n = \lambda_n X P_n$.
2. A three-term Laurent-biorthogonal recurrence relation in the degree $n$ arising from the
   bidiagonal degree-basis actions of $X$ and $Z$ together with $X P_n = x Z P_n$, expressed both
   polynomially and as a degree-index GEVP $X_{\mathrm{deg}} P_n(x) = x Z_{\mathrm{deg}} P_n(x)$.

## Main declarations

* **Second-order $q$-difference equation**:
  `Papers.arxiv_2210_15260.pastroPoly_qDifference_eq`,
  `Papers.arxiv_2210_15260.eval_pastroPoly_qDifference_eq`.
* **Degree-basis actions of $X$, $Z$, and $Y$ on $P_n$**:
  `Papers.arxiv_2210_15260.opXPoly_pastroPoly_eq_rec`,
  `Papers.arxiv_2210_15260.opZPoly_pastroPoly_eq_rec`,
  `Papers.arxiv_2210_15260.opZPoly_pastroPoly_succ_eq_rec`,
  `Papers.arxiv_2210_15260.opYPoly_pastroPoly_eq_rec`.
* **Relation $Z P_n = x^{-1} X P_n$**:
  `Papers.arxiv_2210_15260.X_mul_opZPoly_pastroPoly`,
  `Papers.arxiv_2210_15260.eval_opZPoly_pastroPoly_eq_inv_mul_opXPoly`.
* **Three-term Laurent-biorthogonal recurrence**:
  `Papers.arxiv_2210_15260.pastroMu₁`, `Papers.arxiv_2210_15260.pastroMu₁_def`,
  `Papers.arxiv_2210_15260.pastroMu₁_zero`,
  `Papers.arxiv_2210_15260.pastroMu₂`, `Papers.arxiv_2210_15260.pastroMu₂_def`,
  `Papers.arxiv_2210_15260.pastroMu₂_zero`, `Papers.arxiv_2210_15260.pastroMu₂_succ`,
  `Papers.arxiv_2210_15260.pastroPoly_three_term_rec`,
  `Papers.arxiv_2210_15260.pastroPoly_three_term_rec_succ`,
  `Papers.arxiv_2210_15260.eval_pastroPoly_three_term_rec`.
* **Degree-index operators and recurrence GEVP**:
  `Papers.arxiv_2210_15260.degOpX`, `Papers.arxiv_2210_15260.degOpX_def`,
  `Papers.arxiv_2210_15260.degOpX_apply`,
  `Papers.arxiv_2210_15260.degOpZ`, `Papers.arxiv_2210_15260.degOpZ_def`,
  `Papers.arxiv_2210_15260.degOpZ_apply`,
  `Papers.arxiv_2210_15260.degOpX_eval_pastroPoly`,
  `Papers.arxiv_2210_15260.degOpZ_eval_pastroPoly`,
  `Papers.arxiv_2210_15260.degOpX_eval_pastroPoly_eq_opXFun`,
  `Papers.arxiv_2210_15260.degOpZ_eval_pastroPoly_eq_opZFun`,
  `Papers.arxiv_2210_15260.degOpX_eval_pastroPoly_eq_mul_degOpZ`,
  `Papers.arxiv_2210_15260.degOpZ_eval_pastroPoly_eq_inv_mul_degOpX`.

## Source correspondence

* `main.tex` (Section 4, under standard Lean axioms):
  - Eq. (4.1): `pastroPoly_qDifference_eq`, `eval_pastroPoly_qDifference_eq`.
  - Eq. (4.2): `opXPoly_pastroPoly_eq_rec`, `opYPoly_pastroPoly_eq_rec`.
  - Eq. (4.3): `opZPoly_pastroPoly_eq_rec`, `opZPoly_pastroPoly_succ_eq_rec`.
  - Eq. (4.4): `X_mul_opZPoly_pastroPoly`, `eval_opZPoly_pastroPoly_eq_inv_mul_opXPoly`.
  - Eqs. (1.1), (4.5), (4.6): `pastroMu₁`, `pastroMu₂`, `pastroPoly_three_term_rec`,
    `pastroPoly_three_term_rec_succ`, `eval_pastroPoly_three_term_rec`.
  - Degree-index GEVP remark (end of Section 4.2): `degOpX`, `degOpZ`,
    `degOpX_eval_pastroPoly`, `degOpZ_eval_pastroPoly`,
    `degOpX_eval_pastroPoly_eq_mul_degOpZ`, `degOpZ_eval_pastroPoly_eq_inv_mul_degOpX`.
  - Parameter non-degeneracy conditions at generic $q$ are documented in Note 1 of
    `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_15260

noncomputable section

variable {K : Type*} [Field K]

/-! ### 1. Second-Order $q$-Difference Equation -/

/-- Second-order polynomial $q$-difference equation satisfied by `pastroPoly a b q n` under
non-degenerate parameters, obtained by expanding `opYPoly`, `opXPoly`, and `pastroEigenvalue` in
`pastroPoly_gevp`. -/
theorem pastroPoly_qDifference_eq {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    (Polynomial.X - Polynomial.C (a⁻¹ * q)) * qShiftPlusPoly q (pastroPoly a b q n) +
        (Polynomial.C (a⁻¹ * q) - Polynomial.C b⁻¹ * Polynomial.X) * pastroPoly a b q n =
      (-b⁻¹ * q ^ n) •
        ((Polynomial.X - Polynomial.C q) * qShiftMinusPoly q (pastroPoly a b q n) +
          (Polynomial.C q - Polynomial.C b * Polynomial.X) * pastroPoly a b q n) := by
  simpa only [opYPoly_apply, opXPoly_apply, pastroEigenvalue_def] using
    pastroPoly_gevp ha hb₀ hq hb hz hqq

/-- Pointwise second-order $q$-difference equation satisfied by `(pastroPoly a b q n).eval` at
every `x : K` under non-degenerate parameters. -/
theorem eval_pastroPoly_qDifference_eq {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0)
    {n : ℕ} (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : K) :
    (x - a⁻¹ * q) * (pastroPoly a b q n).eval (q * x) +
        (a⁻¹ * q - b⁻¹ * x) * (pastroPoly a b q n).eval x =
      -b⁻¹ * q ^ n *
        ((x - q) * (pastroPoly a b q n).eval (q⁻¹ * x) +
          (q - b * x) * (pastroPoly a b q n).eval x) := by
  have h := congrArg (Polynomial.eval x) (pastroPoly_qDifference_eq ha hb₀ hq hb hz hqq)
  simpa only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_smul, smul_eq_mul, eval_qShiftPlusPoly,
    eval_qShiftMinusPoly] using h

/-! ### 2. Degree-Basis Actions of $X$, $Z$, and $Y$ on $P_n$ -/

private lemma qPochhammer_ne_zero_of_le {w q : K} {n k : ℕ}
    (h : TauCeti.qPochhammer w q n ≠ 0) (hk : k ≤ n) : TauCeti.qPochhammer w q k ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦
    TauCeti.qPochhammer_ne_zero_iff.mp h j (lt_of_lt_of_le hj hk)

private lemma one_sub_mul_pow_ne_zero_of_qPochhammer {w q : K} {n k : ℕ}
    (h : TauCeti.qPochhammer w q n ≠ 0) (hk : k < n) : 1 - w * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp h k hk))

private lemma qPochhammer_shift_ne_zero {w q : K} {n : ℕ}
    (h : TauCeti.qPochhammer w q (n + 1) ≠ 0) : TauCeti.qPochhammer (w * q) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_succ_left] at h
  exact right_ne_zero_of_mul h

private lemma one_sub_mul_qPochhammer_mul (w q : K) (j : ℕ) :
    (1 - w) * TauCeti.qPochhammer (w * q) q j = TauCeti.qPochhammer w q j * (1 - w * q ^ j) := by
  rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]

private lemma one_sub_zpow_neg_ne_zero {q : K} (hq : q ≠ 0) {n m : ℕ}
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    1 - q ^ (-(m : ℤ)) ≠ 0 := by
  have h1qm : 1 - q ^ m ≠ 0 := by
    have hfac := one_sub_mul_pow_ne_zero_of_qPochhammer hqq (by omega : m - 1 < n)
    rwa [← pow_succ', Nat.sub_add_cancel hm1] at hfac
  intro h0
  rw [zpow_neg, zpow_natCast] at h0
  have hmul : q ^ m * (1 - (q ^ m)⁻¹) = 0 := by rw [h0, mul_zero]
  rw [mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero m hq)] at hmul
  exact h1qm (by linear_combination -hmul)

private lemma qPochhammer_zpow_neg_ne_zero {q : K} (hq : q ≠ 0) {n d : ℕ}
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (hdn : d ≤ n) :
    TauCeti.qPochhammer (q ^ (-(d : ℤ))) q d ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj h0 ↦ ?_
  have hexp : q ^ (-(d : ℤ)) * q ^ j = q ^ (-((d - j : ℕ) : ℤ)) := by
    rw [← zpow_natCast q j, ← zpow_add₀ hq,
      show -(d : ℤ) + (j : ℤ) = -((d - j : ℕ) : ℤ) by omega]
  rw [hexp] at h0
  exact one_sub_zpow_neg_ne_zero hq hqq (by omega) (by omega) (sub_eq_zero.mpr h0.symm)

private lemma coeff_qShiftMinusPoly (q : K) (p : Polynomial K) (k : ℕ) :
    (qShiftMinusPoly q p).coeff k = p.coeff k * (q ^ k)⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]
  | monomial m r =>
    have hmon : Polynomial.monomial m r = r • (Polynomial.X ^ m : Polynomial K) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hmon, map_smul, qShiftMinusPoly_X_pow, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring

private lemma coeff_opZPoly (b q : K) (p : Polynomial K) (k : ℕ) :
    (opZPoly b q p).coeff k =
      ((q ^ k)⁻¹ - b) * p.coeff k + q * (1 - (q ^ (k + 1))⁻¹) * p.coeff (k + 1) := by
  have h := congrArg (fun r : Polynomial K ↦ r.coeff (k + 1)) (X_mul_opZPoly b q p)
  rw [Polynomial.coeff_X_mul, opXPoly_apply, Polynomial.coeff_add, sub_mul, sub_mul,
    Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, mul_comm (Polynomial.C b) Polynomial.X, mul_assoc,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, coeff_qShiftMinusPoly,
    coeff_qShiftMinusPoly] at h
  rw [h]; ring

private lemma zpow_sub_eq_mul_inv {q : K} (hq : q ≠ 0) (m n : ℕ) :
    q ^ ((m : ℤ) - n) = q ^ m * (q ^ n)⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_natCast, zpow_neg, zpow_natCast]

private lemma mul_zpow_one_sub (a b : K) {q : K} (hq : q ≠ 0) (n : ℕ) :
    a⁻¹ * b * q ^ (1 - (n : ℤ)) = (a⁻¹ * b * q ^ (-(n : ℤ))) * q := by
  rw [mul_assoc (a⁻¹ * b), ← zpow_add_one₀ hq, show -(n : ℤ) + 1 = 1 - (n : ℤ) by omega]

private lemma mul_zpow_sub (a b : K) {q : K} (hq : q ≠ 0) (n k : ℕ) :
    a⁻¹ * b * q ^ ((k : ℤ) - n) = (a⁻¹ * b * q ^ (-(n : ℤ))) * q ^ k := by
  rw [mul_assoc (a⁻¹ * b), ← zpow_natCast q k, ← zpow_add₀ hq,
    show -(n : ℤ) + (k : ℤ) = (k : ℤ) - n by omega]

private lemma qPochhammer_shift_z_ne_zero {a b q : K} (hq : q ≠ 0) {n : ℕ}
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0) :
    TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
  rw [mul_zpow_one_sub a b hq n]
  exact qPochhammer_shift_ne_zero hz

private lemma pastroCoeff_succ_rel {a b q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    (1 - b * q ^ n) * (1 - q ^ ((k : ℤ) - (n + 1))) * pastroCoeff a b q (n + 1) k =
      (1 - q ^ (n + 1)) * (1 - a⁻¹ * b * q ^ ((k : ℤ) - n)) * pastroCoeff a b q n k := by
  have h1sub : 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by omega
  have hqneg_mul : q ^ (-((n + 1 : ℕ) : ℤ)) * q = q ^ (-(n : ℤ)) := by
    rw [← zpow_add_one₀ hq, show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega]
  have hqneg_k : q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ k = q ^ ((k : ℤ) - (n + 1)) := by
    rw [← zpow_natCast q k, ← zpow_add₀ hq,
      show -((n + 1 : ℕ) : ℤ) + (k : ℤ) = (k : ℤ) - (n + 1) by omega]
  have hkn_lt : k < n + 1 := Nat.lt_succ_of_le hkn
  have hzq : TauCeti.qPochhammer ((a⁻¹ * b * q ^ (-(n : ℤ))) * q) q n ≠ 0 :=
    qPochhammer_shift_ne_zero hz
  have hbn : TauCeti.qPochhammer b q n ≠ 0 := qPochhammer_ne_zero_of_le hb (Nat.le_succ n)
  have h1bn : 1 - b * q ^ n ≠ 0 :=
    one_sub_mul_pow_ne_zero_of_qPochhammer hb (Nat.lt_succ_self n)
  have hqq_n : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)
  have hqq_k : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hqq hkn_lt.le
  have hqn_n : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 :=
    qPochhammer_zpow_neg_ne_zero hq hqq (Nat.le_succ n)
  have h1qneg : 1 - q ^ (-((n + 1 : ℕ) : ℤ)) ≠ 0 :=
    one_sub_zpow_neg_ne_zero hq hqq (Nat.succ_pos n) le_rfl
  have h1qkn : 1 - q ^ ((k : ℤ) - (n + 1)) ≠ 0 := by
    rw [show (k : ℤ) - (n + 1) = -((n + 1 - k : ℕ) : ℤ) by omega]
    exact one_sub_zpow_neg_ne_zero hq hqq (by omega) (by omega)
  have h1z : 1 - a⁻¹ * b * q ^ (-(n : ℤ)) ≠ 0 := by
    simpa using one_sub_mul_pow_ne_zero_of_qPochhammer hz (Nat.succ_pos n)
  have hzk : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q k ≠ 0 :=
    qPochhammer_ne_zero_of_le hz hkn_lt.le
  have hzq_k : TauCeti.qPochhammer ((a⁻¹ * b * q ^ (-(n : ℤ))) * q) q k ≠ 0 :=
    qPochhammer_ne_zero_of_le hzq hkn
  have h1zk : 1 - a⁻¹ * b * q ^ (-(n : ℤ)) * q ^ k ≠ 0 :=
    one_sub_mul_pow_ne_zero_of_qPochhammer hz hkn_lt
  rw [pastroCoeff_def, pastroPrefactor_def, pastroCoeff_def, pastroPrefactor_def, h1sub,
    mul_zpow_one_sub a b hq n, mul_zpow_sub a b hq n k]
  generalize a⁻¹ * b * q ^ (-(n : ℤ)) = z at hz hzq h1z hzk hzq_k h1zk ⊢
  have hsz_succ : TauCeti.qPochhammer z q (n + 1) = (1 - z) * TauCeti.qPochhammer (z * q) q n :=
    TauCeti.qPochhammer_succ_left z q n
  have hsz_k : TauCeti.qPochhammer z q k =
      ((1 - z) * TauCeti.qPochhammer (z * q) q k) / (1 - z * q ^ k) := by
    rw [one_sub_mul_qPochhammer_mul, mul_div_cancel_right₀ _ h1zk]
  have hsq_succ : TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q (n + 1) =
      (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n := by
    rw [TauCeti.qPochhammer_succ_left, hqneg_mul]
  have hsq_k : TauCeti.qPochhammer (q ^ (-((n + 1 : ℕ) : ℤ))) q k =
      ((1 - q ^ (-((n + 1 : ℕ) : ℤ))) * TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k) /
        (1 - q ^ ((k : ℤ) - (n + 1))) := by
    rw [← hqneg_mul, one_sub_mul_qPochhammer_mul, hqneg_k, mul_div_cancel_right₀ _ h1qkn]
  have hsqq_succ : TauCeti.qPochhammer q q (n + 1) =
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hsb_succ : TauCeti.qPochhammer b q (n + 1) =
      TauCeti.qPochhammer b q n * (1 - b * q ^ n) :=
    TauCeti.qPochhammer_succ b q n
  rw [hsz_succ, hsz_k, hsq_succ, hsq_k, hsqq_succ, hsb_succ]
  field_simp [hbn, h1bn, hqq_n, hqq_k, hqn_n, h1qneg, h1qkn, h1z, hzk, hzq_k, h1zk]

/-- Degree-basis action of `opXPoly` on `pastroPoly`:
$X P_n(x) = q^{-n}(1 - b q^n) P_{n+1}(x) + q(1 - a^{-1} b q^{-n}) P_n(x)$. -/
theorem opXPoly_pastroPoly_eq_rec {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    opXPoly b q (pastroPoly a b q n) =
      (q ^ (-(n : ℤ)) * (1 - b * q ^ n)) • pastroPoly a b q (n + 1) +
        (q * (1 - a⁻¹ * b * q ^ (-(n : ℤ)))) • pastroPoly a b q n := by
  ext k
  rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, smul_eq_mul]
  cases k with
  | zero =>
    rw [← X_mul_opZPoly, Polynomial.coeff_X_mul_zero]
    simp only [coeff_pastroPoly, Nat.zero_le, ite_true]
    have hrel := pastroCoeff_succ_rel hq (Nat.zero_le n) hb hz hqq
    simp only [Nat.cast_zero, zero_sub] at hrel
    have h1qn1 : 1 - q ^ (n + 1) ≠ 0 := by
      simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer hqq (Nat.lt_succ_self n)
    have hqn_z : q ^ (-(n : ℤ)) = (q ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hqn1_z : q ^ (-((n : ℤ) + 1)) = (q ^ (n + 1))⁻¹ := by
      rw [← Nat.cast_succ, zpow_neg, zpow_natCast]
    rw [hqn1_z, hqn_z] at hrel
    rw [hqn_z]
    apply mul_left_cancel₀ h1qn1
    rw [mul_zero]
    have hmul : (1 - q ^ (n + 1)) *
        ((q ^ n)⁻¹ * (1 - b * q ^ n) * pastroCoeff a b q (n + 1) 0 +
          q * (1 - a⁻¹ * b * (q ^ n)⁻¹) * pastroCoeff a b q n 0) =
        q * ((1 - q ^ (n + 1)) * (1 - a⁻¹ * b * (q ^ n)⁻¹) * pastroCoeff a b q n 0 -
          (1 - b * q ^ n) * (1 - (q ^ (n + 1))⁻¹) * pastroCoeff a b q (n + 1) 0) := by
      field_simp [hq, pow_ne_zero n hq, pow_ne_zero (n + 1) hq]
      ring
    rw [hmul, hrel, sub_self, mul_zero]
  | succ j =>
    rw [← X_mul_opZPoly, Polynomial.coeff_X_mul, coeff_opZPoly]
    by_cases hjn : j < n
    · have hj1_le : j + 1 ≤ n := Nat.succ_le_of_lt hjn
      simp only [coeff_pastroPoly, hjn.le, hj1_le, Nat.le_succ_of_le hj1_le, ite_true]
      have hrec := pastroCoeff_two_term_rec ha hq
        (qPochhammer_ne_zero_of_le hb (Nat.le_succ n))
        (qPochhammer_shift_z_ne_zero hq hz)
        (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)) hjn
      have hrel := pastroCoeff_succ_rel hq hj1_le hb hz hqq
      rw [show ((j + 1 : ℕ) : ℤ) - (n + 1) = (j : ℤ) - n by omega,
        show ((j + 1 : ℕ) : ℤ) - n = (j : ℤ) + 1 - n by omega] at hrel
      have h1qjn : 1 - q ^ ((j : ℤ) - n) ≠ 0 := by
        rw [show (j : ℤ) - n = -((n - j : ℕ) : ℤ) by omega]
        exact one_sub_zpow_neg_ne_zero hq hqq (by omega) (by omega)
      apply mul_left_cancel₀ h1qjn
      have hlhs : (1 - q ^ ((j : ℤ) - n)) *
          (((q ^ j)⁻¹ - b) * pastroCoeff a b q n j +
            q * (1 - (q ^ (j + 1))⁻¹) * pastroCoeff a b q n (j + 1)) =
          (q ^ j)⁻¹ * ((1 - q ^ ((j : ℤ) - n)) * (1 - b * q ^ j) * pastroCoeff a b q n j) +
            (1 - q ^ ((j : ℤ) - n)) * q * (1 - (q ^ (j + 1))⁻¹) *
              pastroCoeff a b q n (j + 1) := by
        field_simp [pow_ne_zero j hq]
      have hrhs : (1 - q ^ ((j : ℤ) - n)) *
          (q ^ (-(n : ℤ)) * (1 - b * q ^ n) * pastroCoeff a b q (n + 1) (j + 1) +
            q * (1 - a⁻¹ * b * q ^ (-(n : ℤ))) * pastroCoeff a b q n (j + 1)) =
          q ^ (-(n : ℤ)) *
              ((1 - b * q ^ n) * (1 - q ^ ((j : ℤ) - n)) * pastroCoeff a b q (n + 1) (j + 1)) +
            (1 - q ^ ((j : ℤ) - n)) * q * (1 - a⁻¹ * b * q ^ (-(n : ℤ))) *
              pastroCoeff a b q n (j + 1) := by
        ring
      rw [hlhs, hrhs, hrec, hrel]
      have hqj1n : q ^ ((j : ℤ) + 1 - n) = q ^ (j + 1) * (q ^ n)⁻¹ := by
        rw [show (j : ℤ) + 1 - n = ((j + 1 : ℕ) : ℤ) - n by omega, zpow_sub_eq_mul_inv hq]
      rw [zpow_sub_eq_mul_inv hq j n, hqj1n, zpow_neg, zpow_natCast]
      field_simp [hq, pow_ne_zero j hq, pow_ne_zero (j + 1) hq, pow_ne_zero n hq]
      ring
    · by_cases hjeq : j = n
      · subst hjeq
        simp only [coeff_pastroPoly, le_rfl, Nat.not_succ_le_self, ite_true, ite_false]
        have hc_j : pastroCoeff a b q j j = 1 :=
          pastroCoeff_self (qPochhammer_zpow_neg_ne_zero hq hqq (Nat.le_succ j))
            (qPochhammer_ne_zero_of_le hb (Nat.le_succ j))
            (qPochhammer_shift_z_ne_zero hq hz)
            (qPochhammer_ne_zero_of_le hqq (Nat.le_succ j))
        have hc_j1 : pastroCoeff a b q (j + 1) (j + 1) = 1 :=
          pastroCoeff_self (qPochhammer_zpow_neg_ne_zero hq hqq le_rfl) hb
            (by rwa [show (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by omega]) hqq
        rw [hc_j, hc_j1, zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero j hq]; ring
      · have hgt : n < j := Nat.lt_of_le_of_ne (not_lt.mp hjn) (Ne.symm hjeq)
        simp only [coeff_pastroPoly, not_le_of_gt hgt,
          show ¬ j + 1 ≤ n by omega, show ¬ j + 1 ≤ n + 1 by omega, ite_false]
        ring

/-- Degree-basis action of `opZPoly` on `pastroPoly`, valid for all `n : ℕ` (the second term
vanishes identically at `n = 0`):
$Z P_n(x) = q^{-n}(1 - b q^n) P_n(x) +
  \frac{b q (1 - q^{-n})(1 - a q^{n-1})}{a (1 - b q^{n-1})} P_{n-1}(x)$. -/
theorem opZPoly_pastroPoly_eq_rec {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    opZPoly b q (pastroPoly a b q n) =
      (q ^ (-(n : ℤ)) * (1 - b * q ^ n)) • pastroPoly a b q n +
        ((b * q * (1 - q ^ (-(n : ℤ))) * (1 - a * q ^ ((n : ℤ) - 1))) /
          (a * (1 - b * q ^ ((n : ℤ) - 1)))) • pastroPoly a b q (n - 1) := by
  cases n with
  | zero =>
    simp [opZPoly_one, Polynomial.smul_eq_C_mul]
  | succ m =>
    have hz_orig := hz
    rw [show (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega] at hz
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast, Nat.add_sub_cancel]
    ext k
    rw [coeff_opZPoly, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hkm : k ≤ m
    · have hk_lt : k < m + 1 := Nat.lt_succ_of_le hkm
      simp only [coeff_pastroPoly, hk_lt.le, Nat.succ_le_of_lt hk_lt, hkm, ite_true]
      have hrec := pastroCoeff_two_term_rec ha hq hb hz_orig hqq hk_lt
      have hrel := pastroCoeff_succ_rel hq hkm hb hz hqq
      rw [show (k : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = (k : ℤ) - m by omega,
        show (k : ℤ) - ((m + 1 : ℕ) : ℤ) = (k : ℤ) - (m + 1) by omega] at hrec
      have h1zk : 1 - a⁻¹ * b * q ^ ((k : ℤ) - m) ≠ 0 := by
        rw [mul_zpow_sub a b hq m k]
        exact one_sub_mul_pow_ne_zero_of_qPochhammer hz hk_lt
      have h1qk1 : 1 - q ^ (k + 1) ≠ 0 := by
        simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer hqq hk_lt
      have h1qm1 : 1 - q ^ (m + 1) ≠ 0 := by
        simpa [pow_succ'] using one_sub_mul_pow_ne_zero_of_qPochhammer hqq (Nat.lt_succ_self m)
      have h1bm : 1 - b * q ^ m ≠ 0 :=
        one_sub_mul_pow_ne_zero_of_qPochhammer hb (Nat.lt_succ_self m)
      have hc1 : (1 - a⁻¹ * b * q ^ ((k : ℤ) - m)) * pastroCoeff a b q (m + 1) (k + 1) =
          ((1 - q ^ ((k : ℤ) - (m + 1))) * (1 - b * q ^ k)) / (1 - q ^ (k + 1)) *
            pastroCoeff a b q (m + 1) k := by
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq h1qk1 (by linear_combination -hrec)
      have hcm : (1 - a⁻¹ * b * q ^ ((k : ℤ) - m)) * pastroCoeff a b q m k =
          ((1 - b * q ^ m) * (1 - q ^ ((k : ℤ) - (m + 1)))) / (1 - q ^ (m + 1)) *
            pastroCoeff a b q (m + 1) k := by
        rw [div_mul_eq_mul_div]
        exact eq_div_of_mul_eq h1qm1 (by linear_combination -hrel)
      apply mul_left_cancel₀ h1zk
      rw [mul_add, mul_add, mul_left_comm _ (q * (1 - (q ^ (k + 1))⁻¹)),
        mul_left_comm _ ((b * q * _ * _) / _), hc1, hcm]
      have hqkm1 : q ^ ((k : ℤ) - (m + 1)) = q ^ k * (q ^ (m + 1))⁻¹ := by
        rw [show (k : ℤ) - (m + 1) = (k : ℤ) - ((m + 1 : ℕ) : ℤ) by omega,
          zpow_sub_eq_mul_inv hq]
      rw [hqkm1, zpow_sub_eq_mul_inv hq k m, zpow_neg, zpow_natCast]
      field_simp [ha, hq, pow_ne_zero k hq, pow_ne_zero (k + 1) hq, pow_ne_zero m hq,
        pow_ne_zero (m + 1) hq, h1qk1, h1qm1, h1bm]
      ring
    · by_cases hkeq : k = m + 1
      · subst hkeq
        simp only [coeff_pastroPoly, le_rfl, Nat.not_succ_le_self, ite_true, ite_false]
        rw [zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero (m + 1) hq]; ring
      · have hgt : m + 1 < k := by omega
        simp only [coeff_pastroPoly, not_le_of_gt hgt,
          show ¬ k + 1 ≤ m + 1 by omega, show ¬ k ≤ m by omega, ite_false]
        ring

/-- Successor specialization of `opZPoly_pastroPoly_eq_rec`, simplifying `((n + 1 : ℤ) - 1)` to
`n` and `(n + 1) - 1` to `n`. -/
theorem opZPoly_pastroPoly_succ_eq_rec {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    opZPoly b q (pastroPoly a b q (n + 1)) =
      (q ^ (-((n + 1 : ℕ) : ℤ)) * (1 - b * q ^ (n + 1))) • pastroPoly a b q (n + 1) +
        ((b * q * (1 - q ^ (-((n + 1 : ℕ) : ℤ))) * (1 - a * q ^ n)) /
          (a * (1 - b * q ^ n))) • pastroPoly a b q n := by
  have hz' : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - ((n + 1 : ℕ) : ℤ))) q (n + 1) ≠ 0 := by
    rwa [show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega]
  have h := opZPoly_pastroPoly_eq_rec ha hq hb hz' hqq
  have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  simpa only [hsub, zpow_natCast, Nat.add_sub_cancel] using h

/-- Degree-basis action of `opYPoly` on `pastroPoly`, deduced from `pastroPoly_gevp` and
`opXPoly_pastroPoly_eq_rec`. -/
theorem opYPoly_pastroPoly_eq_rec {a b q : K} (ha : a ≠ 0) (hb₀ : b ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    opYPoly a b q (pastroPoly a b q n) =
      (-b⁻¹ * (1 - b * q ^ n)) • pastroPoly a b q (n + 1) +
        (-b⁻¹ * q ^ (n + 1) * (1 - a⁻¹ * b * q ^ (-(n : ℤ)))) • pastroPoly a b q n := by
  rw [pastroPoly_gevp ha hb₀ hq (qPochhammer_ne_zero_of_le hb (Nat.le_succ n))
      (qPochhammer_shift_z_ne_zero hq hz) (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)),
    opXPoly_pastroPoly_eq_rec ha hq hb hz hqq, pastroEigenvalue_def,
    smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero n hq]
  · congr 1
    rw [pow_succ]; ring

/-! ### 3. Relation $Z P_n = x^{-1} X P_n$ -/

/-- Polynomial form of $Z P_n = x^{-1} X P_n$: multiplying `opZPoly b q (pastroPoly a b q n)` by
`Polynomial.X` yields `opXPoly b q (pastroPoly a b q n)`. -/
theorem X_mul_opZPoly_pastroPoly (a b q : K) (n : ℕ) :
    Polynomial.X * opZPoly b q (pastroPoly a b q n) = opXPoly b q (pastroPoly a b q n) :=
  X_mul_opZPoly b q (pastroPoly a b q n)

/-- Pointwise evaluation form of $Z P_n(x) = x^{-1} X P_n(x)$ at any nonzero `x : K`. -/
theorem eval_opZPoly_pastroPoly_eq_inv_mul_opXPoly (a b q : K) (n : ℕ) {x : K} (hx : x ≠ 0) :
    (opZPoly b q (pastroPoly a b q n)).eval x =
      x⁻¹ * (opXPoly b q (pastroPoly a b q n)).eval x := by
  have h := congrArg (Polynomial.eval x) (X_mul_opZPoly_pastroPoly a b q n)
  rw [Polynomial.eval_mul, Polynomial.eval_X] at h
  rw [← h, inv_mul_cancel_left₀ hx]

/-! ### 4. Three-Term Laurent-Biorthogonal Recurrence -/

/-- First three-term recurrence coefficient
$\mu_n^{(1)} = -\frac{q (b - a q^n)}{a (1 - b q^n)}$ of the Pastro polynomials. -/
def pastroMu₁ (a b q : K) (n : ℕ) : K := -(q * (b - a * q ^ n)) / (a * (1 - b * q ^ n))

/-- Unfolding identity for `pastroMu₁`. -/
theorem pastroMu₁_def (a b q : K) (n : ℕ) :
    pastroMu₁ a b q n = -(q * (b - a * q ^ n)) / (a * (1 - b * q ^ n)) := by
  rfl

/-- At degree `0`, `pastroMu₁ a b q 0 = -(q * (b - a)) / (a * (1 - b))`. -/
@[simp, grind =]
theorem pastroMu₁_zero (a b q : K) :
    pastroMu₁ a b q 0 = -(q * (b - a)) / (a * (1 - b)) := by
  simp [pastroMu₁_def]

/-- Second three-term recurrence coefficient
$\mu_n^{(2)} = -\frac{b q (1 - q^n)(1 - a q^{n-1})}{a (1 - b q^n)(1 - b q^{n-1})}$
of the Pastro polynomials. -/
def pastroMu₂ (a b q : K) (n : ℕ) : K :=
  -(b * q * (1 - q ^ n) * (1 - a * q ^ ((n : ℤ) - 1))) /
    (a * (1 - b * q ^ n) * (1 - b * q ^ ((n : ℤ) - 1)))

/-- Unfolding identity for `pastroMu₂`. -/
theorem pastroMu₂_def (a b q : K) (n : ℕ) :
    pastroMu₂ a b q n =
      -(b * q * (1 - q ^ n) * (1 - a * q ^ ((n : ℤ) - 1))) /
        (a * (1 - b * q ^ n) * (1 - b * q ^ ((n : ℤ) - 1))) := by
  rfl

/-- At degree `0`, `pastroMu₂ a b q 0` vanishes identically. -/
@[simp, grind =]
theorem pastroMu₂_zero (a b q : K) : pastroMu₂ a b q 0 = 0 := by
  simp [pastroMu₂_def]

/-- Explicit successor formula for `pastroMu₂` with natural-number exponents. -/
theorem pastroMu₂_succ (a b q : K) (m : ℕ) :
    pastroMu₂ a b q (m + 1) =
      -(b * q * (1 - q ^ (m + 1)) * (1 - a * q ^ m)) /
        (a * (1 - b * q ^ (m + 1)) * (1 - b * q ^ m)) := by
  rw [pastroMu₂_def]
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hsub, zpow_natCast]

/-- Three-term Laurent-biorthogonal recurrence satisfied by the Pastro polynomials:
$P_{n+1}(X) + \mu_n^{(1)} P_n(X) = X (P_n(X) + \mu_n^{(2)} P_{n-1}(X))$. -/
theorem pastroPoly_three_term_rec {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    pastroPoly a b q (n + 1) + Polynomial.C (pastroMu₁ a b q n) * pastroPoly a b q n =
      Polynomial.X *
        (pastroPoly a b q n + Polynomial.C (pastroMu₂ a b q n) * pastroPoly a b q (n - 1)) := by
  have hX := opXPoly_pastroPoly_eq_rec ha hq hb hz hqq
  have hZ := opZPoly_pastroPoly_eq_rec ha hq (qPochhammer_ne_zero_of_le hb (Nat.le_succ n))
    (qPochhammer_shift_z_ne_zero hq hz) (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n))
  have hXZ := X_mul_opZPoly_pastroPoly a b q n
  rw [hX, hZ] at hXZ
  have h1bn : 1 - b * q ^ n ≠ 0 :=
    one_sub_mul_pow_ne_zero_of_qPochhammer hb (Nat.lt_succ_self n)
  set c₀ : K := q ^ (-(n : ℤ)) * (1 - b * q ^ n)
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (zpow_ne_zero (-(n : ℤ)) hq) h1bn
  have hμ₁ : c₀⁻¹ * (q * (1 - a⁻¹ * b * q ^ (-(n : ℤ)))) = pastroMu₁ a b q n := by
    dsimp only [c₀]
    rw [pastroMu₁_def, zpow_neg, zpow_natCast]
    field_simp [ha, pow_ne_zero n hq, h1bn]
    ring
  have hμ₂ :
      c₀⁻¹ * ((b * q * (1 - q ^ (-(n : ℤ))) * (1 - a * q ^ ((n : ℤ) - 1))) /
        (a * (1 - b * q ^ ((n : ℤ) - 1)))) = pastroMu₂ a b q n := by
    cases n with
    | zero => simp
    | succ m =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have h1bm : 1 - b * q ^ m ≠ 0 :=
        one_sub_mul_pow_ne_zero_of_qPochhammer hb (Nat.lt_succ_of_lt (Nat.lt_succ_self m))
      dsimp only [c₀]
      rw [pastroMu₂_succ, hsub, zpow_natCast, zpow_neg, zpow_natCast]
      field_simp [ha, pow_ne_zero (m + 1) hq, h1bn, h1bm]
      ring
  have hscaled := congrArg (fun p : Polynomial K ↦ c₀⁻¹ • p) hXZ.symm
  simp only [Polynomial.smul_eq_C_mul] at hscaled
  calc
    pastroPoly a b q (n + 1) + Polynomial.C (pastroMu₁ a b q n) * pastroPoly a b q n
      = Polynomial.C c₀⁻¹ *
          (Polynomial.C c₀ * pastroPoly a b q (n + 1) +
            Polynomial.C (q * (1 - a⁻¹ * b * q ^ (-(n : ℤ)))) * pastroPoly a b q n) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc₀,
          map_one, one_mul, hμ₁]
    _ = Polynomial.C c₀⁻¹ *
          (Polynomial.X *
            (Polynomial.C c₀ * pastroPoly a b q n +
              Polynomial.C ((b * q * (1 - q ^ (-(n : ℤ))) * (1 - a * q ^ ((n : ℤ) - 1))) /
                (a * (1 - b * q ^ ((n : ℤ) - 1)))) * pastroPoly a b q (n - 1))) := hscaled
    _ = Polynomial.X *
          (pastroPoly a b q n + Polynomial.C (pastroMu₂ a b q n) * pastroPoly a b q (n - 1)) := by
        rw [mul_left_comm, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
          inv_mul_cancel₀ hc₀, map_one, one_mul, hμ₂]

/-- Successor specialization of `pastroPoly_three_term_rec` matching the index convention of
Baxter's three-term recurrence system. -/
theorem pastroPoly_three_term_rec_succ {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 2) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-((n + 1 : ℕ) : ℤ))) q (n + 2) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 2) ≠ 0) :
    pastroPoly a b q (n + 2) + Polynomial.C (pastroMu₁ a b q (n + 1)) * pastroPoly a b q (n + 1) =
      Polynomial.X *
        (pastroPoly a b q (n + 1) +
          Polynomial.C (pastroMu₂ a b q (n + 1)) * pastroPoly a b q n) := by
  simpa only [Nat.add_sub_cancel] using pastroPoly_three_term_rec ha hq hb hz hqq

/-- Pointwise evaluation of the three-term Laurent-biorthogonal recurrence for `pastroPoly` at
any `z : K`. -/
theorem eval_pastroPoly_three_term_rec {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (z : K) :
    (pastroPoly a b q (n + 1)).eval z + pastroMu₁ a b q n * (pastroPoly a b q n).eval z =
      z * ((pastroPoly a b q n).eval z +
        pastroMu₂ a b q n * (pastroPoly a b q (n - 1)).eval z) := by
  have h := congrArg (Polynomial.eval z) (pastroPoly_three_term_rec ha hq hb hz hqq)
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] using h

/-! ### 5. Degree-Index Operators $X_{\mathrm{deg}}, Z_{\mathrm{deg}}$ and Recurrence GEVP -/

/-- Degree-index linear operator $X_{\mathrm{deg}}$ acting on degree-indexed sequences `u : ℕ → K`
by the bidiagonal recurrence coefficients of $X$ on the Pastro polynomial basis. -/
def degOpX (a b q : K) : Module.End K (ℕ → K) where
  toFun u n :=
    q ^ (-(n : ℤ)) * (1 - b * q ^ n) * u (n + 1) +
      q * (1 - a⁻¹ * b * q ^ (-(n : ℤ))) * u n
  map_add' u v := by ext n; simp [mul_add, add_add_add_comm]
  map_smul' c u := by ext n; simp [mul_left_comm, mul_add]

/-- Pointwise function definition of `degOpX`. -/
theorem degOpX_def (a b q : K) (u : ℕ → K) :
    degOpX a b q u = fun n : ℕ ↦
      q ^ (-(n : ℤ)) * (1 - b * q ^ n) * u (n + 1) +
        q * (1 - a⁻¹ * b * q ^ (-(n : ℤ))) * u n := by
  rfl

/-- Evaluation of `degOpX a b q u` at degree `n : ℕ`. -/
@[simp, grind =]
theorem degOpX_apply (a b q : K) (u : ℕ → K) (n : ℕ) :
    degOpX a b q u n =
      q ^ (-(n : ℤ)) * (1 - b * q ^ n) * u (n + 1) +
        q * (1 - a⁻¹ * b * q ^ (-(n : ℤ))) * u n := by
  rfl

/-- Degree-index linear operator $Z_{\mathrm{deg}}$ acting on degree-indexed sequences `u : ℕ → K`
by the bidiagonal recurrence coefficients of $Z$ on the Pastro polynomial basis. -/
def degOpZ (a b q : K) : Module.End K (ℕ → K) where
  toFun u n :=
    q ^ (-(n : ℤ)) * (1 - b * q ^ n) * u n +
      ((b * q * (1 - q ^ (-(n : ℤ))) * (1 - a * q ^ ((n : ℤ) - 1))) /
        (a * (1 - b * q ^ ((n : ℤ) - 1)))) * u (n - 1)
  map_add' u v := by ext n; simp [mul_add, add_add_add_comm]
  map_smul' c u := by ext n; simp [mul_left_comm, mul_add]

/-- Pointwise function definition of `degOpZ`. -/
theorem degOpZ_def (a b q : K) (u : ℕ → K) :
    degOpZ a b q u = fun n : ℕ ↦
      q ^ (-(n : ℤ)) * (1 - b * q ^ n) * u n +
        ((b * q * (1 - q ^ (-(n : ℤ))) * (1 - a * q ^ ((n : ℤ) - 1))) /
          (a * (1 - b * q ^ ((n : ℤ) - 1)))) * u (n - 1) := by
  rfl

/-- Evaluation of `degOpZ a b q u` at degree `n : ℕ`. -/
@[simp, grind =]
theorem degOpZ_apply (a b q : K) (u : ℕ → K) (n : ℕ) :
    degOpZ a b q u n =
      q ^ (-(n : ℤ)) * (1 - b * q ^ n) * u n +
        ((b * q * (1 - q ^ (-(n : ℤ))) * (1 - a * q ^ ((n : ℤ) - 1))) /
          (a * (1 - b * q ^ ((n : ℤ) - 1)))) * u (n - 1) := by
  rfl

/-- The degree-index operator `degOpX` acting on the sequence `n ↦ (pastroPoly a b q n).eval x`
agrees with evaluating `opXPoly b q (pastroPoly a b q n)` at `x`. -/
theorem degOpX_eval_pastroPoly {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (x : K) :
    degOpX a b q (fun m ↦ (pastroPoly a b q m).eval x) n =
      (opXPoly b q (pastroPoly a b q n)).eval x := by
  have h := congrArg (Polynomial.eval x) (opXPoly_pastroPoly_eq_rec ha hq hb hz hqq)
  simpa only [degOpX_apply, Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul] using h.symm

/-- The degree-index operator `degOpZ` acting on the sequence `n ↦ (pastroPoly a b q n).eval x`
agrees with evaluating `opZPoly b q (pastroPoly a b q n)` at `x`. -/
theorem degOpZ_eval_pastroPoly {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (x : K) :
    degOpZ a b q (fun m ↦ (pastroPoly a b q m).eval x) n =
      (opZPoly b q (pastroPoly a b q n)).eval x := by
  have h := congrArg (Polynomial.eval x) (opZPoly_pastroPoly_eq_rec ha hq hb hz hqq)
  simpa only [degOpZ_apply, Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul] using h.symm

/-- Bispectral intertwining for $X$: the degree-index action `degOpX` on the Pastro sequence
agrees with the variable-side $q$-difference action `opXFun`. -/
theorem degOpX_eval_pastroPoly_eq_opXFun {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (x : K) :
    degOpX a b q (fun m ↦ (pastroPoly a b q m).eval x) n =
      opXFun b q (fun y ↦ (pastroPoly a b q n).eval y) x := by
  rw [degOpX_eval_pastroPoly ha hq hb hz hqq x, eval_opXPoly]

/-- Bispectral intertwining for $Z$: at any nonzero `x : K`, the degree-index action `degOpZ` on
the Pastro sequence agrees with the variable-side $q$-difference action `opZFun`. -/
theorem degOpZ_eval_pastroPoly_eq_opZFun {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) {x : K} (hx : x ≠ 0) :
    degOpZ a b q (fun m ↦ (pastroPoly a b q m).eval x) n =
      opZFun b q (fun y ↦ (pastroPoly a b q n).eval y) x := by
  rw [degOpZ_eval_pastroPoly ha hq hb hz hqq x, eval_opZPoly b q (pastroPoly a b q n) hx]

/-- Bispectral degree-index GEVP for the Pastro polynomials:
$X_{\mathrm{deg}} P_n(x) = x Z_{\mathrm{deg}} P_n(x)$ with eigenvalue $x$. -/
theorem degOpX_eval_pastroPoly_eq_mul_degOpZ {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) (x : K) :
    degOpX a b q (fun m ↦ (pastroPoly a b q m).eval x) n =
      x * degOpZ a b q (fun m ↦ (pastroPoly a b q m).eval x) n := by
  rw [degOpX_eval_pastroPoly ha hq hb hz hqq x,
    degOpZ_eval_pastroPoly ha hq (qPochhammer_ne_zero_of_le hb (Nat.le_succ n))
      (qPochhammer_shift_z_ne_zero hq hz) (qPochhammer_ne_zero_of_le hqq (Nat.le_succ n)) x]
  have h := congrArg (Polynomial.eval x) (X_mul_opZPoly_pastroPoly a b q n)
  simpa only [Polynomial.eval_mul, Polynomial.eval_X] using h.symm

/-- Nonzero-eigenvalue form of the degree-index GEVP:
$Z_{\mathrm{deg}} P_n(x) = x^{-1} X_{\mathrm{deg}} P_n(x)$ for `x ≠ 0`. -/
theorem degOpZ_eval_pastroPoly_eq_inv_mul_degOpX {a b q : K} (ha : a ≠ 0) (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hz : TauCeti.qPochhammer (a⁻¹ * b * q ^ (-(n : ℤ))) q (n + 1) ≠ 0)
    (hqq : TauCeti.qPochhammer q q (n + 1) ≠ 0) {x : K} (hx : x ≠ 0) :
    degOpZ a b q (fun m ↦ (pastroPoly a b q m).eval x) n =
      x⁻¹ * degOpX a b q (fun m ↦ (pastroPoly a b q m).eval x) n := by
  rw [degOpX_eval_pastroPoly_eq_mul_degOpZ ha hq hb hz hqq x, inv_mul_cancel_left₀ hx]

end

end Papers.arxiv_2210_15260
