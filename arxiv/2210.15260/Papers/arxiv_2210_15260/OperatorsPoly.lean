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

public import Papers.arxiv_2210_15260.OperatorsBase

/-!
# Polynomial Subspace Operators and Monomial Actions for Pastro Polynomials

Formalization of the bidiagonal Laurent monomial actions of $(X, Y, Z)$, the restricted
polynomial-subspace $q$-difference operators on `Polynomial K`, embedding and evaluation
intertwining identities, monomial basis actions, and generalized Heun degree bounds under standard
Lean axioms, following Section 2 of V. V. Chea, L. Vinet, M. Zaimi, and A. Zhedanov, *An algebraic
treatment of the Pastro polynomials on the real line* (`main.tex`,
`arXiv:2210.15260v1`).

## Main declarations

* **Laurent monomial actions (`LaurentPolynomial K`)**:
  `Papers.arxiv_2210_15260.opXLaurent_T`, `Papers.arxiv_2210_15260.opYLaurent_T`,
  `Papers.arxiv_2210_15260.opZLaurent_T`.
* **Polynomial subspace operators (`Polynomial K`)**:
  `Papers.arxiv_2210_15260.qShiftPlusPoly`, `Papers.arxiv_2210_15260.qShiftMinusPoly`,
  `Papers.arxiv_2210_15260.toLaurent_qShiftPlusPoly`,
  `Papers.arxiv_2210_15260.toLaurent_qShiftMinusPoly`,
  `Papers.arxiv_2210_15260.opXPoly`, `Papers.arxiv_2210_15260.opYPoly`,
  `Papers.arxiv_2210_15260.opZPoly`, `Papers.arxiv_2210_15260.toLaurent_opXPoly`,
  `Papers.arxiv_2210_15260.toLaurent_opYPoly`, `Papers.arxiv_2210_15260.toLaurent_opZPoly`,
  `Papers.arxiv_2210_15260.X_mul_opZPoly`, `Papers.arxiv_2210_15260.eval_opXPoly`,
  `Papers.arxiv_2210_15260.eval_opYPoly`, `Papers.arxiv_2210_15260.eval_opZPoly`.
* **Polynomial monomial actions and generalized Heun degree bounds**:
  `Papers.arxiv_2210_15260.opXPoly_X_pow`, `Papers.arxiv_2210_15260.opYPoly_X_pow`,
  `Papers.arxiv_2210_15260.opZPoly_one`, `Papers.arxiv_2210_15260.opZPoly_X_pow_succ`,
  `Papers.arxiv_2210_15260.degree_opXPoly_le`, `Papers.arxiv_2210_15260.degree_opYPoly_le`,
  `Papers.arxiv_2210_15260.degree_opZPoly_le`,
  `Papers.arxiv_2210_15260.degree_opZPoly_le_succ`.

## Source correspondence

* `main.tex`:
  - `\label{def X}`: `Papers.arxiv_2210_15260.opXPoly`.
  - `\label{def Y}`: `Papers.arxiv_2210_15260.opYPoly`.
  - `\label{def Z}`: `Papers.arxiv_2210_15260.opZPoly`.
  - `\label{ZX}`: `Papers.arxiv_2210_15260.X_mul_opZPoly`.
  - `\label{act X}`: `Papers.arxiv_2210_15260.opXLaurent_T`,
    `Papers.arxiv_2210_15260.opXPoly_X_pow`,
    `Papers.arxiv_2210_15260.degree_opXPoly_le`.
  - `\label{act Y}`: `Papers.arxiv_2210_15260.opYLaurent_T`,
    `Papers.arxiv_2210_15260.opYPoly_X_pow`,
    `Papers.arxiv_2210_15260.degree_opYPoly_le`.
  - `\label{act Z}`: `Papers.arxiv_2210_15260.opZLaurent_T`,
    `Papers.arxiv_2210_15260.opZPoly_one`,
    `Papers.arxiv_2210_15260.opZPoly_X_pow_succ`,
    `Papers.arxiv_2210_15260.degree_opZPoly_le`,
    `Papers.arxiv_2210_15260.degree_opZPoly_le_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

noncomputable section

variable {K : Type*} [Field K]

/-! ### Laurent monomial actions -/

private lemma laurent_C_add_C_mul_T (r s : K) (n : ℤ) :
    LaurentPolynomial.C r * LaurentPolynomial.T n +
      LaurentPolynomial.C s * LaurentPolynomial.T n =
        LaurentPolynomial.C (r + s) * LaurentPolynomial.T n := by
  rw [← add_mul, ← map_add]

/-- Bidiagonal action of `opXLaurent` on the Laurent monomial `T n`. -/
theorem opXLaurent_T (b q : K) (n : ℤ) :
    opXLaurent b q (LaurentPolynomial.T n) =
      LaurentPolynomial.C (q ^ (-n) - b) * LaurentPolynomial.T (n + 1) +
        LaurentPolynomial.C (q * (1 - q ^ (-n))) * LaurentPolynomial.T n := by
  rw [opXLaurent_apply, qShiftMinusLaurent_T]
  calc
    (LaurentPolynomial.T 1 - LaurentPolynomial.C q) *
          (LaurentPolynomial.C ((q ^ n)⁻¹) * LaurentPolynomial.T n) +
        (LaurentPolynomial.C q - LaurentPolynomial.C b * LaurentPolynomial.T 1) *
          LaurentPolynomial.T n
      = (LaurentPolynomial.C ((q ^ n)⁻¹) * (LaurentPolynomial.T (n + 1)) -
            LaurentPolynomial.C (q * (q ^ n)⁻¹) * LaurentPolynomial.T n) +
          (LaurentPolynomial.C q * LaurentPolynomial.T n -
            LaurentPolynomial.C b * LaurentPolynomial.T (n + 1)) := by
        rw [sub_mul, sub_mul, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc,
          ← mul_assoc, ← map_mul, LaurentPolynomial.mul_T_assoc, add_comm 1 n]
    _ = (LaurentPolynomial.C ((q ^ n)⁻¹) * LaurentPolynomial.T (n + 1) +
          LaurentPolynomial.C (-b) * LaurentPolynomial.T (n + 1)) +
        (LaurentPolynomial.C q * LaurentPolynomial.T n +
          LaurentPolynomial.C (-(q * (q ^ n)⁻¹)) * LaurentPolynomial.T n) := by
        simp only [sub_eq_add_neg, ← neg_mul, ← map_neg]
        abel
    _ = LaurentPolynomial.C (q ^ (-n) - b) * LaurentPolynomial.T (n + 1) +
          LaurentPolynomial.C (q * (1 - q ^ (-n))) * LaurentPolynomial.T n := by
        rw [laurent_C_add_C_mul_T, laurent_C_add_C_mul_T, zpow_neg]
        have h1 : (q ^ n)⁻¹ + -b = (q ^ n)⁻¹ - b := by ring
        have h2 : q + -(q * (q ^ n)⁻¹) = q * (1 - (q ^ n)⁻¹) := by ring
        rw [h1, h2]

/-- Bidiagonal action of `opYLaurent` on the Laurent monomial `T n`. -/
theorem opYLaurent_T (a b q : K) (n : ℤ) :
    opYLaurent a b q (LaurentPolynomial.T n) =
      LaurentPolynomial.C (q ^ n - b⁻¹) * LaurentPolynomial.T (n + 1) +
        LaurentPolynomial.C (a⁻¹ * q * (1 - q ^ n)) * LaurentPolynomial.T n := by
  rw [opYLaurent_apply, qShiftPlusLaurent_T]
  calc
    (LaurentPolynomial.T 1 - LaurentPolynomial.C (a⁻¹ * q)) *
          (LaurentPolynomial.C (q ^ n) * LaurentPolynomial.T n) +
        (LaurentPolynomial.C (a⁻¹ * q) - LaurentPolynomial.C b⁻¹ * LaurentPolynomial.T 1) *
          LaurentPolynomial.T n
      = (LaurentPolynomial.C (q ^ n) * LaurentPolynomial.T (n + 1) -
            LaurentPolynomial.C (a⁻¹ * q * q ^ n) * LaurentPolynomial.T n) +
          (LaurentPolynomial.C (a⁻¹ * q) * LaurentPolynomial.T n -
            LaurentPolynomial.C b⁻¹ * LaurentPolynomial.T (n + 1)) := by
        rw [sub_mul, sub_mul, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc,
          ← mul_assoc, ← map_mul, LaurentPolynomial.mul_T_assoc, add_comm 1 n]
    _ = (LaurentPolynomial.C (q ^ n) * LaurentPolynomial.T (n + 1) +
          LaurentPolynomial.C (-b⁻¹) * LaurentPolynomial.T (n + 1)) +
        (LaurentPolynomial.C (a⁻¹ * q) * LaurentPolynomial.T n +
          LaurentPolynomial.C (-(a⁻¹ * q * q ^ n)) * LaurentPolynomial.T n) := by
        simp only [sub_eq_add_neg, ← neg_mul, ← map_neg]
        abel
    _ = LaurentPolynomial.C (q ^ n - b⁻¹) * LaurentPolynomial.T (n + 1) +
          LaurentPolynomial.C (a⁻¹ * q * (1 - q ^ n)) * LaurentPolynomial.T n := by
        rw [laurent_C_add_C_mul_T, laurent_C_add_C_mul_T]
        have h1 : q ^ n + -b⁻¹ = q ^ n - b⁻¹ := by ring
        have h2 : a⁻¹ * q + -(a⁻¹ * q * q ^ n) = a⁻¹ * q * (1 - q ^ n) := by ring
        rw [h1, h2]

/-- Bidiagonal action of `opZLaurent` on the Laurent monomial `T n`. -/
theorem opZLaurent_T (b q : K) (n : ℤ) :
    opZLaurent b q (LaurentPolynomial.T n) =
      LaurentPolynomial.C (q ^ (-n) - b) * LaurentPolynomial.T n +
        LaurentPolynomial.C (q * (1 - q ^ (-n))) * LaurentPolynomial.T (n - 1) := by
  rw [opZLaurent_apply_eq_T_neg_one_mul_opXLaurent, opXLaurent_T, mul_add,
    LaurentPolynomial.T_mul, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc,
    LaurentPolynomial.mul_T_assoc, add_neg_cancel_right, ← sub_eq_add_neg]

/-! ### Polynomial subspace operators on `Polynomial K` -/

/-- The forward $q$-shift `K`-linear endomorphism on `Polynomial K`, mapping
$p(X) \mapsto p(q X)$. -/
def qShiftPlusPoly (q : K) : Module.End K (Polynomial K) where
  toFun p := p.comp (Polynomial.C q * Polynomial.X)
  map_add' _ _ := Polynomial.add_comp
  map_smul' c p := by
    rw [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.smul_eq_C_mul]

/-- Unfolding identity for `qShiftPlusPoly`. -/
theorem qShiftPlusPoly_def (q : K) (p : Polynomial K) :
    qShiftPlusPoly q p = p.comp (Polynomial.C q * Polynomial.X) :=
  rfl

/-- Composition formula for `qShiftPlusPoly` on `p : Polynomial K`. -/
theorem qShiftPlusPoly_apply (q : K) (p : Polynomial K) :
    qShiftPlusPoly q p = p.comp (Polynomial.C q * Polynomial.X) :=
  rfl

/-- Action of `qShiftPlusPoly` on a constant polynomial `C r`. -/
@[simp, grind =]
theorem qShiftPlusPoly_C (q r : K) :
    qShiftPlusPoly q (Polynomial.C r) = Polynomial.C r :=
  Polynomial.C_comp

/-- Action of `qShiftPlusPoly` on `Polynomial.X`. -/
@[simp, grind =]
theorem qShiftPlusPoly_X (q : K) :
    qShiftPlusPoly q Polynomial.X = Polynomial.C q * Polynomial.X :=
  Polynomial.X_comp

/-- Action of `qShiftPlusPoly` on a monomial power `X ^ n`. -/
@[simp, grind =]
theorem qShiftPlusPoly_X_pow (q : K) (n : ℕ) :
    qShiftPlusPoly q (Polynomial.X ^ n) = Polynomial.C (q ^ n) * Polynomial.X ^ n := by
  rw [qShiftPlusPoly_apply, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow]

/-- Evaluating `qShiftPlusPoly q p` at `x` yields `p.eval (q * x)`. -/
@[simp, grind =]
theorem eval_qShiftPlusPoly (q : K) (p : Polynomial K) (x : K) :
    (qShiftPlusPoly q p).eval x = p.eval (q * x) := by
  simp [qShiftPlusPoly_apply]

/-- Embedding `qShiftPlusPoly` into `LaurentPolynomial K` agrees with `qShiftPlusLaurent`. -/
theorem toLaurent_qShiftPlusPoly (q : K) (p : Polynomial K) :
    (qShiftPlusPoly q p).toLaurent = qShiftPlusLaurent q p.toLaurent :=
  (qShiftPlusLaurent_toLaurent q p).symm

/-- The backward $q$-shift `K`-linear endomorphism on `Polynomial K`, mapping
$p(X) \mapsto p(q^{-1} X)$. -/
def qShiftMinusPoly (q : K) : Module.End K (Polynomial K) where
  toFun p := p.comp (Polynomial.C q⁻¹ * Polynomial.X)
  map_add' _ _ := Polynomial.add_comp
  map_smul' c p := by
    rw [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.smul_eq_C_mul]

/-- Unfolding identity for `qShiftMinusPoly`. -/
theorem qShiftMinusPoly_def (q : K) (p : Polynomial K) :
    qShiftMinusPoly q p = p.comp (Polynomial.C q⁻¹ * Polynomial.X) :=
  rfl

/-- Composition formula for `qShiftMinusPoly` on `p : Polynomial K`. -/
theorem qShiftMinusPoly_apply (q : K) (p : Polynomial K) :
    qShiftMinusPoly q p = p.comp (Polynomial.C q⁻¹ * Polynomial.X) :=
  rfl

/-- Action of `qShiftMinusPoly` on a constant polynomial `C r`. -/
@[simp, grind =]
theorem qShiftMinusPoly_C (q r : K) :
    qShiftMinusPoly q (Polynomial.C r) = Polynomial.C r :=
  Polynomial.C_comp

/-- Action of `qShiftMinusPoly` on `Polynomial.X`. -/
@[simp, grind =]
theorem qShiftMinusPoly_X (q : K) :
    qShiftMinusPoly q Polynomial.X = Polynomial.C q⁻¹ * Polynomial.X :=
  Polynomial.X_comp

/-- Action of `qShiftMinusPoly` on a monomial power `X ^ n`. -/
@[simp, grind =]
theorem qShiftMinusPoly_X_pow (q : K) (n : ℕ) :
    qShiftMinusPoly q (Polynomial.X ^ n) = Polynomial.C ((q ^ n)⁻¹) * Polynomial.X ^ n := by
  rw [qShiftMinusPoly_apply, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow, inv_pow]

/-- Evaluating `qShiftMinusPoly q p` at `x` yields `p.eval (q⁻¹ * x)`. -/
@[simp, grind =]
theorem eval_qShiftMinusPoly (q : K) (p : Polynomial K) (x : K) :
    (qShiftMinusPoly q p).eval x = p.eval (q⁻¹ * x) := by
  simp [qShiftMinusPoly_apply]

/-- Embedding `qShiftMinusPoly` into `LaurentPolynomial K` agrees with `qShiftMinusLaurent`. -/
theorem toLaurent_qShiftMinusPoly (q : K) (p : Polynomial K) :
    (qShiftMinusPoly q p).toLaurent = qShiftMinusLaurent q p.toLaurent :=
  (qShiftMinusLaurent_toLaurent q p).symm

/-- The $q$-difference operator $X = (X - q) T^- + (q - b X) \mathcal{I}$ restricted to the
polynomial subspace `Polynomial K`. -/
def opXPoly (b q : K) : Module.End K (Polynomial K) where
  toFun p :=
    (Polynomial.X - Polynomial.C q) * qShiftMinusPoly q p +
      (Polynomial.C q - Polynomial.C b * Polynomial.X) * p
  map_add' p₁ p₂ := by simp only [map_add, mul_add, add_add_add_comm]
  map_smul' c p := by
    rw [RingHom.id_apply, map_smul]
    simp only [Polynomial.smul_eq_C_mul]
    ring

/-- Unfolding identity for `opXPoly`. -/
theorem opXPoly_def (b q : K) (p : Polynomial K) :
    opXPoly b q p =
      (Polynomial.X - Polynomial.C q) * qShiftMinusPoly q p +
        (Polynomial.C q - Polynomial.C b * Polynomial.X) * p :=
  rfl

/-- Evaluation formula for `opXPoly` on `p : Polynomial K`. -/
@[grind =]
theorem opXPoly_apply (b q : K) (p : Polynomial K) :
    opXPoly b q p =
      (Polynomial.X - Polynomial.C q) * qShiftMinusPoly q p +
        (Polynomial.C q - Polynomial.C b * Polynomial.X) * p :=
  rfl

/-- The $q$-difference operator
$Y = (X - a^{-1} q) T^+ + (a^{-1} q - b^{-1} X) \mathcal{I}$ restricted to the polynomial
subspace `Polynomial K`. -/
def opYPoly (a b q : K) : Module.End K (Polynomial K) where
  toFun p :=
    (Polynomial.X - Polynomial.C (a⁻¹ * q)) * qShiftPlusPoly q p +
      (Polynomial.C (a⁻¹ * q) - Polynomial.C b⁻¹ * Polynomial.X) * p
  map_add' p₁ p₂ := by simp only [map_add, mul_add, add_add_add_comm]
  map_smul' c p := by
    rw [RingHom.id_apply, map_smul]
    simp only [Polynomial.smul_eq_C_mul]
    ring

/-- Unfolding identity for `opYPoly`. -/
theorem opYPoly_def (a b q : K) (p : Polynomial K) :
    opYPoly a b q p =
      (Polynomial.X - Polynomial.C (a⁻¹ * q)) * qShiftPlusPoly q p +
        (Polynomial.C (a⁻¹ * q) - Polynomial.C b⁻¹ * Polynomial.X) * p :=
  rfl

/-- Evaluation formula for `opYPoly` on `p : Polynomial K`. -/
@[grind =]
theorem opYPoly_apply (a b q : K) (p : Polynomial K) :
    opYPoly a b q p =
      (Polynomial.X - Polynomial.C (a⁻¹ * q)) * qShiftPlusPoly q p +
        (Polynomial.C (a⁻¹ * q) - Polynomial.C b⁻¹ * Polynomial.X) * p :=
  rfl

private lemma trunc_smul (c : K) (f : LaurentPolynomial K) :
    LaurentPolynomial.trunc (c • f) = c • LaurentPolynomial.trunc f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [smul_add, map_add, map_add, smul_add, hp₁, hp₂]
  | C_mul_T n r =>
    rw [LaurentPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, LaurentPolynomial.trunc_C_mul_T,
      LaurentPolynomial.trunc_C_mul_T]
    split_ifs <;> simp [Polynomial.smul_monomial]

private lemma toLaurent_smul (c : K) (p : Polynomial K) :
    (c • p).toLaurent = c • p.toLaurent := by
  rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.toLaurent_C, LaurentPolynomial.smul_eq_C_mul]

/-- The $q$-difference operator $Z = (1 - q X^{-1}) T^- + (q X^{-1} - b) \mathcal{I}$ restricted
to `Polynomial K`. Since the negative-degree term cancels on constant polynomials, this preserves
polynomials unconditionally. -/
def opZPoly (b q : K) : Module.End K (Polynomial K) where
  toFun p := LaurentPolynomial.trunc (opZLaurent b q p.toLaurent)
  map_add' p₁ p₂ := by simp only [map_add]
  map_smul' c p := by rw [RingHom.id_apply, toLaurent_smul, map_smul, trunc_smul]

/-- Unfolding identity for `opZPoly`. -/
theorem opZPoly_def (b q : K) (p : Polynomial K) :
    opZPoly b q p = LaurentPolynomial.trunc (opZLaurent b q p.toLaurent) :=
  rfl

/-- Evaluation formula for `opZPoly` on `p : Polynomial K`. -/
@[grind =]
theorem opZPoly_apply (b q : K) (p : Polynomial K) :
    opZPoly b q p = LaurentPolynomial.trunc (opZLaurent b q p.toLaurent) :=
  rfl

/-- Embedding `opXPoly` into `LaurentPolynomial K` intertwines with `opXLaurent`. -/
@[simp, grind =]
theorem toLaurent_opXPoly (b q : K) (p : Polynomial K) :
    (opXPoly b q p).toLaurent = opXLaurent b q p.toLaurent := by
  simp [opXPoly_apply, opXLaurent_apply, qShiftMinusPoly_apply]

/-- Embedding `opYPoly` into `LaurentPolynomial K` intertwines with `opYLaurent`. -/
@[simp, grind =]
theorem toLaurent_opYPoly (a b q : K) (p : Polynomial K) :
    (opYPoly a b q p).toLaurent = opYLaurent a b q p.toLaurent := by
  simp [opYPoly_apply, opYLaurent_apply, qShiftPlusPoly_apply]

/-- Embedding `opZPoly` into `LaurentPolynomial K` intertwines unconditionally with
`opZLaurent`, confirming that `opZLaurent` preserves the subspace of ordinary polynomials. -/
@[simp, grind =]
theorem toLaurent_opZPoly (b q : K) (p : Polynomial K) :
    (opZPoly b q p).toLaurent = opZLaurent b q p.toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, map_add, map_add]
  | monomial n r =>
    have hmon : Polynomial.monomial n r = r • (Polynomial.X ^ n : Polynomial K) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hmon, map_smul, toLaurent_smul, toLaurent_smul, map_smul]
    congr 1
    cases n with
    | zero =>
      have hz : opZLaurent b q (Polynomial.X ^ 0 : Polynomial K).toLaurent =
          (Polynomial.C (1 - b)).toLaurent := by
        rw [Polynomial.toLaurent_X_pow, Nat.cast_zero, opZLaurent_T]
        simp
      rw [opZPoly_apply, hz, Polynomial.trunc_toLaurent]
    | succ m =>
      have hz : opZLaurent b q (Polynomial.X ^ (m + 1) : Polynomial K).toLaurent =
          (Polynomial.C ((q ^ (m + 1))⁻¹ - b) * Polynomial.X ^ (m + 1) +
            Polynomial.C (q * (1 - (q ^ (m + 1))⁻¹)) * Polynomial.X ^ m).toLaurent := by
        rw [Polynomial.toLaurent_X_pow, opZLaurent_T, zpow_neg, zpow_natCast]
        have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hm]
        simp
      rw [opZPoly_apply, hz, Polynomial.trunc_toLaurent]

/-- On `Polynomial K`, multiplying `opZPoly b q p` by `Polynomial.X` recovers `opXPoly b q p`. -/
theorem X_mul_opZPoly (b q : K) (p : Polynomial K) :
    Polynomial.X * opZPoly b q p = opXPoly b q p := by
  apply Polynomial.toLaurent_injective
  rw [map_mul, Polynomial.toLaurent_X, toLaurent_opZPoly, toLaurent_opXPoly,
    opZLaurent_apply_eq_T_neg_one_mul_opXLaurent, ← mul_assoc, ← LaurentPolynomial.T_add,
    add_neg_cancel, LaurentPolynomial.T_zero, one_mul]

/-- Polynomial evaluation intertwines `opXPoly` with `opXFun` at every `x : K`. -/
@[simp, grind =]
theorem eval_opXPoly (b q : K) (p : Polynomial K) (x : K) :
    (opXPoly b q p).eval x = opXFun b q (fun y ↦ p.eval y) x := by
  simp [opXPoly_apply]

/-- Polynomial evaluation intertwines `opYPoly` with `opYFun` at every `x : K`. -/
@[simp, grind =]
theorem eval_opYPoly (a b q : K) (p : Polynomial K) (x : K) :
    (opYPoly a b q p).eval x = opYFun a b q (fun y ↦ p.eval y) x := by
  simp [opYPoly_apply]

/-- At any nonzero `x : K`, polynomial evaluation intertwines `opZPoly` with `opZFun`. -/
theorem eval_opZPoly (b q : K) (p : Polynomial K) {x : K} (hx : x ≠ 0) :
    (opZPoly b q p).eval x = opZFun b q (fun y ↦ p.eval y) x := by
  rw [← evalLaurent_toLaurent, toLaurent_opZPoly, evalLaurent_opZLaurent b q p.toLaurent hx]
  simp only [evalLaurent_toLaurent]

/-- Bidiagonal action of `opXPoly` on the monomial `X ^ n`. -/
theorem opXPoly_X_pow (b q : K) (n : ℕ) :
    opXPoly b q (Polynomial.X ^ n) =
      Polynomial.C ((q ^ n)⁻¹ - b) * Polynomial.X ^ (n + 1) +
        Polynomial.C (q * (1 - (q ^ n)⁻¹)) * Polynomial.X ^ n := by
  apply Polynomial.toLaurent_injective
  rw [toLaurent_opXPoly, Polynomial.toLaurent_X_pow, opXLaurent_T, zpow_neg, zpow_natCast]
  simp [Nat.cast_add]

/-- Bidiagonal action of `opYPoly` on the monomial `X ^ n`. -/
theorem opYPoly_X_pow (a b q : K) (n : ℕ) :
    opYPoly a b q (Polynomial.X ^ n) =
      Polynomial.C (q ^ n - b⁻¹) * Polynomial.X ^ (n + 1) +
        Polynomial.C (a⁻¹ * q * (1 - q ^ n)) * Polynomial.X ^ n := by
  apply Polynomial.toLaurent_injective
  rw [toLaurent_opYPoly, Polynomial.toLaurent_X_pow, opYLaurent_T, zpow_natCast]
  simp [Nat.cast_add]

/-- Action of `opZPoly` on the constant polynomial `1`. -/
theorem opZPoly_one (b q : K) : opZPoly b q 1 = Polynomial.C (1 - b) := by
  apply Polynomial.toLaurent_injective
  rw [toLaurent_opZPoly, Polynomial.toLaurent_one, ← LaurentPolynomial.T_zero, opZLaurent_T]
  simp

/-- Bidiagonal action of `opZPoly` on the positive-degree monomial `X ^ (n + 1)`. -/
theorem opZPoly_X_pow_succ (b q : K) (n : ℕ) :
    opZPoly b q (Polynomial.X ^ (n + 1)) =
      Polynomial.C ((q ^ (n + 1))⁻¹ - b) * Polynomial.X ^ (n + 1) +
        Polynomial.C (q * (1 - (q ^ (n + 1))⁻¹)) * Polynomial.X ^ n := by
  apply Polynomial.toLaurent_injective
  rw [toLaurent_opZPoly, Polynomial.toLaurent_X_pow, opZLaurent_T, zpow_neg, zpow_natCast]
  have hn : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [hn]
  simp

private lemma coeff_qShiftPlusPoly (c : K) (p : Polynomial K) (k : ℕ) :
    (qShiftPlusPoly c p).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]
  | monomial n r =>
    have hmon : Polynomial.monomial n r = r • (Polynomial.X ^ n : Polynomial K) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hmon, map_smul, qShiftPlusPoly_X_pow, AddMonoidAlgebra.coeff_smul_apply,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring

private lemma degree_qShiftPlusPoly_le (c : K) (p : Polynomial K) :
    (qShiftPlusPoly c p).degree ≤ p.degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [coeff_qShiftPlusPoly, Polynomial.coeff_eq_zero_of_degree_lt hk, zero_mul]

private lemma degree_linear_qShift_le (u v c : K) (p : Polynomial K) :
    ((Polynomial.X - Polynomial.C u) * qShiftPlusPoly c p +
      (Polynomial.C u - Polynomial.C v * Polynomial.X) * p).degree ≤ p.degree + 1 := by
  have h1 : (Polynomial.X - Polynomial.C u).degree ≤ 1 :=
    (Polynomial.degree_sub_le _ _).trans (max_le Polynomial.degree_X_le
      (Polynomial.degree_C_le.trans zero_le_one))
  have hvx : (Polynomial.C v * Polynomial.X).degree ≤ 1 :=
    (Polynomial.degree_mul_le _ _).trans (by
      simpa using add_le_add (Polynomial.degree_C_le (a := v)) (Polynomial.degree_X_le (R := K)))
  have h2 : (Polynomial.C u - Polynomial.C v * Polynomial.X).degree ≤ 1 :=
    (Polynomial.degree_sub_le _ _).trans (max_le (Polynomial.degree_C_le.trans zero_le_one) hvx)
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [add_comm p.degree 1]
    exact add_le_add h1 (degree_qShiftPlusPoly_le c p)
  · refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [add_comm p.degree 1]
    exact add_le_add h2 le_rfl

/-- Generalized Heun degree bound for `opXPoly`: `opXPoly b q` raises polynomial degree by at
most `1`. -/
theorem degree_opXPoly_le (b q : K) (p : Polynomial K) :
    (opXPoly b q p).degree ≤ p.degree + 1 :=
  degree_linear_qShift_le q b q⁻¹ p

/-- Generalized Heun degree bound for `opYPoly`: `opYPoly a b q` raises polynomial degree by at
most `1`. -/
theorem degree_opYPoly_le (a b q : K) (p : Polynomial K) :
    (opYPoly a b q p).degree ≤ p.degree + 1 :=
  degree_linear_qShift_le (a⁻¹ * q) b⁻¹ q p

/-- Sharp polynomial degree bound for `opZPoly`: `opZPoly b q` never increases the degree of a
polynomial. -/
theorem degree_opZPoly_le (b q : K) (p : Polynomial K) :
    (opZPoly b q p).degree ≤ p.degree := by
  by_cases hz : opZPoly b q p = 0
  · simp [hz]
  · have hdeg := degree_opXPoly_le b q p
    rw [← X_mul_opZPoly, Polynomial.degree_mul, Polynomial.degree_X,
      add_comm 1 (opZPoly b q p).degree] at hdeg
    cases hp : p.degree using WithBot.recBotCoe with
    | bot =>
      rw [hp] at hdeg
      have hne : (opZPoly b q p).degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr hz
      cases hd : (opZPoly b q p).degree using WithBot.recBotCoe with
      | bot => exact absurd hd hne
      | coe d =>
        rw [hd] at hdeg
        exact absurd hdeg (by simp [← WithBot.coe_one, ← WithBot.coe_add])
    | coe m =>
      cases hd : (opZPoly b q p).degree using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe d =>
        rw [hd, hp, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add,
          WithBot.coe_le_coe] at hdeg
        exact WithBot.coe_le_coe.mpr (Nat.le_of_succ_le_succ hdeg)

/-- Generalized Heun degree bound for `opZPoly`: `opZPoly b q` raises polynomial degree by at
most `1`. -/
theorem degree_opZPoly_le_succ (b q : K) (p : Polynomial K) :
    (opZPoly b q p).degree ≤ p.degree + 1 := by
  refine (degree_opZPoly_le b q p).trans ?_
  cases p.degree using WithBot.recBotCoe with
  | bot => rfl
  | coe m => exact WithBot.coe_le_coe.mpr (Nat.le_succ m)

end

end Papers.arxiv_2210_15260
