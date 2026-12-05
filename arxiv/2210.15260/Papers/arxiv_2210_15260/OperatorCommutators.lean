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

public import Papers.arxiv_2210_15260.OperatorsPoly

import Mathlib.Tactic.FieldSimp

/-!
# Operator $q$-Commutation Relations and Standardized Pastro Rescalings

Formalization of the concrete $q$-commutation relations satisfied by the triplet $(X, Y, Z)$ on
both `LaurentPolynomial K` and `Polynomial K`, together with the standardized affine rescalings
`opXScaled`, `opYScaled`, `opZScaled` and the three standardized Pastro algebra relations under
standard Lean axioms, following Section 6 of V. V. Chea, L. Vinet, M. Zaimi, and A. Zhedanov, *An
algebraic treatment of the Pastro polynomials on the real line*
(`main.tex`, `arXiv:2210.15260v1`).

## Main declarations

* **Concrete $q$-commutation relations (`LaurentPolynomial K` and `Polynomial K`)**:
  `Papers.arxiv_2210_15260.comm_opXLaurent_opYLaurent`,
  `Papers.arxiv_2210_15260.comm_opXPoly_opYPoly`,
  `Papers.arxiv_2210_15260.comm_opYLaurent_opZLaurent`,
  `Papers.arxiv_2210_15260.comm_opYPoly_opZPoly`,
  `Papers.arxiv_2210_15260.comm_opZLaurent_opXLaurent`,
  `Papers.arxiv_2210_15260.comm_opZPoly_opXPoly`.
* **Standardized affine rescalings and Pastro relations (`LaurentPolynomial K`)**:
  `Papers.arxiv_2210_15260.opXScaled`, `Papers.arxiv_2210_15260.opYScaled`,
  `Papers.arxiv_2210_15260.opZScaled`,
  `Papers.arxiv_2210_15260.comm_opXScaled_opYScaled`,
  `Papers.arxiv_2210_15260.comm_opYScaled_opZScaled`,
  `Papers.arxiv_2210_15260.comm_opZScaled_opXScaled`.

## Source correspondence

* `main.tex`:
  - `\label{com rel XY}`: `Papers.arxiv_2210_15260.comm_opXLaurent_opYLaurent`,
    `Papers.arxiv_2210_15260.comm_opXPoly_opYPoly`.
  - `\label{com rel YZ}`: `Papers.arxiv_2210_15260.comm_opYLaurent_opZLaurent`,
    `Papers.arxiv_2210_15260.comm_opYPoly_opZPoly`.
  - `\label{com rel ZX}`: `Papers.arxiv_2210_15260.comm_opZLaurent_opXLaurent`,
    `Papers.arxiv_2210_15260.comm_opZPoly_opXPoly`.
  - `\label{rel Pastro 1}`: `Papers.arxiv_2210_15260.opXScaled`,
    `Papers.arxiv_2210_15260.opYScaled`,
    `Papers.arxiv_2210_15260.comm_opXScaled_opYScaled`.
  - `\label{rel Pastro 2}`: `Papers.arxiv_2210_15260.opZScaled`,
    `Papers.arxiv_2210_15260.comm_opYScaled_opZScaled`.
  - `\label{rel Pastro 3}`: `Papers.arxiv_2210_15260.comm_opZScaled_opXScaled`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

noncomputable section

variable {K : Type*} [Field K]

/-! ### Operator $q$-commutation relations and standardized Pastro rescalings -/

private lemma toLaurent_smul (c : K) (p : Polynomial K) :
    (c • p).toLaurent = c • p.toLaurent := by
  rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.toLaurent_C, LaurentPolynomial.smul_eq_C_mul]

private lemma end_laurent_ext {L₁ L₂ : Module.End K (LaurentPolynomial K)}
    (hT : ∀ n : ℤ, L₁ (LaurentPolynomial.T n) = L₂ (LaurentPolynomial.T n)) :
    L₁ = L₂ := by
  refine LinearMap.ext fun f ↦ ?_
  induction f using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | C_mul_T n r =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, hT]

private lemma end_poly_of_laurent {L₁ L₂ : Module.End K (Polynomial K)}
    (h : ∀ p : Polynomial K, (L₁ p).toLaurent = (L₂ p).toLaurent) :
    L₁ = L₂ :=
  LinearMap.ext fun p ↦ Polynomial.toLaurent_injective (h p)

private lemma zpow_neg_add_one {q : K} (hq : q ≠ 0) (n : ℤ) :
    q ^ (-(n + 1)) = q ^ (-n) * q⁻¹ := by
  rw [neg_add, zpow_add₀ hq, zpow_neg_one]

private lemma zpow_neg_sub_one {q : K} (hq : q ≠ 0) (n : ℤ) :
    q ^ (-(n - 1)) = q ^ (-n) * q := by
  rw [neg_sub, sub_eq_add_neg, add_comm, zpow_add₀ hq, zpow_one]

private lemma zpow_sub_one {q : K} (hq : q ≠ 0) (n : ℤ) :
    q ^ (n - 1) = q ^ n * q⁻¹ := by
  rw [sub_eq_add_neg, zpow_add₀ hq, zpow_neg_one]

/-- Concrete $q$-commutation relation between `opXLaurent` and `opYLaurent`:
$q X Y - Y X = q (q - 1) (a^{-1} X + Y)$. -/
theorem comm_opXLaurent_opYLaurent {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) :
    q • (opXLaurent b q * opYLaurent a b q) - opYLaurent a b q * opXLaurent b q =
      (q * (q - 1)) • (a⁻¹ • opXLaurent b q + opYLaurent a b q) := by
  refine end_laurent_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    opXLaurent_T, opYLaurent_T, map_add, ← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_add,
    smul_smul]
  have hu : q ^ n ≠ 0 := zpow_ne_zero n hq
  rw [zpow_neg_add_one hq, zpow_add_one₀ hq]
  simp only [zpow_neg, inv_eq_one_div]
  ext k
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 : n + 1 + 1 = n + 2 := by ring
  rw [h1]
  by_cases hk2 : n + 2 = k
  · subst hk2
    have hne1 : n + 1 ≠ n + 2 := by omega
    have hne0 : n ≠ n + 2 := by omega
    simp only [LaurentPolynomial.T_apply, hne1, hne0, ↓reduceIte, mul_one, mul_zero, add_zero]
    field_simp [hb, hq, hu]
    ring
  · by_cases hk1 : n + 1 = k
    · subst hk1
      have hne0 : n ≠ n + 1 := by omega
      simp only [LaurentPolynomial.T_apply, hk2, hne0, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add]
      field_simp [ha, hb, hq, hu]
      ring
    · by_cases hk0 : n = k
      · subst hk0
        simp only [LaurentPolynomial.T_apply, hk2, hk1, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add]
        field_simp [ha, hb, hq, hu]
        ring
      · simp [LaurentPolynomial.T_apply, hk2, hk1, hk0]

/-- Concrete $q$-commutation relation between `opXPoly` and `opYPoly` on `Polynomial K`:
$q X Y - Y X = q (q - 1) (a^{-1} X + Y)$. -/
theorem comm_opXPoly_opYPoly {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) :
    q • (opXPoly b q * opYPoly a b q) - opYPoly a b q * opXPoly b q =
      (q * (q - 1)) • (a⁻¹ • opXPoly b q + opYPoly a b q) := by
  refine end_poly_of_laurent fun p ↦ ?_
  have h := DFunLike.congr_fun (comm_opXLaurent_opYLaurent ha hb hq) p.toLaurent
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    Function.comp_apply, map_sub, map_add, toLaurent_smul, toLaurent_opXPoly,
    toLaurent_opYPoly] using h

/-- Concrete $q$-commutation relation between `opYLaurent` and `opZLaurent`:
$q Y Z - Z Y = (q - 1)(-b^{-1} q^{-1}(1 + q) X - b Y + a^{-1} q Z +
a^{-1} b^{-1}(1 - b)(a - b q) \mathcal{I})$. -/
theorem comm_opYLaurent_opZLaurent {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) :
    q • (opYLaurent a b q * opZLaurent b q) - opZLaurent b q * opYLaurent a b q =
      (q - 1) • (-(b⁻¹ * q⁻¹ * (1 + q)) • opXLaurent b q - b • opYLaurent a b q +
        (a⁻¹ * q) • opZLaurent b q + (a⁻¹ * b⁻¹ * (1 - b) * (a - b * q)) • 1) := by
  refine end_laurent_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    one_apply_eq_self, opXLaurent_T, opYLaurent_T, opZLaurent_T, map_add,
    ← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_add, smul_smul]
  have hu : q ^ n ≠ 0 := zpow_ne_zero n hq
  rw [zpow_neg_add_one hq, zpow_sub_one hq]
  simp only [zpow_neg]
  have hn1 : n - 1 + 1 = n := sub_add_cancel n 1
  have hn2 : n + 1 - 1 = n := add_sub_cancel_right n 1
  rw [hn1, hn2]
  ext k
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hk1 : n + 1 = k
  · subst hk1
    have hne0 : n ≠ n + 1 := by omega
    have hnem1 : n - 1 ≠ n + 1 := by omega
    simp only [LaurentPolynomial.T_apply, hne0, hnem1, ↓reduceIte, mul_one, mul_zero, add_zero]
    field_simp [ha, hb, hq, hu]
    ring
  · by_cases hk0 : n = k
    · subst hk0
      have hnem1 : n - 1 ≠ n := by omega
      simp only [LaurentPolynomial.T_apply, hk1, hnem1, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add]
      field_simp [ha, hb, hq, hu]
      ring
    · by_cases hkm1 : n - 1 = k
      · subst hkm1
        simp only [LaurentPolynomial.T_apply, hk1, hk0, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add]
        field_simp [ha, hb, hq, hu]
        ring
      · simp [LaurentPolynomial.T_apply, hk1, hk0, hkm1]

/-- Concrete $q$-commutation relation between `opYPoly` and `opZPoly` on `Polynomial K`:
$q Y Z - Z Y = (q - 1)(-b^{-1} q^{-1}(1 + q) X - b Y + a^{-1} q Z +
a^{-1} b^{-1}(1 - b)(a - b q) \mathcal{I})$. -/
theorem comm_opYPoly_opZPoly {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) :
    q • (opYPoly a b q * opZPoly b q) - opZPoly b q * opYPoly a b q =
      (q - 1) • (-(b⁻¹ * q⁻¹ * (1 + q)) • opXPoly b q - b • opYPoly a b q +
        (a⁻¹ * q) • opZPoly b q + (a⁻¹ * b⁻¹ * (1 - b) * (a - b * q)) • 1) := by
  refine end_poly_of_laurent fun p ↦ ?_
  have h := DFunLike.congr_fun (comm_opYLaurent_opZLaurent ha hb hq) p.toLaurent
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
    mul_apply_eq_comp, one_apply_eq_self, Function.comp_apply, map_sub, map_add, map_neg,
    toLaurent_smul, toLaurent_opXPoly, toLaurent_opYPoly, toLaurent_opZPoly] using h

/-- Concrete $q$-commutation relation between `opZLaurent` and `opXLaurent`:
$q Z X - X Z = (q - 1)(-b X + q Z)$. -/
theorem comm_opZLaurent_opXLaurent (b : K) {q : K} (hq : q ≠ 0) :
    q • (opZLaurent b q * opXLaurent b q) - opXLaurent b q * opZLaurent b q =
      (q - 1) • ((-b) • opXLaurent b q + q • opZLaurent b q) := by
  refine end_laurent_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
    opXLaurent_T, opZLaurent_T, map_add, ← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_add,
    smul_smul]
  have hu : q ^ n ≠ 0 := zpow_ne_zero n hq
  rw [zpow_neg_add_one hq, zpow_neg_sub_one hq]
  simp only [zpow_neg]
  have hn1 : n + 1 - 1 = n := add_sub_cancel_right n 1
  have hn2 : n - 1 + 1 = n := sub_add_cancel n 1
  rw [hn1, hn2]
  ext k
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hk1 : n + 1 = k
  · subst hk1
    have hne0 : n ≠ n + 1 := by omega
    have hnem1 : n - 1 ≠ n + 1 := by omega
    simp only [LaurentPolynomial.T_apply, hne0, hnem1, ↓reduceIte, mul_one, mul_zero, add_zero]
    field_simp [hq, hu]
    ring
  · by_cases hk0 : n = k
    · subst hk0
      have hnem1 : n - 1 ≠ n := by omega
      simp only [LaurentPolynomial.T_apply, hk1, hnem1, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add]
      field_simp [hq, hu]
      ring
    · by_cases hkm1 : n - 1 = k
      · subst hkm1
        simp only [LaurentPolynomial.T_apply, hk1, hk0, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add]
        field_simp [hq, hu]
        ring
      · simp [LaurentPolynomial.T_apply, hk1, hk0, hkm1]

/-- Concrete $q$-commutation relation between `opZPoly` and `opXPoly` on `Polynomial K`:
$q Z X - X Z = (q - 1)(-b X + q Z)$. -/
theorem comm_opZPoly_opXPoly (b : K) {q : K} (hq : q ≠ 0) :
    q • (opZPoly b q * opXPoly b q) - opXPoly b q * opZPoly b q =
      (q - 1) • ((-b) • opXPoly b q + q • opZPoly b q) := by
  refine end_poly_of_laurent fun p ↦ ?_
  have h := DFunLike.congr_fun (comm_opZLaurent_opXLaurent b hq) p.toLaurent
  simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
    mul_apply_eq_comp, Function.comp_apply, map_sub, map_add, map_neg, toLaurent_smul,
    toLaurent_opXPoly, toLaurent_opZPoly] using h

/-- Standardized affine rescaling of `opXLaurent`:
$\tilde{X} = \frac{a}{b q (q - 1)} X - \frac{a}{b (q - 1)} \mathcal{I}$. -/
def opXScaled (a b q : K) : Module.End K (LaurentPolynomial K) :=
  (a / (b * q * (q - 1))) • opXLaurent b q - (a / (b * (q - 1))) • 1

/-- Endomorphism-level definition of `opXScaled`. -/
theorem opXScaled_def (a b q : K) :
    opXScaled a b q = (a / (b * q * (q - 1))) • opXLaurent b q - (a / (b * (q - 1))) • 1 :=
  rfl

/-- Pointwise evaluation of `opXScaled` on a Laurent polynomial `f`. -/
@[simp, grind =]
theorem opXScaled_apply (a b q : K) (f : LaurentPolynomial K) :
    opXScaled a b q f =
      (a / (b * q * (q - 1))) • opXLaurent b q f - (a / (b * (q - 1))) • f :=
  rfl

/-- Standardized affine rescaling of `opYLaurent`:
$\tilde{Y} = b q^{-1} Y - a^{-1} b \mathcal{I}$. -/
def opYScaled (a b q : K) : Module.End K (LaurentPolynomial K) :=
  (b * q⁻¹) • opYLaurent a b q - (a⁻¹ * b) • 1

/-- Endomorphism-level definition of `opYScaled`. -/
theorem opYScaled_def (a b q : K) :
    opYScaled a b q = (b * q⁻¹) • opYLaurent a b q - (a⁻¹ * b) • 1 :=
  rfl

/-- Pointwise evaluation of `opYScaled` on a Laurent polynomial `f`. -/
@[simp, grind =]
theorem opYScaled_apply (a b q : K) (f : LaurentPolynomial K) :
    opYScaled a b q f = (b * q⁻¹) • opYLaurent a b q f - (a⁻¹ * b) • f :=
  rfl

/-- Standardized affine rescaling of `opZLaurent`:
$\tilde{Z} = -a^{-1} Z - a^{-1} b \mathcal{I}$. -/
def opZScaled (a b q : K) : Module.End K (LaurentPolynomial K) :=
  (-a⁻¹) • opZLaurent b q - (a⁻¹ * b) • 1

/-- Endomorphism-level definition of `opZScaled`. -/
theorem opZScaled_def (a b q : K) :
    opZScaled a b q = (-a⁻¹) • opZLaurent b q - (a⁻¹ * b) • 1 :=
  rfl

/-- Pointwise evaluation of `opZScaled` on a Laurent polynomial `f`. -/
@[simp, grind =]
theorem opZScaled_apply (a b q : K) (f : LaurentPolynomial K) :
    opZScaled a b q f = (-a⁻¹) • opZLaurent b q f - (a⁻¹ * b) • f :=
  rfl

private lemma qcomm_affine_sub (q c₁ d₁ c₂ d₂ : K) (A B : Module.End K (LaurentPolynomial K)) :
    q • ((c₁ • A - d₁ • (1 : Module.End K (LaurentPolynomial K))) *
          (c₂ • B - d₂ • (1 : Module.End K (LaurentPolynomial K)))) -
      (c₂ • B - d₂ • (1 : Module.End K (LaurentPolynomial K))) *
        (c₁ • A - d₁ • (1 : Module.End K (LaurentPolynomial K))) =
      (c₁ * c₂) • (q • (A * B) - B * A) - ((q - 1) * c₁ * d₂) • A -
        ((q - 1) * d₁ * c₂) • B + ((q - 1) * d₁ * d₂) • 1 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, map_sub, map_smul]
  simp only [LaurentPolynomial.smul_eq_C_mul, map_sub, map_mul, map_one]
  ring

/-- First standardized Pastro algebra relation ($q$-oscillator relation):
$q \tilde{X} \tilde{Y} - \tilde{Y} \tilde{X} = 1$ for $a \ne 0$, $b \ne 0$, $q \ne 0$, and
$q \ne 1$. -/
theorem comm_opXScaled_opYScaled {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) :
    q • (opXScaled a b q * opYScaled a b q) - opYScaled a b q * opXScaled a b q = 1 := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [opXScaled_def, opYScaled_def, qcomm_affine_sub, comm_opXLaurent_opYLaurent ha hb hq0]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LaurentPolynomial.smul_eq_C_mul]
  have hcX :
      a / (b * q * (q - 1)) * (b * q⁻¹) * (q * (q - 1)) * a⁻¹ -
        (q - 1) * (a / (b * q * (q - 1))) * (a⁻¹ * b) = 0 := by
    field_simp [ha, hb, hq0, hq1']
    ring
  have hcY :
      a / (b * q * (q - 1)) * (b * q⁻¹) * (q * (q - 1)) -
        (q - 1) * (a / (b * (q - 1))) * (b * q⁻¹) = 0 := by
    field_simp [ha, hb, hq0, hq1']
    ring
  have hc1 : (q - 1) * (a / (b * (q - 1))) * (a⁻¹ * b) = 1 := by
    field_simp [ha, hb, hq1']
  calc
    LaurentPolynomial.C (a / (b * q * (q - 1)) * (b * q⁻¹)) *
          (LaurentPolynomial.C (q * (q - 1)) *
            (LaurentPolynomial.C a⁻¹ * opXLaurent b q f + opYLaurent a b q f)) -
        LaurentPolynomial.C ((q - 1) * (a / (b * q * (q - 1))) * (a⁻¹ * b)) * opXLaurent b q f -
        LaurentPolynomial.C ((q - 1) * (a / (b * (q - 1))) * (b * q⁻¹)) * opYLaurent a b q f +
        LaurentPolynomial.C ((q - 1) * (a / (b * (q - 1))) * (a⁻¹ * b)) * f
      = LaurentPolynomial.C (a / (b * q * (q - 1)) * (b * q⁻¹) * (q * (q - 1)) * a⁻¹ -
            (q - 1) * (a / (b * q * (q - 1))) * (a⁻¹ * b)) * opXLaurent b q f +
        LaurentPolynomial.C (a / (b * q * (q - 1)) * (b * q⁻¹) * (q * (q - 1)) -
            (q - 1) * (a / (b * (q - 1))) * (b * q⁻¹)) * opYLaurent a b q f +
        LaurentPolynomial.C ((q - 1) * (a / (b * (q - 1))) * (a⁻¹ * b)) * f := by
        simp only [map_sub, map_mul]
        ring
    _ = f := by simp [hcX, hcY, hc1]

/-- Second standardized Pastro algebra relation:
$q \tilde{Y} \tilde{Z} - \tilde{Z} \tilde{Y} = \alpha_1 \tilde{X} + \alpha_2 \mathcal{I}$ with
$\alpha_1 = a^{-2} b q^{-1} (q - 1)^2 (q + 1)$ and
$\alpha_2 = a^{-2} q^{-1} (q - 1) (a b + a q + b q)$, for $a \ne 0$, $b \ne 0$, $q \ne 0$, and
$q \ne 1$. -/
theorem comm_opYScaled_opZScaled {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) :
    q • (opYScaled a b q * opZScaled a b q) - opZScaled a b q * opYScaled a b q =
      (a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1)) • opXScaled a b q +
        (a⁻¹ ^ 2 * q⁻¹ * (q - 1) * (a * b + a * q + b * q)) • 1 := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [opYScaled_def, opZScaled_def, opXScaled_def, qcomm_affine_sub,
    comm_opYLaurent_opZLaurent ha hb hq0]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, LaurentPolynomial.smul_eq_C_mul]
  have hcX :
      b * q⁻¹ * (-a⁻¹) * (q - 1) * -(b⁻¹ * q⁻¹ * (1 + q)) =
        a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1) * (a / (b * q * (q - 1))) := by
    field_simp [ha, hb, hq0, hq1']
    ring
  have hcY :
      b * q⁻¹ * (-a⁻¹) * (q - 1) * (-b) - (q - 1) * (b * q⁻¹) * (a⁻¹ * b) = 0 := by
    field_simp [ha, hq0]
    ring
  have hcZ :
      b * q⁻¹ * (-a⁻¹) * (q - 1) * (a⁻¹ * q) - (q - 1) * (a⁻¹ * b) * (-a⁻¹) = 0 := by
    field_simp [ha, hq0]
    ring
  have hc1 :
      b * q⁻¹ * (-a⁻¹) * (q - 1) * (a⁻¹ * b⁻¹ * (1 - b) * (a - b * q)) +
        (q - 1) * (a⁻¹ * b) * (a⁻¹ * b) =
        -(a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1) * (a / (b * (q - 1)))) +
          a⁻¹ ^ 2 * q⁻¹ * (q - 1) * (a * b + a * q + b * q) := by
    field_simp [ha, hb, hq0, hq1']
    ring
  calc
    LaurentPolynomial.C (b * q⁻¹ * -a⁻¹) *
          (LaurentPolynomial.C (q - 1) *
            (LaurentPolynomial.C (-(b⁻¹ * q⁻¹ * (1 + q))) * opXLaurent b q f -
              LaurentPolynomial.C b * opYLaurent a b q f +
              LaurentPolynomial.C (a⁻¹ * q) * opZLaurent b q f +
              LaurentPolynomial.C (a⁻¹ * b⁻¹ * (1 - b) * (a - b * q)) * f)) -
        LaurentPolynomial.C ((q - 1) * (b * q⁻¹) * (a⁻¹ * b)) * opYLaurent a b q f -
        LaurentPolynomial.C ((q - 1) * (a⁻¹ * b) * -a⁻¹) * opZLaurent b q f +
        LaurentPolynomial.C ((q - 1) * (a⁻¹ * b) * (a⁻¹ * b)) * f
      = LaurentPolynomial.C (b * q⁻¹ * (-a⁻¹) * (q - 1) * -(b⁻¹ * q⁻¹ * (1 + q))) *
            opXLaurent b q f +
        LaurentPolynomial.C
            (b * q⁻¹ * (-a⁻¹) * (q - 1) * (-b) - (q - 1) * (b * q⁻¹) * (a⁻¹ * b)) *
          opYLaurent a b q f +
        LaurentPolynomial.C
            (b * q⁻¹ * (-a⁻¹) * (q - 1) * (a⁻¹ * q) - (q - 1) * (a⁻¹ * b) * (-a⁻¹)) *
          opZLaurent b q f +
        LaurentPolynomial.C
            (b * q⁻¹ * (-a⁻¹) * (q - 1) * (a⁻¹ * b⁻¹ * (1 - b) * (a - b * q)) +
              (q - 1) * (a⁻¹ * b) * (a⁻¹ * b)) * f := by
        simp only [map_add, map_sub, map_neg, map_mul]
        ring
    _ = LaurentPolynomial.C (a⁻¹ ^ 2 * b * q⁻¹ * (q - 1) ^ 2 * (q + 1)) *
          (LaurentPolynomial.C (a / (b * q * (q - 1))) * opXLaurent b q f -
            LaurentPolynomial.C (a / (b * (q - 1))) * f) +
        LaurentPolynomial.C (a⁻¹ ^ 2 * q⁻¹ * (q - 1) * (a * b + a * q + b * q)) * f := by
        rw [hcX, hcY, hcZ, hc1]
        simp only [map_zero, zero_mul, add_zero, map_add, map_neg, map_mul]
        ring

/-- Third standardized Pastro algebra relation ($q$-oscillator relation):
$q \tilde{Z} \tilde{X} - \tilde{X} \tilde{Z} = 1$ for $a \ne 0$, $b \ne 0$, $q \ne 0$, and
$q \ne 1$. -/
theorem comm_opZScaled_opXScaled {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) :
    q • (opZScaled a b q * opXScaled a b q) - opXScaled a b q * opZScaled a b q = 1 := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [opZScaled_def, opXScaled_def, qcomm_affine_sub, comm_opZLaurent_opXLaurent b hq0]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LaurentPolynomial.smul_eq_C_mul]
  have hcX :
      (-a⁻¹) * (a / (b * q * (q - 1))) * (q - 1) * (-b) -
        (q - 1) * (a⁻¹ * b) * (a / (b * q * (q - 1))) = 0 := by
    field_simp [ha, hb, hq0, hq1']
    ring
  have hcZ :
      (-a⁻¹) * (a / (b * q * (q - 1))) * (q - 1) * q -
        (q - 1) * (-a⁻¹) * (a / (b * (q - 1))) = 0 := by
    field_simp [ha, hb, hq0, hq1']
    ring
  have hc1 : (q - 1) * (a⁻¹ * b) * (a / (b * (q - 1))) = 1 := by
    field_simp [ha, hb, hq1']
  calc
    LaurentPolynomial.C (-a⁻¹ * (a / (b * q * (q - 1)))) *
          (LaurentPolynomial.C (q - 1) *
            (LaurentPolynomial.C (-b) * opXLaurent b q f +
              LaurentPolynomial.C q * opZLaurent b q f)) -
        LaurentPolynomial.C ((q - 1) * -a⁻¹ * (a / (b * (q - 1)))) * opZLaurent b q f -
        LaurentPolynomial.C ((q - 1) * (a⁻¹ * b) * (a / (b * q * (q - 1)))) * opXLaurent b q f +
        LaurentPolynomial.C ((q - 1) * (a⁻¹ * b) * (a / (b * (q - 1)))) * f
      = LaurentPolynomial.C ((-a⁻¹) * (a / (b * q * (q - 1))) * (q - 1) * (-b) -
            (q - 1) * (a⁻¹ * b) * (a / (b * q * (q - 1)))) * opXLaurent b q f +
        LaurentPolynomial.C ((-a⁻¹) * (a / (b * q * (q - 1))) * (q - 1) * q -
            (q - 1) * (-a⁻¹) * (a / (b * (q - 1)))) * opZLaurent b q f +
        LaurentPolynomial.C ((q - 1) * (a⁻¹ * b) * (a / (b * (q - 1)))) * f := by
        simp only [map_sub, map_neg, map_mul]
        ring
    _ = f := by rw [hcX, hcZ, hc1]; simp

end

end Papers.arxiv_2210_15260
