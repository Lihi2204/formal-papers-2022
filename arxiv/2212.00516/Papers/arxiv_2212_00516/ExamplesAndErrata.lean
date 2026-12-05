module

public import Papers.arxiv_2212_00516.MainTheorem
public import Papers.arxiv_2212_00516.AlgebraicSeries

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Source Discrepancies for Derived Algebraic Continued Fractions

This module formalizes all three worked examples and all four source discrepancies (with
repairs) from
Alain Lasjaunias's note (`main.tex`, lines 35–38, 57–59, and
126–238) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Example 1 (`main.tex` L135–161, L59): Type `(0, 2)` Period-Doubling**:
   explicit $z_i$, $\Delta(2) = a + b$, $\Delta(0, 2)$, $\Delta(1, 2)$, `Eq(*)` when $a + b \ne 0$,
   unconditional `Eq(**)` (proved via Cramer elimination when $a + b \ne 0$ and via the quadratic
   continued-fraction relation on $(a)^\infty$ when $a = b$), and the explicit degree-$4$
   annihilating polynomial `caseTwo_deg4_poly` over $\mathbb{F}_2[t]$.
2. **Example 2 (`main.tex` L163–190): Type `(1, 2)`**:
   `ex2Seq a b c` ($a, (b, c)^\infty$), specialization `ex2Seq a b a = caseTwoSeq a b`, explicit
   $z_i$, $\Delta(2) = b + c$, $\Delta(0, 2)$, $\Delta(1, 2)$, `Eq(*)` when $b + c \ne 0$, and
   unconditional `Eq(**)` (proved via Cramer elimination when $b + c \ne 0$ and via the periodic
   continued fraction $(a, b)^\infty$ when $b = c$).
3. **Example 3 (`main.tex` L192–237): Type `(0, 3)`**:
   `ex3Seq a b c` ($(a, b, c)^\infty$), explicit $z_i$, $\Delta(3)$, true Cramer column
   determinants $\Delta(0, 3)$, repaired $\Delta(1, 3)$, repaired $\Delta(2, 3)$, weights
   $\varepsilon(j, 3)$, `Eq(*)`, and the exact polynomial coefficients $A, B_0, B_1, B_2$ of
   `Eq(**)` (reading `a^4b2c` at L234 as $a^4 b^2 c$) when $\Delta(3) \ne 0$.
4. **Source Discrepancies and Repairs (`main.tex` L36, L126, L214, L221, L224–225)**:
   concrete pairwise-distinct non-constant polynomial witnesses over $\mathbb{F}_2[t]$ disproving
   the center-letter indexing slip at L36 (`erratum_wordSeq_center_L36`), the tacit
   nonsingularity claim at L126 (`erratum_cramer_singularity_L126` alongside its repair
   `erratum_cramer_singularity_repaired`), the $\Delta(1, 3)$ and $\delta_1$ slips at L214/L224
   (`erratum_ex3_delta1_L214_L224`), and the $\delta_2$ / $\Delta(2, 3)$ slips at L221/L225
   (`erratum_ex3_delta2_L221_L225`).
-/

public section

namespace Papers.arxiv_2212_00516

open scoped LaurentSeries Matrix Polynomial

private lemma charP_ratFunc_zmodTwo : CharP (RatFunc (ZMod 2)) 2 :=
  (RingHom.charP_iff (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
    (RingHom.injective _) 2).mp inferInstance

private lemma charP_laurentSeries_zmodTwo : CharP (LaurentSeries (ZMod 2)) 2 :=
  (RingHom.charP_iff (HahnSeries.C : ZMod 2 →+* LaurentSeries (ZMod 2))
    (RingHom.injective _) 2).mp inferInstance

private lemma ofNat_even_charTwo {R : Type*} [Ring R] [CharP R 2]
    (n : ℕ) [Nat.AtLeastTwo n] (h : n % 2 = 0) : (OfNat.ofNat n : R) = 0 := by
  change ((n : ℕ) : R) = 0
  rw [CharP.cast_eq_zero_iff R 2]
  exact Nat.dvd_of_mod_eq_zero h

private lemma eq_of_add_eq_zero_charTwo {R : Type*} [CommRing R] [CharP R 2]
    {x y : R} (h : x + y = 0) : x = y := by
  rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq]
  exact h

private lemma ne_zero_of_natDegree_ge_one {p : Polynomial (ZMod 2)} (hp : 1 ≤ p.natDegree) :
    p ≠ 0 := by
  intro h0
  rw [h0, Polynomial.natDegree_zero] at hp
  omega

private lemma polyAtInf_ne_zero {p : Polynomial (ZMod 2)} (hp : p ≠ 0) :
    LaurentSeries.polyAtInf p ≠ 0 :=
  mt LaurentSeries.polyAtInf_eq_zero_iff.mp hp

private lemma ratFunc_algebraMap_ne_zero {p : Polynomial (ZMod 2)} (hp : p ≠ 0) :
    algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p ≠ 0 :=
  mt ((injective_iff_map_eq_zero _).mp
    (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) p) hp

private lemma cfLimit_derivedSeq_ne_zero_local {ε : ℕ → Polynomial (ZMod 2)}
    (hdeg : ∀ n, 1 ≤ (ε n).natDegree) :
    LaurentSeries.cfLimit (derivedSeq ε) ≠ 0 := by
  refine LaurentSeries.cfLimit_ne_zero (fun n _ ↦ ?_) ?_
  · rw [derivedSeq_apply]
    exact hdeg _
  · rw [derivedSeq_zero]
    exact ne_zero_of_natDegree_ge_one (hdeg 0)

private lemma add_ne_zero_of_infAbs_lt {K : Type*} [Field K] {q : ℝ} (hq : 1 < q)
    {f g : LaurentSeries K} (hfg : LaurentSeries.infAbs q g < LaurentSeries.infAbs q f) :
    f + g ≠ 0 := by
  intro h0
  have hmax := LaurentSeries.infAbs_add_eq_max_of_ne hq hfg.ne'
  rw [h0, LaurentSeries.infAbs_zero, max_eq_left hfg.le] at hmax
  have hpos := lt_of_le_of_lt (LaurentSeries.infAbs_nonneg hq g) hfg
  linarith

/-! ### Example 1 (`main.tex` L135–161, L59): Type `(0, 2)` Period-Doubling -/

section Example1

/-- Explicit `zTerm` values $(z_0, z_1, z_2) = (1/a, 0, 1)$ for Example 1 (`main.tex` L137). -/
theorem zTerm_ex1 (a b : Polynomial (ZMod 2)) :
    zTerm (caseTwoSeq a b) 0 2 0 =
        1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) a ∧
      zTerm (caseTwoSeq a b) 0 2 1 = 0 ∧
      zTerm (caseTwoSeq a b) 0 2 2 = 1 := by
  refine ⟨?_, ?_, zTerm_of_l_zero_d (caseTwoSeq a b) 2⟩
  · rw [zTerm_zero (caseTwoSeq a b) 0 (by decide), zero_add,
      show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, uSeq_one, caseTwoSeq_zero,
      one_div]
  · rw [zTerm_def, zero_add, Finset.Ico_eq_empty (by decide), Finset.sum_empty, zero_add,
      ite_eq_right (by decide)]

/-- Determinant $\Delta(2) = a + b$ for Example 1 (`main.tex` L138–142). -/
theorem cramerDet_ex1 (a b : Polynomial (ZMod 2)) :
    cramerDet (caseTwoSeq a b) 0 2 =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (a + b) := by
  let _ : CharP (RatFunc (ZMod 2)) 2 := charP_ratFunc_zmodTwo
  rw [cramerDet_def, Matrix.det_fin_two]
  simp only [coeffMatrix_apply, Fin.val_zero, Fin.val_one, Nat.add_zero, Nat.sub_zero,
    epsPow_zero, epsPow_one, caseTwoSeq_apply, map_one, one_mul]
  norm_num [sub_eq_add_neg, CharTwo.neg_eq, add_comm]

/-- First Cramer numerator determinant $\Delta(0, 2) = \beta^2 + a\beta + 1$ for Example 1
(`main.tex` L144–157). -/
theorem cramerColDet_ex1_zero {a : Polynomial (ZMod 2)} (ha : a ≠ 0)
    (b : Polynomial (ZMod 2)) (β : LaurentSeries (ZMod 2)) :
    cramerColDet (caseTwoSeq a b) 0 2 0 β =
      β ^ 2 + LaurentSeries.polyAtInf a * β + 1 := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  obtain ⟨hz0, hz1, _⟩ := zTerm_ex1 a b
  have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha
  rw [cramerColDet_of_lt _ _ _ (by decide : 0 < 2),
    show (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 from rfl, Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.updateCol_self, rhsVector_apply, Fin.val_zero, pow_zero,
    pow_one, hz0, ne_eq, one_ne_zero, not_false_eq_true, Matrix.updateCol_ne, Matrix.map_apply,
    coeffMatrix_apply, Nat.sub_zero, epsPow_zero, map_one, Fin.val_one, hz1, map_zero, add_zero,
    epsPow_one, caseTwoSeq_apply, ite_true, LaurentSeries.ratFuncAtInf_algebraMap, map_div₀,
    one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  rw [add_mul, div_mul_cancel₀ _ ha_inf]
  ring

/-- Second Cramer numerator determinant $\Delta(1, 2) = \beta^2 + b\beta + b/a$ for Example 1
(`main.tex` L150–157). -/
theorem cramerColDet_ex1_one (a b : Polynomial (ZMod 2)) (β : LaurentSeries (ZMod 2)) :
    cramerColDet (caseTwoSeq a b) 0 2 1 β =
      β ^ 2 + LaurentSeries.polyAtInf b * β +
        LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  obtain ⟨hz0, hz1, _⟩ := zTerm_ex1 a b
  rw [cramerColDet_of_lt _ _ _ (by decide : 1 < 2),
    show (⟨1, (by decide : 1 < 2)⟩ : Fin 2) = 1 from rfl, Matrix.det_fin_two]
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.updateCol_ne,
    Matrix.map_apply, coeffMatrix_apply, Fin.val_zero, Nat.sub_zero, epsPow_zero, map_one,
    Matrix.updateCol_self, rhsVector_apply, pow_one, hz1, map_zero, add_zero, Fin.val_one,
    epsPow_one, hz0, pow_zero, LaurentSeries.ratFuncAtInf_algebraMap, map_div₀, one_mul,
    sub_eq_add_neg, CharTwo.neg_eq]
  rw [caseTwoSeq_one]
  ring

private lemma epsPow_ex1 (a b : Polynomial (ZMod 2)) :
    epsPow (caseTwoSeq a b) 0 2 = a ^ 2 * b ∧
      epsPow (caseTwoSeq a b) 1 2 = b ^ 2 * a := by
  refine ⟨?_, ?_⟩
  · simp [epsPow_succ]
  · simp [epsPow_succ, caseTwoSeq_apply]

/-- Nonsingular equation `Eq(*)` for Example 1 (`main.tex` L159) when $a + b \ne 0$. -/
theorem ex1_eq_star {a b : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) (hab : a + b ≠ 0) :
    let β := (LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b)))⁻¹
    LaurentSeries.polyAtInf (a + b) * β ^ 4 =
      LaurentSeries.polyAtInf (a + b) +
        (β ^ 2 + LaurentSeries.polyAtInf a * β + 1) *
          LaurentSeries.polyAtInf (a ^ 2 * b) +
        (β ^ 2 + LaurentSeries.polyAtInf b * β +
          LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a) *
          LaurentSeries.polyAtInf (b ^ 2 * a) := by
  dsimp only
  have hdeg : ∀ n, 1 ≤ (caseTwoSeq a b n).natDegree := fun n ↦ by
    rw [caseTwoSeq_apply]; split_ifs <;> assumption
  have hdet : cramerDet (caseTwoSeq a b) 0 2 ≠ 0 := by
    rw [cramerDet_ex1]; exact ratFunc_algebraMap_ne_zero hab
  have hns := theorem_beta_eq_nonsingular (isTypeOf_caseTwoSeq a b) hdeg hdet
  have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
  have hab_inf : LaurentSeries.polyAtInf (a + b) ≠ 0 := polyAtInf_ne_zero hab
  obtain ⟨_, _, hz2⟩ := zTerm_ex1 a b
  obtain ⟨he0, he1⟩ := epsPow_ex1 a b
  set β := (LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b)))⁻¹
  dsimp only at hns
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, zero_add, he0, he1, hz2,
    cramerDet_ex1, LaurentSeries.ratFuncAtInf_algebraMap, map_one,
    cramerColDet_ex1_zero ha_ne b β, cramerColDet_ex1_one a b β,
    show 2 ^ 2 = 4 by decide] at hns
  have hmul := congrArg (LaurentSeries.polyAtInf (a + b) * ·) hns
  rw [mul_add, mul_one, mul_div_cancel₀ _ hab_inf] at hmul
  rw [hmul]
  ring

/-- Unconditional equation `Eq(**)` for Example 1 (`main.tex` L161):
$\beta^4 = 1 + b(a + b) + ab(a + b)\beta + ab\beta^2$ for all non-constant
$a, b \in \mathbb{F}_2[t]$. -/
theorem ex1_eq_double_star {a b : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) :
    let β := (LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b)))⁻¹
    β ^ 4 =
      1 + LaurentSeries.polyAtInf (b * (a + b)) +
        LaurentSeries.polyAtInf (a * b * (a + b)) * β +
        LaurentSeries.polyAtInf (a * b) * β ^ 2 := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  set β := (LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b)))⁻¹
  by_cases hab : a + b = 0
  · have hba : b = a := (eq_of_add_eq_zero_charTwo hab).symm
    subst b
    have hseq : derivedSeq (caseTwoSeq a a) = fun _ ↦ a := by
      funext k; rw [derivedSeq_apply, caseTwoSeq_apply]; split_ifs <;> rfl
    have hdeg_a : ∀ n ≥ 1, 1 ≤ ((fun _ : ℕ ↦ a) n).natDegree := fun _ _ ↦ ha
    have hmob := LaurentSeries.cfLimit_eq_add_inv_shift hdeg_a
    set α := LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a a))
    rw [← hseq] at hmob
    have hα_ne : α ≠ 0 := by
      refine LaurentSeries.cfLimit_ne_zero (fun n _ ↦ by rw [hseq]; exact ha) ?_
      rw [hseq]; exact ne_zero_of_natDegree_ge_one ha
    have hβ_ne : β ≠ 0 := inv_ne_zero hα_ne
    have hmul : α * β = 1 := mul_inv_cancel₀ hα_ne
    have hβ_sq : β ^ 2 = 1 + LaurentSeries.polyAtInf a * β := by
      have h2 := congrArg (· * β ^ 2) hmob
      rw [add_mul] at h2
      change α * β ^ 2 = LaurentSeries.polyAtInf a * β ^ 2 + β * β ^ 2 at h2
      have h1 : β = (LaurentSeries.polyAtInf a * β + β ^ 2) * β := by
        calc
          β = (α * β) * β := by rw [hmul, one_mul]
          _ = α * β ^ 2 := by ring
          _ = LaurentSeries.polyAtInf a * β ^ 2 + β * β ^ 2 := h2
          _ = (LaurentSeries.polyAtInf a * β + β ^ 2) * β := by ring
      have hlin := mul_right_cancel₀ hβ_ne ((one_mul β).trans h1)
      rw [← CharTwo.add_eq_zero]
      linear_combination hlin + CharTwo.add_self_eq_zero (β ^ 2) +
        CharTwo.add_self_eq_zero (LaurentSeries.polyAtInf a * β)
    have hβ4 : β ^ 4 = 1 + LaurentSeries.polyAtInf (a ^ 2) * β ^ 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      calc
        β ^ 4 = (β ^ 2) ^ 2 := by ring
        _ = (1 + LaurentSeries.polyAtInf a * β) ^ 2 := by rw [hβ_sq]
        _ = 1 ^ 2 + (LaurentSeries.polyAtInf a * β) ^ 2 := add_pow_char _ _ _
        _ = 1 + LaurentSeries.polyAtInf (a ^ 2) * β ^ 2 := by
            rw [one_pow, mul_pow, map_pow]
    have ha2 : a + a = 0 := CharTwo.add_self_eq_zero a
    rw [hβ4, ha2, mul_zero, mul_zero, map_zero, add_zero, zero_mul, add_zero, ← sq]
  · have hstar := ex1_eq_star ha hb hab
    dsimp only at hstar
    rw [show (LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b)))⁻¹ = β from rfl] at hstar
    have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
    have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha_ne
    have hab_inf : LaurentSeries.polyAtInf (a + b) ≠ 0 := polyAtInf_ne_zero hab
    have hdiff :
        LaurentSeries.polyAtInf (a + b) * β ^ 4 =
          LaurentSeries.polyAtInf (a + b) *
            (1 + LaurentSeries.polyAtInf (b * (a + b)) +
              LaurentSeries.polyAtInf (a * b * (a + b)) * β +
              LaurentSeries.polyAtInf (a * b) * β ^ 2) := by
      rw [hstar]
      simp only [map_add, map_mul, map_pow]
      field_simp [ha_inf]
      rw [← CharTwo.add_eq_zero]
      ring_nf
      simp (disch := decide) [ofNat_even_charTwo]
    exact mul_left_cancel₀ hab_inf hdiff

/-- Explicit degree-$4$ algebraic equation over $\mathbb{F}_2[t]$ satisfied by
$\alpha = CF(\mathbf{s}((a, b)^\infty))$ (`main.tex` L59, L161). -/
theorem caseTwo_deg4_poly {a b : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) :
    let P : Polynomial (Polynomial (ZMod 2)) :=
      Polynomial.C (1 + b * (a + b)) * Polynomial.X ^ 4 +
        Polynomial.C (a * b * (a + b)) * Polynomial.X ^ 3 +
        Polynomial.C (a * b) * Polynomial.X ^ 2 + 1
    P.natDegree = 4 ∧
      Polynomial.eval₂ (LaurentSeries.polyAtInf (K := ZMod 2)).toRingHom
        (LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b))) P = 0 := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  set P : Polynomial (Polynomial (ZMod 2)) :=
    Polynomial.C (1 + b * (a + b)) * Polynomial.X ^ 4 +
      Polynomial.C (a * b * (a + b)) * Polynomial.X ^ 3 +
      Polynomial.C (a * b) * Polynomial.X ^ 2 + 1
  have hlead : 1 + b * (a + b) ≠ 0 := by
    by_cases hab : a + b = 0
    · rw [hab, mul_zero, add_zero]; exact one_ne_zero
    · have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
      have hdeg_prod : 1 ≤ (b * (a + b)).natDegree := by
        rw [Polynomial.natDegree_mul hb_ne hab]; omega
      have hlt : (1 : Polynomial (ZMod 2)).natDegree < (b * (a + b)).natDegree := by
        rw [Polynomial.natDegree_one]; exact hdeg_prod
      intro h0
      have hd := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_zero] at hd
      omega
  have hP_deg : P.natDegree = 4 := by
    have h4 : (Polynomial.C (1 + b * (a + b)) * Polynomial.X ^ 4).natDegree = 4 :=
      Polynomial.natDegree_C_mul_X_pow 4 _ hlead
    have hlt3 : (Polynomial.C (a * b * (a + b)) * Polynomial.X ^ 3).natDegree < 4 :=
      ((Polynomial.natDegree_C_mul_le _ _).trans_eq (Polynomial.natDegree_X_pow 3)).trans_lt
        (by decide)
    have hlt2 : (Polynomial.C (a * b) * Polynomial.X ^ 2).natDegree < 4 :=
      ((Polynomial.natDegree_C_mul_le _ _).trans_eq (Polynomial.natDegree_X_pow 2)).trans_lt
        (by decide)
    have hlt1 : (1 : Polynomial (Polynomial (ZMod 2))).natDegree < 4 := by
      rw [Polynomial.natDegree_one]; decide
    have htail :
        (Polynomial.C (a * b * (a + b)) * Polynomial.X ^ 3 +
          (Polynomial.C (a * b) * Polynomial.X ^ 2 + 1)).natDegree <
        (Polynomial.C (1 + b * (a + b)) * Polynomial.X ^ 4).natDegree := by
      rw [h4]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt hlt3 (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hlt2 hlt1)))
    dsimp only [P]
    rw [add_assoc, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt htail, h4]
  refine ⟨hP_deg, ?_⟩
  set α := LaurentSeries.cfLimit (derivedSeq (caseTwoSeq a b))
  set β := α⁻¹
  have hdeg : ∀ n, 1 ≤ (caseTwoSeq a b n).natDegree := fun n ↦ by
    rw [caseTwoSeq_apply]; split_ifs <;> assumption
  have hα_ne : α ≠ 0 := cfLimit_derivedSeq_ne_zero_local hdeg
  have hαβ : α * β = 1 := mul_inv_cancel₀ hα_ne
  have hβ4 := ex1_eq_double_star ha hb
  dsimp only [P]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_add, map_one]
  have hmul := congrArg (α ^ 4 * ·) hβ4
  have h3 : α ^ 4 * (LaurentSeries.polyAtInf (a * b * (a + b)) * β) =
      LaurentSeries.polyAtInf (a * b * (a + b)) * α ^ 3 := by
    calc
      _ = LaurentSeries.polyAtInf (a * b * (a + b)) * (α ^ 3 * (α * β)) := by ring
      _ = _ := by rw [hαβ, mul_one]
  have h2 : α ^ 4 * (LaurentSeries.polyAtInf (a * b) * β ^ 2) =
      LaurentSeries.polyAtInf (a * b) * α ^ 2 := by
    calc
      _ = LaurentSeries.polyAtInf (a * b) * (α ^ 2 * (α * β) ^ 2) := by ring
      _ = _ := by rw [hαβ, one_pow, mul_one]
  rw [← mul_pow, hαβ, one_pow, mul_add, mul_add, mul_add, h3, h2] at hmul
  have hsum := congrArg (· + 1) hmul
  rw [CharTwo.add_self_eq_zero] at hsum
  linear_combination -hsum

end Example1

/-! ### Example 2 (`main.tex` L163–190): Type `(1, 2)` -/

section Example2

section Seq2

variable {α : Type*}

/-- Sequence $a, (b, c)^\infty$ of type `(1, 2)` from Example 2 (`main.tex` L164). -/
def ex2Seq (a b c : α) : ℕ → α :=
  fun n ↦ if n = 0 then a else if n % 2 = 1 then b else c

/-- Definitional unfolding of `ex2Seq`. -/
theorem ex2Seq_def (a b c : α) :
    ex2Seq a b c = fun n ↦ if n = 0 then a else if n % 2 = 1 then b else c := by
  rfl

/-- Pointwise evaluation formula for `ex2Seq`. -/
theorem ex2Seq_apply (a b c : α) (n : ℕ) :
    ex2Seq a b c n = if n = 0 then a else if n % 2 = 1 then b else c := by
  rfl

/-- Evaluation `ex2Seq a b c 0 = a`. -/
@[simp, grind =] theorem ex2Seq_zero (a b c : α) : ex2Seq a b c 0 = a := by rfl

/-- Evaluation `ex2Seq a b c 1 = b`. -/
@[simp, grind =] theorem ex2Seq_one (a b c : α) : ex2Seq a b c 1 = b := by rfl

/-- Evaluation `ex2Seq a b c 2 = c`. -/
@[simp, grind =] theorem ex2Seq_two (a b c : α) : ex2Seq a b c 2 = c := by rfl

/-- Evaluation `ex2Seq a b c 3 = b`. -/
@[simp, grind =] theorem ex2Seq_three (a b c : α) : ex2Seq a b c 3 = b := by rfl

private lemma ex2Seq_of_ne_zero (a b c : α) {n : ℕ} (hn : n ≠ 0) :
    ex2Seq a b c n = if n % 2 = 1 then b else c := by
  rw [ex2Seq_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- `ex2Seq a b c` is of type `(1, 2)`. -/
theorem isTypeOf_ex2Seq (a b c : α) : IsTypeOf (ex2Seq a b c) 1 2 := by
  rw [isTypeOf_def]
  refine ⟨by decide, fun n hn ↦ ?_⟩
  rw [ex2Seq_of_ne_zero a b c (by omega), ex2Seq_of_ne_zero a b c (by omega),
    Nat.add_mod_right]

/-- Specialization `ex2Seq a b a = caseTwoSeq a b` (`main.tex` L190). -/
theorem ex2Seq_spec_eq_ex1 (a b : α) : ex2Seq a b a = caseTwoSeq a b := by
  funext n
  rw [ex2Seq_apply, caseTwoSeq_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · split_ifs <;> first | rfl | omega

end Seq2

/-- Explicit `zTerm` values $(z_0, z_1, z_2) = (1/a + 1/(ba^2), 1/a^2, 0)$ for Example 2
(`main.tex` L165). -/
theorem zTerm_ex2 (a : Polynomial (ZMod 2)) {b : Polynomial (ZMod 2)} (hb : b ≠ 0)
    (c : Polynomial (ZMod 2)) :
    zTerm (ex2Seq a b c) 1 2 0 =
        1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) a +
          1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (b * a ^ 2) ∧
      zTerm (ex2Seq a b c) 1 2 1 =
        1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (a ^ 2) ∧
      zTerm (ex2Seq a b c) 1 2 2 = 0 := by
  have hb_rf : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) b ≠ 0 :=
    ratFunc_algebraMap_ne_zero hb
  refine ⟨?_, ?_, ?_⟩
  · rw [zTerm_zero (ex2Seq a b c) 1 (by decide), show (1 + 2 : ℕ) = 3 by decide,
      show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide), uSeq_one, uSeq_two,
      ex2Seq_zero, ex2Seq_one, one_div, one_div, mul_comm (a ^ 2) b]
  · rw [zTerm_def, show (1 + 2 : ℕ) = 3 by decide, show Finset.Ico 2 3 = {2} by decide,
      Finset.sum_singleton, ite_eq_right (by decide), add_zero, show 2 - 1 = 1 by decide,
      epsPow_one, uSeq_two, ex2Seq_zero, ex2Seq_one, map_mul, map_pow, one_div]
    field_simp [hb_rf]
  · rw [zTerm_def, Finset.Ico_eq_empty (by decide), Finset.sum_empty, ite_eq_right (by decide),
      add_zero]

/-- Determinant $\Delta(2) = b + c$ for Example 2 (`main.tex` L166–170). -/
theorem cramerDet_ex2 (a b c : Polynomial (ZMod 2)) :
    cramerDet (ex2Seq a b c) 1 2 =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (b + c) := by
  let _ : CharP (RatFunc (ZMod 2)) 2 := charP_ratFunc_zmodTwo
  rw [cramerDet_def, Matrix.det_fin_two]
  simp only [coeffMatrix_apply, Fin.val_zero, Fin.val_one, Nat.sub_zero,
    show 0 + (1 + 2) - 1 = 2 by decide, show 1 + (1 + 2) - 1 = 3 by decide,
    epsPow_zero, epsPow_one, map_one, one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  rw [ex2Seq_two, ex2Seq_three, ← map_add, add_comm]

/-- First Cramer numerator determinant $\Delta(0, 2) = \beta^2 + b\beta + b/a$ for Example 2
(`main.tex` L172–185). -/
theorem cramerColDet_ex2_zero (a : Polynomial (ZMod 2)) {b : Polynomial (ZMod 2)} (hb : b ≠ 0)
    (c : Polynomial (ZMod 2)) (β : LaurentSeries (ZMod 2)) :
    cramerColDet (ex2Seq a b c) 1 2 0 β =
      β ^ 2 + LaurentSeries.polyAtInf b * β +
        LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  obtain ⟨hz0, hz1, _⟩ := zTerm_ex2 a hb c
  have hb_inf : LaurentSeries.polyAtInf b ≠ 0 := polyAtInf_ne_zero hb
  rw [cramerColDet_of_lt _ _ _ (by decide : 0 < 2),
    show (⟨0, (by decide : 0 < 2)⟩ : Fin 2) = 0 from rfl, Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.updateCol_self, rhsVector_apply, Fin.val_zero, pow_zero,
    pow_one, hz0, ne_eq, one_ne_zero, not_false_eq_true, Matrix.updateCol_ne, Matrix.map_apply,
    coeffMatrix_apply, Nat.sub_zero, show 1 + (1 + 2) - 1 = 3 by decide, epsPow_zero, map_one,
    Fin.val_one, hz1, epsPow_one, ex2Seq_three, LaurentSeries.ratFuncAtInf_algebraMap, map_add,
    map_div₀, map_mul, map_pow, one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  by_cases ha0 : LaurentSeries.polyAtInf a = 0
  · rw [ha0]
    simp only [div_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    ring
  · field_simp [hb_inf, ha0]
    rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- Second Cramer numerator determinant
$\Delta(1, 2) = \beta^2 + c\beta + 1/a^2 + c/a + c/(ba^2)$ for Example 2 (`main.tex` L178–185). -/
theorem cramerColDet_ex2_one (a : Polynomial (ZMod 2)) {b : Polynomial (ZMod 2)} (hb : b ≠ 0)
    (c : Polynomial (ZMod 2)) (β : LaurentSeries (ZMod 2)) :
    cramerColDet (ex2Seq a b c) 1 2 1 β =
      β ^ 2 + LaurentSeries.polyAtInf c * β +
        1 / LaurentSeries.polyAtInf (a ^ 2) +
        LaurentSeries.polyAtInf c / LaurentSeries.polyAtInf a +
        LaurentSeries.polyAtInf c / LaurentSeries.polyAtInf (b * a ^ 2) := by
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  obtain ⟨hz0, hz1, _⟩ := zTerm_ex2 a hb c
  rw [cramerColDet_of_lt _ _ _ (by decide : 1 < 2),
    show (⟨1, (by decide : 1 < 2)⟩ : Fin 2) = 1 from rfl, Matrix.det_fin_two]
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.updateCol_ne,
    Matrix.map_apply, coeffMatrix_apply, Fin.val_zero, show 0 + (1 + 2) - 1 = 2 by decide,
    show 1 + (1 + 2) - 1 = 3 by decide, epsPow_zero, map_one, Matrix.updateCol_self,
    rhsVector_apply, pow_one, hz1, Fin.val_one, epsPow_one, ex2Seq_two, hz0, pow_zero,
    LaurentSeries.ratFuncAtInf_algebraMap, map_add, map_inv₀, map_mul, map_pow, one_mul,
    sub_eq_add_neg, CharTwo.neg_eq, div_eq_mul_inv]
  ring

private lemma epsPow_ex2 (a b c : Polynomial (ZMod 2)) :
    epsPow (ex2Seq a b c) 1 2 = b ^ 2 * c ∧
      epsPow (ex2Seq a b c) 2 2 = c ^ 2 * b := by
  refine ⟨?_, ?_⟩ <;> simp [epsPow_succ]

/-- Nonsingular equation `Eq(*)` for Example 2 (`main.tex` L187) when $b + c \ne 0$. -/
theorem ex2_eq_star {a b c : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) (hc : 1 ≤ c.natDegree)
    (hbc : b + c ≠ 0) :
    let β := (LaurentSeries.cfLimit (derivedSeq (ex2Seq a b c)))⁻¹
    LaurentSeries.polyAtInf (b + c) * β ^ 4 =
      (β ^ 2 + LaurentSeries.polyAtInf b * β +
          LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a) *
          LaurentSeries.polyAtInf (b ^ 2 * c) +
        (β ^ 2 + LaurentSeries.polyAtInf c * β +
            1 / LaurentSeries.polyAtInf (a ^ 2) +
            LaurentSeries.polyAtInf c / LaurentSeries.polyAtInf a +
            LaurentSeries.polyAtInf c / LaurentSeries.polyAtInf (b * a ^ 2)) *
          LaurentSeries.polyAtInf (c ^ 2 * b) := by
  dsimp only
  have hdeg : ∀ n, 1 ≤ (ex2Seq a b c n).natDegree := fun n ↦ by
    rw [ex2Seq_apply]; split_ifs <;> assumption
  have hdet : cramerDet (ex2Seq a b c) 1 2 ≠ 0 := by
    rw [cramerDet_ex2]; exact ratFunc_algebraMap_ne_zero hbc
  have hns := theorem_beta_eq_nonsingular (isTypeOf_ex2Seq a b c) hdeg hdet
  have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
  have hbc_inf : LaurentSeries.polyAtInf (b + c) ≠ 0 := polyAtInf_ne_zero hbc
  obtain ⟨_, _, hz2⟩ := zTerm_ex2 a hb_ne c
  obtain ⟨he1, he2⟩ := epsPow_ex2 a b c
  set β := (LaurentSeries.cfLimit (derivedSeq (ex2Seq a b c)))⁻¹
  dsimp only at hns
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, he1, he2, hz2, cramerDet_ex2,
    LaurentSeries.ratFuncAtInf_algebraMap, map_zero, zero_add,
    cramerColDet_ex2_zero a hb_ne c β, cramerColDet_ex2_one a hb_ne c β,
    show 2 ^ 2 = 4 by decide] at hns
  have hmul := congrArg (LaurentSeries.polyAtInf (b + c) * ·) hns
  rw [mul_div_cancel₀ _ hbc_inf] at hmul
  rw [hmul]
  congr 1 <;> rw [mul_comm]

/-- Unconditional equation `Eq(**)` for Example 2 (`main.tex` L189):
$\beta^4 = bc(b + c)/a + c^2/a^2 + bc(b + c)\beta + bc\beta^2$ for all non-constant
$a, b, c \in \mathbb{F}_2[t]$. -/
theorem ex2_eq_double_star {a b c : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) (hc : 1 ≤ c.natDegree) :
    let β := (LaurentSeries.cfLimit (derivedSeq (ex2Seq a b c)))⁻¹
    β ^ 4 =
      LaurentSeries.polyAtInf (b * c * (b + c)) / LaurentSeries.polyAtInf a +
        LaurentSeries.polyAtInf (c ^ 2) / LaurentSeries.polyAtInf (a ^ 2) +
        LaurentSeries.polyAtInf (b * c * (b + c)) * β +
        LaurentSeries.polyAtInf (b * c) * β ^ 2 := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  set β := (LaurentSeries.cfLimit (derivedSeq (ex2Seq a b c)))⁻¹
  by_cases hbc : b + c = 0
  · have hcb : c = b := (eq_of_add_eq_zero_charTwo hbc).symm
    subst c
    have hseq : derivedSeq (ex2Seq a b b) = caseTwoSeq a b := by
      funext k
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hm0 : (2 * m) % 2 = 0 := by omega
        rw [derivedSeq_two_mul, ex2Seq_zero, caseTwoSeq_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hm0 h]
      · rw [derivedSeq_two_mul_add_one, derivedSeq_apply,
          ex2Seq_of_ne_zero a b b (Nat.succ_ne_zero _), ite_self, caseTwoSeq_apply,
          ite_eq_right_iff.mpr fun h ↦ by omega]
    have hdeg2 : ∀ n ≥ 1, 1 ≤ (caseTwoSeq a b n).natDegree := fun n _ ↦ by
      rw [caseTwoSeq_apply]; split_ifs <;> assumption
    have hper2 : ∀ n, caseTwoSeq a b (n + 2) = caseTwoSeq a b n := fun n ↦ by
      rw [caseTwoSeq_apply, caseTwoSeq_apply, Nat.add_mod_right]
    have hquad :=
      LaurentSeries.cfLimit_quadratic_eq_of_purelyPeriodic hdeg2 (by decide : 1 ≤ 2) hper2
    have hM00 : LaurentSeries.cfMat (caseTwoSeq a b) (2 - 1) 0 0 = a * b + 1 := by
      change LaurentSeries.cfNum (caseTwoSeq a b) 1 = _
      simp
    have hM01 : LaurentSeries.cfMat (caseTwoSeq a b) (2 - 1) 0 1 = a := by
      simp [show (2 - 1 : ℕ) = 0 + 1 by rfl]
    have hM10 : LaurentSeries.cfMat (caseTwoSeq a b) (2 - 1) 1 0 = b := by
      change LaurentSeries.cfDen (caseTwoSeq a b) 1 = _
      simp
    have hM11 : LaurentSeries.cfMat (caseTwoSeq a b) (2 - 1) 1 1 = 1 := by
      simp [show (2 - 1 : ℕ) = 0 + 1 by rfl]
    simp only [hM00, hM01, hM10, hM11, map_sub, map_add, map_mul, map_one] at hquad
    set α := LaurentSeries.cfLimit (derivedSeq (ex2Seq a b b))
    rw [show LaurentSeries.cfLimit (caseTwoSeq a b) = α by rw [← hseq]] at hquad
    have hα_ne : α ≠ 0 := by
      refine LaurentSeries.cfLimit_ne_zero (fun n hn ↦ by rw [hseq]; exact hdeg2 n hn) ?_
      rw [hseq, caseTwoSeq_zero]; exact ne_zero_of_natDegree_ge_one ha
    have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
    have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha_ne
    have hαβ : α * β = 1 := mul_inv_cancel₀ hα_ne
    have hβ_sq : β ^ 2 = LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a +
        LaurentSeries.polyAtInf b * β := by
      have hmul := congrArg (· * ((LaurentSeries.polyAtInf a)⁻¹ * β ^ 2)) hquad
      rw [zero_mul] at hmul
      have hsub_eq : 1 - (LaurentSeries.polyAtInf a * LaurentSeries.polyAtInf b + 1) =
          LaurentSeries.polyAtInf a * LaurentSeries.polyAtInf b := by
        rw [← CharTwo.add_eq_zero]; ring_nf
      rw [hsub_eq] at hmul
      have hlin :
          β ^ 2 + (LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a +
              LaurentSeries.polyAtInf b * β) =
            (LaurentSeries.polyAtInf b * α ^ 2 +
                LaurentSeries.polyAtInf a * LaurentSeries.polyAtInf b * α -
                LaurentSeries.polyAtInf a) *
              ((LaurentSeries.polyAtInf a)⁻¹ * β ^ 2) := by
        calc
          _ = (LaurentSeries.polyAtInf a * (LaurentSeries.polyAtInf a)⁻¹) * β ^ 2 +
                (LaurentSeries.polyAtInf b * (LaurentSeries.polyAtInf a)⁻¹ * (α * β) ^ 2 +
                  (LaurentSeries.polyAtInf a * (LaurentSeries.polyAtInf a)⁻¹) *
                    (LaurentSeries.polyAtInf b * (α * β) * β)) := by
              rw [hαβ, mul_inv_cancel₀ ha_inf, one_pow, one_mul, one_mul, mul_one, mul_one,
                div_eq_mul_inv]
          _ = (LaurentSeries.polyAtInf b * α ^ 2 +
                LaurentSeries.polyAtInf a * LaurentSeries.polyAtInf b * α +
                LaurentSeries.polyAtInf a) *
              ((LaurentSeries.polyAtInf a)⁻¹ * β ^ 2) := by ring
          _ = _ := by rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [← hlin] at hmul
      exact eq_of_add_eq_zero_charTwo hmul
    have hβ4 : β ^ 4 =
        LaurentSeries.polyAtInf (b ^ 2) / LaurentSeries.polyAtInf (a ^ 2) +
          LaurentSeries.polyAtInf (b ^ 2) * β ^ 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      calc
        β ^ 4 = (β ^ 2) ^ 2 := by ring
        _ = (LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a +
              LaurentSeries.polyAtInf b * β) ^ 2 := by rw [hβ_sq]
        _ = (LaurentSeries.polyAtInf b / LaurentSeries.polyAtInf a) ^ 2 +
              (LaurentSeries.polyAtInf b * β) ^ 2 := add_pow_char _ _ _
        _ = LaurentSeries.polyAtInf (b ^ 2) / LaurentSeries.polyAtInf (a ^ 2) +
              LaurentSeries.polyAtInf (b ^ 2) * β ^ 2 := by
            rw [div_pow, mul_pow, map_pow, map_pow]
    have hb2 : b + b = 0 := CharTwo.add_self_eq_zero b
    rw [hβ4, hb2, mul_zero, map_zero, zero_div, zero_mul, zero_add, add_zero, ← sq]
  · have hstar := ex2_eq_star ha hb hc hbc
    dsimp only at hstar
    rw [show (LaurentSeries.cfLimit (derivedSeq (ex2Seq a b c)))⁻¹ = β from rfl] at hstar
    have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
    have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
    have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha_ne
    have hb_inf : LaurentSeries.polyAtInf b ≠ 0 := polyAtInf_ne_zero hb_ne
    have hbc_inf : LaurentSeries.polyAtInf (b + c) ≠ 0 := polyAtInf_ne_zero hbc
    have hba2_inf : LaurentSeries.polyAtInf (b * a ^ 2) ≠ 0 :=
      polyAtInf_ne_zero (mul_ne_zero hb_ne (pow_ne_zero 2 ha_ne))
    have hmul := congrArg (LaurentSeries.polyAtInf (b * a ^ 2) * ·) hstar
    have hclear :
        LaurentSeries.polyAtInf (b * a ^ 2) * LaurentSeries.polyAtInf (b + c) * β ^ 4 =
          LaurentSeries.polyAtInf (b * a ^ 2) * LaurentSeries.polyAtInf (b + c) *
            (LaurentSeries.polyAtInf (b * c * (b + c)) / LaurentSeries.polyAtInf a +
              LaurentSeries.polyAtInf (c ^ 2) / LaurentSeries.polyAtInf (a ^ 2) +
              LaurentSeries.polyAtInf (b * c * (b + c)) * β +
              LaurentSeries.polyAtInf (b * c) * β ^ 2) := by
      rw [mul_assoc, hmul]
      simp only [map_add, map_mul, map_pow]
      field_simp [ha_inf, hb_inf]
      rw [← CharTwo.add_eq_zero]
      ring_nf
      simp (disch := decide) [ofNat_even_charTwo]
    exact mul_left_cancel₀ (mul_ne_zero hba2_inf hbc_inf) hclear

end Example2

/-! ### Example 3 (`main.tex` L192–237): Type `(0, 3)` -/

section Example3

section Seq3

variable {α : Type*}

/-- Sequence $(a, b, c)^\infty$ of type `(0, 3)` from Example 3 (`main.tex` L193). -/
def ex3Seq (a b c : α) : ℕ → α :=
  fun n ↦
    match n % 3 with
    | 0 => a
    | 1 => b
    | _ => c

/-- Definitional unfolding of `ex3Seq`. -/
theorem ex3Seq_def (a b c : α) :
    ex3Seq a b c = fun n ↦
      match n % 3 with
      | 0 => a
      | 1 => b
      | _ => c := by
  rfl

/-- Pointwise evaluation formula for `ex3Seq`. -/
theorem ex3Seq_apply (a b c : α) (n : ℕ) :
    ex3Seq a b c n =
      match n % 3 with
      | 0 => a
      | 1 => b
      | _ => c := by
  rfl

/-- Evaluation `ex3Seq a b c 0 = a`. -/
@[simp, grind =] theorem ex3Seq_zero (a b c : α) : ex3Seq a b c 0 = a := by rfl

/-- Evaluation `ex3Seq a b c 1 = b`. -/
@[simp, grind =] theorem ex3Seq_one (a b c : α) : ex3Seq a b c 1 = b := by rfl

/-- Evaluation `ex3Seq a b c 2 = c`. -/
@[simp, grind =] theorem ex3Seq_two (a b c : α) : ex3Seq a b c 2 = c := by rfl

/-- Evaluation `ex3Seq a b c 3 = a`. -/
@[simp, grind =] theorem ex3Seq_three (a b c : α) : ex3Seq a b c 3 = a := by rfl

/-- Evaluation `ex3Seq a b c 4 = b`. -/
@[simp, grind =] theorem ex3Seq_four (a b c : α) : ex3Seq a b c 4 = b := by rfl

/-- `ex3Seq a b c` is purely periodic of type `(0, 3)`. -/
theorem isTypeOf_ex3Seq (a b c : α) : IsTypeOf (ex3Seq a b c) 0 3 := by
  rw [isTypeOf_def]
  refine ⟨by decide, fun n _ ↦ ?_⟩
  rw [ex3Seq_apply, ex3Seq_apply, Nat.add_mod_right]

end Seq3

/-- Explicit `zTerm` values $(z_0, z_1, z_2, z_3) = (1/a + 1/(ba^2), 1/a^2, 0, 1)$ for Example 3
(`main.tex` L195). -/
theorem zTerm_ex3 (a : Polynomial (ZMod 2)) {b : Polynomial (ZMod 2)} (hb : b ≠ 0)
    (c : Polynomial (ZMod 2)) :
    zTerm (ex3Seq a b c) 0 3 0 =
        1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) a +
          1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (b * a ^ 2) ∧
      zTerm (ex3Seq a b c) 0 3 1 =
        1 / algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (a ^ 2) ∧
      zTerm (ex3Seq a b c) 0 3 2 = 0 ∧
      zTerm (ex3Seq a b c) 0 3 3 = 1 := by
  have hb_rf : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) b ≠ 0 :=
    ratFunc_algebraMap_ne_zero hb
  refine ⟨?_, ?_, ?_, zTerm_of_l_zero_d (ex3Seq a b c) 3⟩
  · rw [zTerm_zero (ex3Seq a b c) 0 (by decide), zero_add,
      show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide), uSeq_one, uSeq_two,
      ex3Seq_zero, ex3Seq_one, one_div, one_div, mul_comm (a ^ 2) b]
  · rw [zTerm_def, zero_add, show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton,
      ite_eq_right (by decide), add_zero, show 2 - 1 = 1 by decide, epsPow_one, uSeq_two,
      ex3Seq_zero, ex3Seq_one, map_mul, map_pow, one_div]
    field_simp [hb_rf]
  · rw [zTerm_def, zero_add, Finset.Ico_eq_empty (by decide), Finset.sum_empty,
      ite_eq_right (by decide), add_zero]

/-- Determinant $\Delta(3) = b a^2 (a + c) + a c^2 (b + c) + c b^2 (a + b)$ for Example 3
(`main.tex` L196–201). -/
theorem cramerDet_ex3 (a b c : Polynomial (ZMod 2)) :
    cramerDet (ex3Seq a b c) 0 3 =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
        (b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)) := by
  let _ : CharP (RatFunc (ZMod 2)) 2 := charP_ratFunc_zmodTwo
  rw [cramerDet_def, Matrix.det_fin_three]
  simp only [coeffMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero,
    Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub, epsPow_zero, epsPow_succ, ex3Seq_one, ex3Seq_two,
    ex3Seq_three, ex3Seq_four, map_one, one_mul, sub_eq_add_neg, CharTwo.neg_eq, map_add, map_mul,
    map_pow]
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- True first Cramer numerator determinant $\Delta(0, 3)$ and $\delta_0$ for Example 3
(`main.tex` L203–208, L223). -/
theorem cramerColDet_ex3_zero (a b c : Polynomial (ZMod 2))
    (β : LaurentSeries (ZMod 2)) :
    let z₀ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 0)
    let z₁ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 1)
    let z₂ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 2)
    let δ₀ :=
      LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * z₀ +
        LaurentSeries.polyAtInf (a ^ 2 * b + c ^ 2 * a) * z₁ +
        LaurentSeries.polyAtInf (a + b) * z₂
    cramerColDet (ex3Seq a b c) 0 3 0 β =
      LaurentSeries.polyAtInf (a + b) * β ^ 4 +
        LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) * β ^ 2 +
        LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * β + δ₀ := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  rw [cramerColDet_of_lt _ _ _ (by decide : 0 < 3),
    show (⟨0, (by decide : 0 < 3)⟩ : Fin 3) = 0 from rfl, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.updateCol_self, rhsVector_apply, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, pow_zero, pow_one, ne_eq, one_ne_zero, not_false_eq_true, Matrix.updateCol_ne,
    Matrix.map_apply, coeffMatrix_apply, add_zero, Nat.one_mod, Nat.reduceAdd,
    Nat.add_one_sub_one, epsPow_succ, epsPow_zero, one_pow, ex3Seq_three, one_mul,
    LaurentSeries.ratFuncAtInf_algebraMap, Fin.reduceEq, Nat.mod_succ, Nat.reduceSub, ex3Seq_four,
    map_mul, map_pow, ex3Seq_two, tsub_zero, map_one, Nat.reducePow, map_add, sub_eq_add_neg,
    CharTwo.neg_eq]
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- True repaired second Cramer numerator determinant $\Delta(1, 3)$ and $\delta_1^{\mathrm{true}}$
for Example 3 (repairing `main.tex` L214, L224). -/
theorem cramerColDet_ex3_one_repaired (a b c : Polynomial (ZMod 2))
    (β : LaurentSeries (ZMod 2)) :
    let z₀ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 0)
    let z₁ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 1)
    let z₂ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 2)
    let δ₁ :=
      LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * z₀ +
        LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
        LaurentSeries.polyAtInf (b + c) * z₂
    cramerColDet (ex3Seq a b c) 0 3 1 β =
      LaurentSeries.polyAtInf (b + c) * β ^ 4 +
        LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * β ^ 2 +
        LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * β + δ₁ := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  rw [cramerColDet_of_lt _ _ _ (by decide : 1 < 3),
    show (⟨1, (by decide : 1 < 3)⟩ : Fin 3) = 1 from rfl, Matrix.det_fin_three]
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.updateCol_ne,
    Matrix.map_apply, coeffMatrix_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, tsub_zero,
    epsPow_zero, map_one, Matrix.updateCol_self, rhsVector_apply, Nat.one_mod, pow_one, one_mul,
    Fin.reduceEq, Nat.mod_succ, Nat.reduceAdd, Nat.reduceSub, epsPow_succ, one_pow, ex3Seq_three,
    ex3Seq_four, map_mul, map_pow, LaurentSeries.ratFuncAtInf_algebraMap, Nat.add_one_sub_one,
    Nat.reducePow, pow_zero, ex3Seq_two, ex3Seq_one, map_add, sub_eq_add_neg, CharTwo.neg_eq]
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- True repaired third Cramer numerator determinant $\Delta(2, 3)$ and $\delta_2^{\mathrm{true}}$
for Example 3 (repairing `main.tex` L221, L225). -/
theorem cramerColDet_ex3_two_repaired (a b c : Polynomial (ZMod 2))
    (β : LaurentSeries (ZMod 2)) :
    let z₀ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 0)
    let z₁ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 1)
    let z₂ := LaurentSeries.ratFuncAtInf (zTerm (ex3Seq a b c) 0 3 2)
    let δ₂ :=
      LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * z₀ +
        LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁ +
        LaurentSeries.polyAtInf (a + c) * z₂
    cramerColDet (ex3Seq a b c) 0 3 2 β =
      LaurentSeries.polyAtInf (a + c) * β ^ 4 +
        LaurentSeries.polyAtInf (a * c ^ 2 + b ^ 2 * c) * β ^ 2 +
        LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * β + δ₂ := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  rw [cramerColDet_of_lt _ _ _ (by decide : 2 < 3),
    show (⟨2, (by decide : 2 < 3)⟩ : Fin 3) = 2 from rfl, Matrix.det_fin_three]
  simp only [Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.updateCol_ne,
    Matrix.map_apply, coeffMatrix_apply, add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, tsub_zero,
    epsPow_zero, map_one, Nat.one_mod, Nat.reduceAdd, Nat.add_one_sub_one, epsPow_succ, one_pow,
    ex3Seq_three, one_mul, LaurentSeries.ratFuncAtInf_algebraMap, Matrix.updateCol_self,
    rhsVector_apply, Nat.mod_succ, Nat.reducePow, pow_one, Nat.reduceSub, ex3Seq_two, map_mul,
    map_pow, ex3Seq_one, pow_zero, map_add, sub_eq_add_neg, CharTwo.neg_eq]
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- Iterated squaring weights $\varepsilon(0, 3) = a^4 b^2 c$, $\varepsilon(1, 3) = b^4 c^2 a$, and
$\varepsilon(2, 3) = c^4 a^2 b$ for Example 3 (`main.tex` L229). -/
theorem epsPow_ex3 {R : Type*} [CommRing R] (a b c : R) :
    epsPow (ex3Seq a b c) 0 3 = a ^ 4 * b ^ 2 * c ∧
      epsPow (ex3Seq a b c) 1 3 = b ^ 4 * c ^ 2 * a ∧
      epsPow (ex3Seq a b c) 2 3 = c ^ 4 * a ^ 2 * b := by
  refine ⟨?_, ?_, ?_⟩ <;> · simp [epsPow_succ]; ring

/-- Nonsingular equation `Eq(*)` for Example 3 (`main.tex` L227) when $\Delta(3) \ne 0$. -/
theorem ex3_eq_star {a b c : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) (hc : 1 ≤ c.natDegree)
    (hdet : b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b) ≠ 0) :
    let ε := ex3Seq a b c
    let β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
    let Δ₃ := b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)
    β ^ 8 =
      1 +
        (LaurentSeries.polyAtInf (a ^ 4 * b ^ 2 * c) * cramerColDet ε 0 3 0 β +
          LaurentSeries.polyAtInf (b ^ 4 * c ^ 2 * a) * cramerColDet ε 0 3 1 β +
          LaurentSeries.polyAtInf (c ^ 4 * a ^ 2 * b) * cramerColDet ε 0 3 2 β) /
          LaurentSeries.polyAtInf Δ₃ := by
  dsimp only
  have hdeg : ∀ n, 1 ≤ (ex3Seq a b c n).natDegree := fun n ↦ by
    rw [ex3Seq_apply]; split <;> assumption
  have hdet_cr : cramerDet (ex3Seq a b c) 0 3 ≠ 0 := by
    rw [cramerDet_ex3]; exact ratFunc_algebraMap_ne_zero hdet
  have hns := theorem_beta_eq_nonsingular (isTypeOf_ex3Seq a b c) hdeg hdet_cr
  have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
  obtain ⟨_, _, _, hz3⟩ := zTerm_ex3 a hb_ne c
  obtain ⟨he0, he1, he2⟩ := epsPow_ex3 a b c
  dsimp only at hns
  rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, zero_add, zero_add,
    he0, he1, he2, hz3, cramerDet_ex3, LaurentSeries.ratFuncAtInf_algebraMap, map_one,
    show 2 ^ 3 = 8 by decide] at hns
  exact hns

private lemma ex3_coeff_beta4 {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    a ^ 4 * b ^ 2 * c * (a + b) + b ^ 4 * c ^ 2 * a * (b + c) + c ^ 4 * a ^ 2 * b * (a + c) =
      (b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)) *
        (a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2) := by
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

private lemma ex3_coeff_beta2 {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    a ^ 4 * b ^ 2 * c * (a ^ 2 * b + a * c ^ 2) +
        b ^ 4 * c ^ 2 * a * (a ^ 2 * b + b ^ 2 * c) +
        c ^ 4 * a ^ 2 * b * (a * c ^ 2 + b ^ 2 * c) =
      (b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)) *
        (a ^ 3 * b ^ 2 * c + a ^ 2 * b ^ 2 * c ^ 2 + a * b ^ 3 * c ^ 2 + a ^ 2 * b * c ^ 3) := by
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

private lemma ex3_coeff_beta1 {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    a ^ 4 * b ^ 2 * c * (a * b * (a ^ 2 + c ^ 2)) +
        b ^ 4 * c ^ 2 * a * (b * c * (a ^ 2 + b ^ 2)) +
        c ^ 4 * a ^ 2 * b * (a * c * (c ^ 2 + b ^ 2)) =
      (b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)) *
        (a ^ 4 * b ^ 2 * c + a ^ 3 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 3 * c ^ 2 +
          a * b ^ 4 * c ^ 2 + a ^ 2 * b ^ 2 * c ^ 3 + a ^ 2 * b * c ^ 4) := by
  rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

private lemma ex3_coeff_const {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    let Δ₃ := b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)
    let d₀ := a * b * (a ^ 2 + c ^ 2) * (a * b + 1) + (a ^ 2 * b + c ^ 2 * a) * b
    let d₁ := b * c * (a ^ 2 + b ^ 2) * (a * b + 1) + (a ^ 2 * b + b ^ 2 * c) * b
    let d₂ := a * c * (c ^ 2 + b ^ 2) * (a * b + 1) + (c ^ 2 * a + b ^ 2 * c) * b
    let A :=
      a ^ 3 * b ^ 2 * c + a ^ 2 * b ^ 2 * c ^ 2 + a * b ^ 3 * c ^ 2 +
        b ^ 4 * c ^ 2 + a * b ^ 2 * c ^ 3 + a * b * c ^ 4 +
        a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 + c ^ 4 + 1
    a ^ 2 * b * Δ₃ + a ^ 4 * b ^ 2 * c * d₀ + b ^ 4 * c ^ 2 * a * d₁ + c ^ 4 * a ^ 2 * b * d₂ =
      a ^ 2 * b * Δ₃ * A := by
  dsimp only; rw [← CharTwo.add_eq_zero]; ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- Exact polynomial equation `Eq(**)` for Example 3 (`main.tex` L231–237, reading `a^4b2c` at
L234 as $a^4 b^2 c$) when $\Delta(3) \ne 0$. -/
theorem ex3_eq_double_star {a b c : Polynomial (ZMod 2)}
    (ha : 1 ≤ a.natDegree) (hb : 1 ≤ b.natDegree) (hc : 1 ≤ c.natDegree)
    (hdet : b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b) ≠ 0) :
    let β := (LaurentSeries.cfLimit (derivedSeq (ex3Seq a b c)))⁻¹
    let A : Polynomial (ZMod 2) :=
      a ^ 3 * b ^ 2 * c + a ^ 2 * b ^ 2 * c ^ 2 + a * b ^ 3 * c ^ 2 +
        b ^ 4 * c ^ 2 + a * b ^ 2 * c ^ 3 + a * b * c ^ 4 +
        a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 + c ^ 4 + 1
    let B₀ : Polynomial (ZMod 2) :=
      a ^ 4 * b ^ 2 * c + a ^ 3 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 3 * c ^ 2 +
        a * b ^ 4 * c ^ 2 + a ^ 2 * b ^ 2 * c ^ 3 + a ^ 2 * b * c ^ 4
    let B₁ : Polynomial (ZMod 2) :=
      a ^ 3 * b ^ 2 * c + a ^ 2 * b ^ 2 * c ^ 2 + a * b ^ 3 * c ^ 2 + a ^ 2 * b * c ^ 3
    let B₂ : Polynomial (ZMod 2) :=
      a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2
    β ^ 8 =
      LaurentSeries.polyAtInf A +
        LaurentSeries.polyAtInf B₀ * β +
        LaurentSeries.polyAtInf B₁ * β ^ 2 +
        LaurentSeries.polyAtInf B₂ * β ^ 4 := by
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  set ε := ex3Seq a b c
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  set Δ₃ : Polynomial (ZMod 2) :=
    b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b)
  have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
  have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
  have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha_ne
  have hb_inf : LaurentSeries.polyAtInf b ≠ 0 := polyAtInf_ne_zero hb_ne
  have hdet_inf : LaurentSeries.polyAtInf Δ₃ ≠ 0 := polyAtInf_ne_zero hdet
  have ha2b_inf : LaurentSeries.polyAtInf (a ^ 2 * b) ≠ 0 :=
    polyAtInf_ne_zero (mul_ne_zero (pow_ne_zero 2 ha_ne) hb_ne)
  obtain ⟨hz0, hz1, hz2, _⟩ := zTerm_ex3 a hb_ne c
  have hclear_z0 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.ratFuncAtInf (zTerm ε 0 3 0) =
        LaurentSeries.polyAtInf (a * b + 1) := by
    rw [hz0, map_add, map_div₀, map_div₀, map_one, LaurentSeries.ratFuncAtInf_algebraMap,
      LaurentSeries.ratFuncAtInf_algebraMap]
    simp only [map_add, map_mul, map_pow, map_one]
    field_simp [ha_inf, hb_inf]
  have hclear_z1 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.ratFuncAtInf (zTerm ε 0 3 1) =
        LaurentSeries.polyAtInf b := by
    rw [hz1, map_div₀, map_one, LaurentSeries.ratFuncAtInf_algebraMap]
    simp only [map_mul, map_pow]
    field_simp [ha_inf]
  have hz2_inf : LaurentSeries.ratFuncAtInf (zTerm ε 0 3 2) = 0 := by rw [hz2, map_zero]
  have hz_rew : ∀ p q : LaurentSeries (ZMod 2),
      LaurentSeries.polyAtInf (a ^ 2 * b) *
          (p * LaurentSeries.ratFuncAtInf (zTerm ε 0 3 0) +
            q * LaurentSeries.ratFuncAtInf (zTerm ε 0 3 1)) =
        p * LaurentSeries.polyAtInf (a * b + 1) + q * LaurentSeries.polyAtInf b := by
    intro p q
    rw [mul_add, ← mul_assoc, mul_comm (LaurentSeries.polyAtInf (a ^ 2 * b)) p,
      mul_assoc, hclear_z0, ← mul_assoc, mul_comm (LaurentSeries.polyAtInf (a ^ 2 * b)) q,
      mul_assoc, hclear_z1]
  have hcol0 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * cramerColDet ε 0 3 0 β =
        LaurentSeries.polyAtInf (a ^ 2 * b) *
          (LaurentSeries.polyAtInf (a + b) * β ^ 4 +
            LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) * β ^ 2 +
            LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * β) +
          (LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) *
              LaurentSeries.polyAtInf (a * b + 1) +
            LaurentSeries.polyAtInf (a ^ 2 * b + c ^ 2 * a) * LaurentSeries.polyAtInf b) := by
    rw [cramerColDet_ex3_zero, hz2_inf, mul_zero, add_zero, mul_add, hz_rew]
  have hcol1 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * cramerColDet ε 0 3 1 β =
        LaurentSeries.polyAtInf (a ^ 2 * b) *
          (LaurentSeries.polyAtInf (b + c) * β ^ 4 +
            LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * β ^ 2 +
            LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * β) +
          (LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) *
              LaurentSeries.polyAtInf (a * b + 1) +
            LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * LaurentSeries.polyAtInf b) := by
    rw [cramerColDet_ex3_one_repaired, hz2_inf, mul_zero, add_zero, mul_add, hz_rew]
  have hcol2 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * cramerColDet ε 0 3 2 β =
        LaurentSeries.polyAtInf (a ^ 2 * b) *
          (LaurentSeries.polyAtInf (a + c) * β ^ 4 +
            LaurentSeries.polyAtInf (a * c ^ 2 + b ^ 2 * c) * β ^ 2 +
            LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * β) +
          (LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) *
              LaurentSeries.polyAtInf (a * b + 1) +
            LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * LaurentSeries.polyAtInf b) := by
    rw [cramerColDet_ex3_two_repaired, hz2_inf, mul_zero, add_zero, mul_add, hz_rew]
  have hmul := congrArg
    (fun x ↦ LaurentSeries.polyAtInf (a ^ 2 * b) * (LaurentSeries.polyAtInf Δ₃ * x))
    (ex3_eq_star ha hb hc hdet)
  rw [mul_add, mul_one, mul_div_cancel₀ _ hdet_inf] at hmul
  have hmul2 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * (LaurentSeries.polyAtInf Δ₃ * β ^ 8) =
        LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.polyAtInf Δ₃ +
          (LaurentSeries.polyAtInf (a ^ 4 * b ^ 2 * c) *
              (LaurentSeries.polyAtInf (a ^ 2 * b) * cramerColDet ε 0 3 0 β) +
            LaurentSeries.polyAtInf (b ^ 4 * c ^ 2 * a) *
              (LaurentSeries.polyAtInf (a ^ 2 * b) * cramerColDet ε 0 3 1 β) +
            LaurentSeries.polyAtInf (c ^ 4 * a ^ 2 * b) *
              (LaurentSeries.polyAtInf (a ^ 2 * b) * cramerColDet ε 0 3 2 β)) := by
    linear_combination hmul
  rw [hcol0, hcol1, hcol2] at hmul2
  set A : Polynomial (ZMod 2) :=
    a ^ 3 * b ^ 2 * c + a ^ 2 * b ^ 2 * c ^ 2 + a * b ^ 3 * c ^ 2 +
      b ^ 4 * c ^ 2 + a * b ^ 2 * c ^ 3 + a * b * c ^ 4 +
      a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 + c ^ 4 + 1
  set B₀ : Polynomial (ZMod 2) :=
    a ^ 4 * b ^ 2 * c + a ^ 3 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 3 * c ^ 2 +
      a * b ^ 4 * c ^ 2 + a ^ 2 * b ^ 2 * c ^ 3 + a ^ 2 * b * c ^ 4
  set B₁ : Polynomial (ZMod 2) :=
    a ^ 3 * b ^ 2 * c + a ^ 2 * b ^ 2 * c ^ 2 + a * b ^ 3 * c ^ 2 + a ^ 2 * b * c ^ 3
  set B₂ : Polynomial (ZMod 2) := a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2
  have h4 :
      LaurentSeries.polyAtInf (a ^ 4 * b ^ 2 * c) * LaurentSeries.polyAtInf (a + b) +
          LaurentSeries.polyAtInf (b ^ 4 * c ^ 2 * a) * LaurentSeries.polyAtInf (b + c) +
          LaurentSeries.polyAtInf (c ^ 4 * a ^ 2 * b) * LaurentSeries.polyAtInf (a + c) =
        LaurentSeries.polyAtInf Δ₃ * LaurentSeries.polyAtInf B₂ := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_mul]
    exact congrArg LaurentSeries.polyAtInf (ex3_coeff_beta4 a b c)
  have h2 :
      LaurentSeries.polyAtInf (a ^ 4 * b ^ 2 * c) *
            LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) +
          LaurentSeries.polyAtInf (b ^ 4 * c ^ 2 * a) *
            LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) +
          LaurentSeries.polyAtInf (c ^ 4 * a ^ 2 * b) *
            LaurentSeries.polyAtInf (a * c ^ 2 + b ^ 2 * c) =
        LaurentSeries.polyAtInf Δ₃ * LaurentSeries.polyAtInf B₁ := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_mul]
    exact congrArg LaurentSeries.polyAtInf (ex3_coeff_beta2 a b c)
  have h1 :
      LaurentSeries.polyAtInf (a ^ 4 * b ^ 2 * c) *
            LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) +
          LaurentSeries.polyAtInf (b ^ 4 * c ^ 2 * a) *
            LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) +
          LaurentSeries.polyAtInf (c ^ 4 * a ^ 2 * b) *
            LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) =
        LaurentSeries.polyAtInf Δ₃ * LaurentSeries.polyAtInf B₀ := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_mul]
    exact congrArg LaurentSeries.polyAtInf (ex3_coeff_beta1 a b c)
  have h0 :
      LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.polyAtInf Δ₃ +
          LaurentSeries.polyAtInf (a ^ 4 * b ^ 2 * c) *
            (LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) *
                LaurentSeries.polyAtInf (a * b + 1) +
              LaurentSeries.polyAtInf (a ^ 2 * b + c ^ 2 * a) * LaurentSeries.polyAtInf b) +
          LaurentSeries.polyAtInf (b ^ 4 * c ^ 2 * a) *
            (LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) *
                LaurentSeries.polyAtInf (a * b + 1) +
              LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * LaurentSeries.polyAtInf b) +
          LaurentSeries.polyAtInf (c ^ 4 * a ^ 2 * b) *
            (LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) *
                LaurentSeries.polyAtInf (a * b + 1) +
              LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * LaurentSeries.polyAtInf b) =
        LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.polyAtInf Δ₃ *
          LaurentSeries.polyAtInf A := by
    simp only [← map_mul, ← map_add]
    exact congrArg LaurentSeries.polyAtInf (ex3_coeff_const a b c)
  have hres :
      LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.polyAtInf Δ₃ * β ^ 8 =
        LaurentSeries.polyAtInf (a ^ 2 * b) * LaurentSeries.polyAtInf Δ₃ *
          (LaurentSeries.polyAtInf A + LaurentSeries.polyAtInf B₀ * β +
            LaurentSeries.polyAtInf B₁ * β ^ 2 + LaurentSeries.polyAtInf B₂ * β ^ 4) := by
    linear_combination hmul2 + h0 + LaurentSeries.polyAtInf (a ^ 2 * b) *
      (β * h1 + β ^ 2 * h2 + β ^ 4 * h4)
  exact mul_left_cancel₀ (mul_ne_zero ha2b_inf hdet_inf) hres

end Example3

/-! ### Source Discrepancy Disproofs and Repairs -/

section Errata

/-- **Erratum 1 (`main.tex` L36)**: $W_n$ is centered at $\varepsilon_{n-1}$, not $\varepsilon_n$.
For $\varepsilon = (X, X + 1)^\infty$, $(W_1)_0 = X \ne X + 1 = \varepsilon_1$. -/
theorem erratum_wordSeq_center_L36 :
    ∃ ε : ℕ → Polynomial (ZMod 2),
      (∃ l d, IsTypeOf ε l d) ∧ (∀ n, 1 ≤ (ε n).natDegree) ∧
        (wordSeq ε 1)[0]? ≠ some (ε 1) := by
  let ε : ℕ → Polynomial (ZMod 2) := caseTwoSeq Polynomial.X (Polynomial.X + 1)
  refine ⟨ε, ⟨0, 2, isTypeOf_caseTwoSeq _ _⟩, fun n ↦ ?_, ?_⟩
  · dsimp only [ε]; rw [caseTwoSeq_apply]; split_ifs <;> simp
  · dsimp only [ε]
    rw [wordSeq_succ, wordSeq_zero, List.nil_append, List.singleton_append,
      List.getElem?_cons_zero, caseTwoSeq_zero, caseTwoSeq_one]
    intro heq
    have hc := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) (Option.some.inj heq)
    simp at hc

/-- **Erratum 2 (`main.tex` L126)**: Cramer's rule requires $\Delta(d) \ne 0$, which can fail even
for pairwise distinct non-constant polynomials; for $(a, b, c) = (t, (t+1)^3, t^3(t+1))$ of type
$(0, 3)$, $\Delta(3) = 0$. -/
theorem erratum_cramer_singularity_L126 :
    ∃ a b c : Polynomial (ZMod 2),
      1 ≤ a.natDegree ∧ 1 ≤ b.natDegree ∧ 1 ≤ c.natDegree ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        cramerDet (ex3Seq a b c) 0 3 = 0 := by
  let a : Polynomial (ZMod 2) := Polynomial.X
  let b : Polynomial (ZMod 2) := (Polynomial.X + 1) ^ 3
  let c : Polynomial (ZMod 2) := Polynomial.X ^ 3 * (Polynomial.X + 1)
  have hmon1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).Monic := Polynomial.monic_X_add_C 1
  have ha_deg : a.natDegree = 1 := Polynomial.natDegree_X
  have hb_deg : b.natDegree = 3 := by
    dsimp only [b]; rw [hmon1.natDegree_pow]; simp
  have hc_deg : c.natDegree = 4 := by
    dsimp only [c]
    rw [(Polynomial.monic_X_pow 3).natDegree_mul' hmon1.ne_zero]; simp
  refine ⟨a, b, c, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro h; rw [← h, ha_deg] at hb_deg; omega
  · intro h; rw [← h, ha_deg] at hc_deg; omega
  · intro h; rw [← h, hb_deg] at hc_deg; omega
  · rw [cramerDet_ex3]
    suffices b * a ^ 2 * (a + c) + a * c ^ 2 * (b + c) + c * b ^ 2 * (a + b) = 0 by
      rw [this, map_zero]
    dsimp only [a, b, c]
    ring_nf; simp (disch := decide) [ofNat_even_charTwo]

/-- **Repair for Erratum 2 (`main.tex` L126)**: for the exact singular witness
$(a, b, c) = (t, (t+1)^3, t^3(t+1))$ where $\Delta(3) = 0$, the Main Theorem's conclusion still
holds unconditionally (proved in `MainTheorem` via left-kernel elimination). -/
theorem erratum_cramer_singularity_repaired :
    ∃ a b c : Polynomial (ZMod 2),
      1 ≤ a.natDegree ∧ 1 ≤ b.natDegree ∧ 1 ≤ c.natDegree ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        cramerDet (ex3Seq a b c) 0 3 = 0 ∧
        ∃ P : Polynomial (coeffField (ex3Seq a b c) 0 3),
          P.natDegree = 2 ^ 3 ∧
            Polynomial.eval₂
              (LaurentSeries.ratFuncAtInf.comp (coeffField (ex3Seq a b c) 0 3).subtype)
              (LaurentSeries.cfLimit (derivedSeq (ex3Seq a b c))) P = 0 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hdet⟩ := erratum_cramer_singularity_L126
  have hdeg : ∀ n, 1 ≤ (ex3Seq a b c n).natDegree := fun n ↦ by
    rw [ex3Seq_apply]; split <;> assumption
  exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hdet, mainTheorem (isTypeOf_ex3Seq a b c) hdeg⟩

private lemma erratum_ex3_witness_props :
    let a : Polynomial (ZMod 2) := Polynomial.X
    let b : Polynomial (ZMod 2) := Polynomial.X + 1
    let c : Polynomial (ZMod 2) := Polynomial.X ^ 2
    1 ≤ a.natDegree ∧ 1 ≤ b.natDegree ∧ 1 ≤ c.natDegree ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ cramerDet (ex3Seq a b c) 0 3 ≠ 0 ∧
      b + c ≠ a + c := by
  let a : Polynomial (ZMod 2) := Polynomial.X
  let b : Polynomial (ZMod 2) := Polynomial.X + 1
  let c : Polynomial (ZMod 2) := Polynomial.X ^ 2
  have ha_deg : a.natDegree = 1 := Polynomial.natDegree_X
  have hb_deg : b.natDegree = 1 := by dsimp only [b]; simp
  have hc_deg : c.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hab : a ≠ b := fun h ↦ by
    have hc0 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 0) h
    simp [a, b] at hc0
  have hac : a ≠ c := fun h ↦ by rw [← h, ha_deg] at hc_deg; omega
  have hbc : b ≠ c := fun h ↦ by rw [← h, hb_deg] at hc_deg; omega
  have hdet : cramerDet (ex3Seq a b c) 0 3 ≠ 0 := by
    rw [cramerDet_ex3]
    refine ratFunc_algebraMap_ne_zero fun h0 ↦ ?_
    have hev := congrArg (Polynomial.eval (1 : ZMod 2)) h0
    simp only [a, b, c, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hev
    exact absurd hev (by decide)
  exact ⟨ha_deg.ge, hb_deg.ge, by rw [hc_deg]; decide, hab, hac, hbc, hdet,
    fun h ↦ hab (add_right_cancel h).symm⟩

private lemma infAbs_two_ex3_witness_beta :
    let ε := ex3Seq (Polynomial.X : Polynomial (ZMod 2)) (Polynomial.X + 1) (Polynomial.X ^ 2)
    let β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
    LaurentSeries.infAbs (2 : ℝ) β = (2 : ℝ)⁻¹ := by
  dsimp only
  set ε := ex3Seq (Polynomial.X : Polynomial (ZMod 2)) (Polynomial.X + 1) (Polynomial.X ^ 2)
  have hdeg : ∀ n, 1 ≤ (ε n).natDegree := fun n ↦ by
    dsimp only [ε]; rw [ex3Seq_apply]; split <;> simp
  have hs : ∀ n ≥ 1, 1 ≤ (derivedSeq ε n).natDegree := fun n _ ↦ by
    rw [derivedSeq_apply]; exact hdeg _
  have hs0 : derivedSeq ε 0 ≠ 0 := by
    rw [derivedSeq_zero]; exact ne_zero_of_natDegree_ge_one (hdeg 0)
  have hord : (LaurentSeries.cfLimit (derivedSeq ε)).order = -(1 : ℤ) := by
    rw [LaurentSeries.order_cfLimit hs hs0, derivedSeq_zero]; simp [ε]
  have hα_abs : LaurentSeries.infAbs (2 : ℝ) (LaurentSeries.cfLimit (derivedSeq ε)) = 2 := by
    rw [LaurentSeries.infAbs_of_ne_zero (LaurentSeries.cfLimit_ne_zero hs hs0), hord, neg_neg,
      zpow_one]
  rw [LaurentSeries.infAbs_inv (by norm_num : (1 : ℝ) < 2), hα_abs]

/-- **Erratum 3 (`main.tex` L214, L224)**: for Example 3, both the printed $\delta_1$ (missing
$z_0$ and writing $(a+b)z_2$ instead of $(b+c)z_2$) and the printed $\Delta(1, 3)$ (repeating the
$\Delta(0, 3)$ coefficients) fail at $(a, b, c) = (t, t + 1, t^2)$ with $\Delta(3) \ne 0$. -/
theorem erratum_ex3_delta1_L214_L224 :
    ∃ a b c : Polynomial (ZMod 2),
      1 ≤ a.natDegree ∧ 1 ≤ b.natDegree ∧ 1 ≤ c.natDegree ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        cramerDet (ex3Seq a b c) 0 3 ≠ 0 ∧
        let ε := ex3Seq a b c
        let β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
        let z₀ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 0)
        let z₁ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 1)
        let z₂ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 2)
        let δ₁_paper :=
          LaurentSeries.polyAtInf (c * b * (a ^ 2 + b ^ 2)) +
            LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
            LaurentSeries.polyAtInf (a + b) * z₂
        let δ₁_true :=
          LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * z₀ +
            LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
            LaurentSeries.polyAtInf (b + c) * z₂
        δ₁_paper ≠ δ₁_true ∧
          cramerColDet ε 0 3 1 β ≠
            LaurentSeries.polyAtInf (a + b) * β ^ 4 +
              LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) * β ^ 2 +
              LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * β + δ₁_paper ∧
          cramerColDet ε 0 3 1 β ≠
            LaurentSeries.polyAtInf (a + b) * β ^ 4 +
              LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) * β ^ 2 +
              LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * β + δ₁_true := by
  let a : Polynomial (ZMod 2) := Polynomial.X
  let b : Polynomial (ZMod 2) := Polynomial.X + 1
  let c : Polynomial (ZMod 2) := Polynomial.X ^ 2
  obtain ⟨ha, hb, hc, hab, hac, hbc, hdet, _⟩ := erratum_ex3_witness_props
  refine ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hdet, ?_⟩
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  set ε := ex3Seq a b c
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  set z₀ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 0)
  set z₁ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 1)
  set z₂ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 2)
  have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
  have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
  have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha_ne
  have hb_inf : LaurentSeries.polyAtInf b ≠ 0 := polyAtInf_ne_zero hb_ne
  obtain ⟨hz0, _, hz2, _⟩ := zTerm_ex3 a hb_ne c
  have hz0_inf : z₀ =
      1 / LaurentSeries.polyAtInf a + 1 / LaurentSeries.polyAtInf (b * a ^ 2) := by
    dsimp only [z₀]
    rw [hz0, map_add, map_div₀, map_div₀, map_one, LaurentSeries.ratFuncAtInf_algebraMap,
      LaurentSeries.ratFuncAtInf_algebraMap]
  have hz2_inf : z₂ = 0 := by dsimp only [z₂]; rw [hz2, map_zero]
  set p₀ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  have hδ_diff :
      LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * z₀ +
          LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (b + c) * z₂ +
        (LaurentSeries.polyAtInf (c * b * (a ^ 2 + b ^ 2)) +
          LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (a + b) * z₂) =
        LaurentSeries.polyAtInf p₀ := by
    simp only [hz2_inf, mul_zero, add_zero, hz0_inf]
    have hsq : a ^ 2 + b ^ 2 = (1 : Polynomial (ZMod 2)) := by
      dsimp only [a, b]; rw [← CharTwo.add_eq_zero]; ring_nf
      simp (disch := decide) [ofNat_even_charTwo]
    have hmul_z0 :
        LaurentSeries.polyAtInf (b * c) *
            (1 / LaurentSeries.polyAtInf a + 1 / LaurentSeries.polyAtInf (b * a ^ 2)) =
          LaurentSeries.polyAtInf (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
      have hid : b * a * c + c = a ^ 2 * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
        dsimp only [a, b, c]; ring
      have hrat :
          LaurentSeries.polyAtInf (b * c) *
              (1 / LaurentSeries.polyAtInf a + 1 / LaurentSeries.polyAtInf (b * a ^ 2)) =
            LaurentSeries.polyAtInf (b * a * c + c) / LaurentSeries.polyAtInf (a ^ 2) := by
        simp only [map_add, map_mul, map_pow]
        field_simp [ha_inf, hb_inf]
      have ha2_inf : LaurentSeries.polyAtInf a ^ 2 ≠ 0 := pow_ne_zero 2 ha_inf
      rw [hrat, hid, map_mul, map_pow, mul_div_cancel_left₀ _ ha2_inf]
    have hsum_poly : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) + c * b = p₀ := by
      dsimp only [b, c, p₀]; rw [← CharTwo.add_eq_zero]; ring_nf
      simp (disch := decide) [ofNat_even_charTwo]
    have hcancel := CharTwo.add_self_eq_zero (LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁)
    simp only [hsq, mul_one]
    have hcomb := congrArg (· + LaurentSeries.polyAtInf (c * b)) hmul_z0
    rw [← map_add, hsum_poly] at hcomb
    linear_combination hcomb + hcancel
  have hp₀_deg : p₀.natDegree = 3 := by dsimp only [p₀]; compute_degree!
  have hp₀_ne : p₀ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hp₀_deg; omega
  have hδ_ne :
      LaurentSeries.polyAtInf (c * b * (a ^ 2 + b ^ 2)) +
          LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (a + b) * z₂ ≠
        LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * z₀ +
          LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (b + c) * z₂ := by
    intro heq
    rw [heq, CharTwo.add_self_eq_zero] at hδ_diff
    exact polyAtInf_ne_zero hp₀_ne hδ_diff.symm
  have hq : (1 : ℝ) < 2 := by norm_num
  have hβ_abs : LaurentSeries.infAbs 2 β = 2⁻¹ := infAbs_two_ex3_witness_beta
  set p₄ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X
  set p₂ : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2
  set p₁ : Polynomial (ZMod 2) :=
    Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2
  have hc4 : (b + c) + (a + b) = p₄ := by
    dsimp only [a, b, c, p₄]; rw [← CharTwo.add_eq_zero]; ring_nf
    simp (disch := decide) [ofNat_even_charTwo]
  have hc2 : (a ^ 2 * b + b ^ 2 * c) + (a ^ 2 * b + a * c ^ 2) = p₂ := by
    dsimp only [a, b, c, p₂]; rw [← CharTwo.add_eq_zero]; ring_nf
    simp (disch := decide) [ofNat_even_charTwo]
  have hc1 : b * c * (a ^ 2 + b ^ 2) + a * b * (a ^ 2 + c ^ 2) = p₁ := by
    dsimp only [a, b, c, p₁]; rw [← CharTwo.add_eq_zero]; ring_nf
    simp (disch := decide) [ofNat_even_charTwo]
  have hp₄_deg : p₄.natDegree = 2 := by dsimp only [p₄]; compute_degree!
  have hp₂_deg : p₂.natDegree = 5 := by dsimp only [p₂]; compute_degree!
  have hp₁_deg : p₁.natDegree = 6 := by dsimp only [p₁]; compute_degree!
  have hp₄_ne : p₄ ≠ 0 := ne_zero_of_natDegree_ge_one (by omega)
  have hp₂_ne : p₂ ≠ 0 := ne_zero_of_natDegree_ge_one (by omega)
  have hp₁_ne : p₁ ≠ 0 := ne_zero_of_natDegree_ge_one (by omega)
  have h1_abs : LaurentSeries.infAbs 2 (LaurentSeries.polyAtInf p₁ * β) = 32 := by
    rw [LaurentSeries.infAbs_mul hq, LaurentSeries.infAbs_polyAtInf hp₁_ne, hp₁_deg, hβ_abs]
    norm_num
  have hrest_abs :
      LaurentSeries.infAbs 2
          (LaurentSeries.polyAtInf p₄ * β ^ 4 + LaurentSeries.polyAtInf p₂ * β ^ 2) ≤ 8 := by
    refine (LaurentSeries.infAbs_add_le_max hq _ _).trans (max_le ?_ ?_)
    · rw [LaurentSeries.infAbs_mul hq, LaurentSeries.infAbs_polyAtInf hp₄_ne, hp₄_deg,
        LaurentSeries.infAbs_pow hq, hβ_abs]; norm_num
    · rw [LaurentSeries.infAbs_mul hq, LaurentSeries.infAbs_polyAtInf hp₂_ne, hp₂_deg,
        LaurentSeries.infAbs_pow hq, hβ_abs]; norm_num
  have hpoly_diff :
      LaurentSeries.polyAtInf p₁ * β +
          (LaurentSeries.polyAtInf p₄ * β ^ 4 + LaurentSeries.polyAtInf p₂ * β ^ 2) ≠
        0 :=
    add_ne_zero_of_infAbs_lt hq (by rw [h1_abs]; linarith)
  have hpoly_diff_const :
      LaurentSeries.polyAtInf p₁ * β +
          (LaurentSeries.polyAtInf p₄ * β ^ 4 + LaurentSeries.polyAtInf p₂ * β ^ 2 +
            LaurentSeries.polyAtInf p₀) ≠
        0 := by
    have hp₀_abs : LaurentSeries.infAbs 2 (LaurentSeries.polyAtInf p₀) = 8 := by
      rw [LaurentSeries.infAbs_polyAtInf hp₀_ne, hp₀_deg]; norm_num
    exact add_ne_zero_of_infAbs_lt hq (by
      have := (LaurentSeries.infAbs_add_le_max hq _ _).trans (max_le hrest_abs hp₀_abs.le)
      rw [h1_abs]; linarith)
  have hp4' : LaurentSeries.polyAtInf (b + c) + LaurentSeries.polyAtInf (a + b) =
      LaurentSeries.polyAtInf p₄ := by rw [← map_add, hc4]
  have hp2' :
      LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) +
          LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) =
        LaurentSeries.polyAtInf p₂ := by rw [← map_add, hc2]
  have hp1' :
      LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) +
          LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) =
        LaurentSeries.polyAtInf p₁ := by rw [← map_add, hc1]
  refine ⟨hδ_ne, ?_, ?_⟩
  · intro heq
    apply hpoly_diff_const
    set lhs_p :=
      LaurentSeries.polyAtInf (a + b) * β ^ 4 +
        LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) * β ^ 2 +
        LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * β +
        (LaurentSeries.polyAtInf (c * b * (a ^ 2 + b ^ 2)) +
          LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (a + b) * z₂)
    rw [cramerColDet_ex3_one_repaired] at heq
    have hsub := congrArg (· + lhs_p) heq
    rw [CharTwo.add_self_eq_zero] at hsub
    linear_combination hsub - β ^ 4 * hp4' - β ^ 2 * hp2' - β * hp1' - hδ_diff
  · intro heq
    apply hpoly_diff
    set lhs_t :=
      LaurentSeries.polyAtInf (a + b) * β ^ 4 +
        LaurentSeries.polyAtInf (a ^ 2 * b + a * c ^ 2) * β ^ 2 +
        LaurentSeries.polyAtInf (a * b * (a ^ 2 + c ^ 2)) * β +
        (LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * z₀ +
          LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (b + c) * z₂)
    rw [cramerColDet_ex3_one_repaired] at heq
    have hsub := congrArg (· + lhs_t) heq
    rw [CharTwo.add_self_eq_zero] at hsub
    have hcancel := CharTwo.add_self_eq_zero
      (LaurentSeries.polyAtInf (b * c * (a ^ 2 + b ^ 2)) * z₀ +
        LaurentSeries.polyAtInf (a ^ 2 * b + b ^ 2 * c) * z₁ +
        LaurentSeries.polyAtInf (b + c) * z₂)
    linear_combination hsub - hcancel - β ^ 4 * hp4' - β ^ 2 * hp2' - β * hp1'

/-- **Erratum 4 (`main.tex` L221, L225)**: for Example 3, the printed $\delta_2$ (missing $* z_0$
and writing $(b+c)z_2$ instead of $(a+c)z_2$) and consequently $\Delta(2, 3)$ fail at
$(a, b, c) = (t, t + 1, t^2)$ with $\Delta(3) \ne 0$. -/
theorem erratum_ex3_delta2_L221_L225 :
    ∃ a b c : Polynomial (ZMod 2),
      1 ≤ a.natDegree ∧ 1 ≤ b.natDegree ∧ 1 ≤ c.natDegree ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        cramerDet (ex3Seq a b c) 0 3 ≠ 0 ∧
        b + c ≠ a + c ∧
        let ε := ex3Seq a b c
        let β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
        let z₀ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 0)
        let z₁ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 1)
        let z₂ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 2)
        let δ₂_paper :=
          LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) +
            LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁ +
            LaurentSeries.polyAtInf (b + c) * z₂
        let δ₂_true :=
          LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * z₀ +
            LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁ +
            LaurentSeries.polyAtInf (a + c) * z₂
        δ₂_paper ≠ δ₂_true ∧
          cramerColDet ε 0 3 2 β ≠
            LaurentSeries.polyAtInf (a + c) * β ^ 4 +
              LaurentSeries.polyAtInf (a * c ^ 2 + b ^ 2 * c) * β ^ 2 +
              LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * β + δ₂_paper := by
  let a : Polynomial (ZMod 2) := Polynomial.X
  let b : Polynomial (ZMod 2) := Polynomial.X + 1
  let c : Polynomial (ZMod 2) := Polynomial.X ^ 2
  obtain ⟨ha, hb, hc, hab, hac, hbc, hdet, hbc_ac⟩ := erratum_ex3_witness_props
  refine ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hdet, hbc_ac, ?_⟩
  dsimp only
  let _ : CharP (LaurentSeries (ZMod 2)) 2 := charP_laurentSeries_zmodTwo
  set ε := ex3Seq a b c
  set β := (LaurentSeries.cfLimit (derivedSeq ε))⁻¹
  set z₀ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 0)
  set z₁ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 1)
  set z₂ := LaurentSeries.ratFuncAtInf (zTerm ε 0 3 2)
  have ha_ne : a ≠ 0 := ne_zero_of_natDegree_ge_one ha
  have hb_ne : b ≠ 0 := ne_zero_of_natDegree_ge_one hb
  have hc_ne : c ≠ 0 := ne_zero_of_natDegree_ge_one hc
  have ha_inf : LaurentSeries.polyAtInf a ≠ 0 := polyAtInf_ne_zero ha_ne
  have hb_inf : LaurentSeries.polyAtInf b ≠ 0 := polyAtInf_ne_zero hb_ne
  obtain ⟨hz0, _, hz2, _⟩ := zTerm_ex3 a hb_ne c
  have hz0_inf : z₀ =
      1 / LaurentSeries.polyAtInf a + 1 / LaurentSeries.polyAtInf (b * a ^ 2) := by
    dsimp only [z₀]
    rw [hz0, map_add, map_div₀, map_div₀, map_one, LaurentSeries.ratFuncAtInf_algebraMap,
      LaurentSeries.ratFuncAtInf_algebraMap]
  have hz2_inf : z₂ = 0 := by dsimp only [z₂]; rw [hz2, map_zero]
  have hz0_ne_one : z₀ + 1 ≠ 0 := by
    intro h0
    have hmul := congrArg (LaurentSeries.polyAtInf (b * a ^ 2) * ·) h0
    rw [mul_zero, hz0_inf] at hmul
    have hp_ne : (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
      intro h; have hev := congrArg (Polynomial.eval (1 : ZMod 2)) h
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_zero] at hev
      exact absurd hev (by decide)
    have heq :
        LaurentSeries.polyAtInf (b * a ^ 2) *
            (1 / LaurentSeries.polyAtInf a + 1 / LaurentSeries.polyAtInf (b * a ^ 2) + 1) =
          LaurentSeries.polyAtInf (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
      have hpoly : b * a + 1 + b * a ^ 2 =
          (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
        dsimp only [a, b]; rw [← CharTwo.add_eq_zero]; ring_nf
        simp (disch := decide) [ofNat_even_charTwo]
      rw [← hpoly]
      simp only [map_add, map_mul, map_pow, map_one]
      field_simp [ha_inf, hb_inf]
    rw [heq] at hmul
    exact polyAtInf_ne_zero hp_ne hmul
  have hfac_ne : a * c * (c ^ 2 + b ^ 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ha_ne hc_ne) fun h ↦ ?_
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) h
    simp [b, c] at hev
  have hδ_diff_ne :
      LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) +
          LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (b + c) * z₂ ≠
        LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * z₀ +
          LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁ +
          LaurentSeries.polyAtInf (a + c) * z₂ := by
    intro heq
    have hsum := congrArg (· +
      (LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * z₀ +
        LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁ +
        LaurentSeries.polyAtInf (a + c) * z₂)) heq
    simp only [CharTwo.add_self_eq_zero, hz2_inf, mul_zero, add_zero] at hsum
    have hprod : LaurentSeries.polyAtInf (a * c * (c ^ 2 + b ^ 2)) * (z₀ + 1) = 0 := by
      have hcancel :=
        CharTwo.add_self_eq_zero (LaurentSeries.polyAtInf (c ^ 2 * a + b ^ 2 * c) * z₁)
      linear_combination hsum - hcancel
    exact mul_ne_zero (polyAtInf_ne_zero hfac_ne) hz0_ne_one hprod
  refine ⟨hδ_diff_ne, ?_⟩
  intro heq
  apply hδ_diff_ne
  rw [cramerColDet_ex3_two_repaired] at heq
  exact (add_left_cancel heq).symm

end Errata

end Papers.arxiv_2212_00516
