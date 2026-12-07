module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.OperatorEquations
public import Papers.arxiv_2207_04379.PadicPrelims
public import Papers.arxiv_2207_04379.TriadicCylinders

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Classification of Fixed Points of the $3$-adic Hard-Core Operator ($p = 3$)

This module establishes the unconditional solvability and fixed-point cardinality classification
for the nonlinear $3$-adic Hard-Core operator
$F_\lambda : C_0(\mathbb{N}, \mathbb{Q}_3) \to C_0(\mathbb{N}, \mathbb{Q}_3)$ from §3.1
(`arXiv:2207.04379v1`, Lemma 3 and Theorem 6, lines 363–394),
building on the triadic unit cylinders and integral cubic results of `TriadicCylinders`:

1. **Unconditional classification of $t^3 - t/3 = \theta + 2/27$ and `fixedPointSet lam` over
   $\mathbb{Q}_3$** (§3.1):
   `natCard_depressedCubicSet_three`, `exists_hcDepressedCubic_three_iff`,
   `natCard_fixedPointSet_three`, and the two regime corollaries
   `natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven` and
   `natCard_fixedPointSet_three_of_twentySeven_lt_norm`.
2. **All four shell-$27$ $C_0(\mathbb{N}, \mathbb{Q}_3)$ witnesses** ($|\theta + 2/27|_3 = 27$,
   realizing every root count $\{0, 1, 2, 3\}$):
   - `natCard_fixedPointSet_three_twentyThree_div_twentySeven_witness` ($\theta = 23/27$, `0`
     fixed points);
   - `natCard_fixedPointSet_three_fifty_div_twentySeven_counterexample` ($\theta = 50/27$, `1`
     fixed point);
   - `natCard_fixedPointSet_three_neg_four_div_twentySeven_counterexample` ($\theta = -4/27$, `2`
     distinct fixed points);
   - `natCard_fixedPointSet_three_twoThirtyNine_div_twentySeven_witness` ($\theta = 239/27$, `3`
     fixed points).

## Main declarations

- `Papers.arxiv_2207_04379.natCard_depressedCubicSet_three`,
  `Papers.arxiv_2207_04379.exists_hcDepressedCubic_three_iff`,
  `Papers.arxiv_2207_04379.natCard_fixedPointSet_three`,
  `Papers.arxiv_2207_04379.natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven`,
  `Papers.arxiv_2207_04379.natCard_fixedPointSet_three_of_twentySeven_lt_norm`.
- `Papers.arxiv_2207_04379.natCard_fixedPointSet_three_twentyThree_div_twentySeven_witness`,
  `Papers.arxiv_2207_04379.natCard_fixedPointSet_three_fifty_div_twentySeven_counterexample`,
  `Papers.arxiv_2207_04379.natCard_fixedPointSet_three_neg_four_div_twentySeven_counterexample`,
  `Papers.arxiv_2207_04379.natCard_fixedPointSet_three_twoThirtyNine_div_twentySeven_witness`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §3.1, Lemma 3 and Theorem 6 (lines 363–394):
    `exists_hcDepressedCubic_three_iff`, `natCard_depressedCubicSet_three`,
    `natCard_fixedPointSet_three`, `natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven`,
    `natCard_fixedPointSet_three_of_twentySeven_lt_norm`, and the four shell-$27$ witnesses at
    $\theta \in \{23/27, 50/27, -4/27, 239/27\}$.

## Source formalization notes

- **Lemma 3 and Theorem 6 (lines 368–394 of
  `arXiv:2207.04379v1`)**:
  In the proof of Lemma 3 (line 379), the shell $|\theta + 2/27|_3 = 27$ is dismissed on the
  ground that $(a^*, b^*) \notin \Delta$ for $a^* = -1 = 2 + 2 \cdot 3 + 2 \cdot 3^2 + \cdots$.
  In fact, taking $b^* = 79 \in \mathbb{Z}_3^*[1, 2, 2, 2]$ gives
  $(-1, b^*) \in \Delta_{11} \subseteq \Delta$ (`neg_one_mem_triadicDelta11_fst`), and the
  shell $|\theta + 2/27|_3 = 27$ admits $0$, $1$, $2$, or $3$ fixed points depending on whether
  $b^* \in \mathbb{Z}_3^*[1, 2, 2]$ or $b^* \in \mathbb{Z}_3^*[2, 0, 0]$ and on the valuation and
  residue of $b \pm 2/27 \in \mathbb{Z}_3$ (`natCard_fixedPointSet_three`, witnessed across
  $\theta \in \{23/27, 50/27, -4/27, 239/27\}$).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

/-! ### Unconditional classification of $t^3 - t/3 = \theta + 2/27$ and `fixedPointSet` ($p = 3$) -/

section TriadicClassification

private lemma padicInt_three_coe : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := rfl

private lemma norm_three_padicInt : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
  rw [← PadicInt.norm_coe, padicInt_three_coe, norm_three_val]

private lemma norm_ne_of_valuation_ne {x y : ℚ_[3]} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : x.valuation ≠ y.valuation) : ‖x‖ ≠ ‖y‖ := fun heq ↦ hv <| by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_right_inj₀ (by norm_num) (by norm_num)] at heq
  omega

private lemma padicInt_norm_add_eq_left {x y : ℤ_[3]} (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) :
    ‖x + y‖ = 1 := by
  have h := norm_add_eq_max_of_ne (x := (x : ℚ_[3])) (y := (y : ℚ_[3])) (by
    rw [PadicInt.norm_coe, PadicInt.norm_coe, hx]; exact hy.ne')
  rwa [← PadicInt.coe_add, PadicInt.norm_coe, PadicInt.norm_coe, PadicInt.norm_coe,
    hx, max_eq_left hy.le] at h

private lemma depressedCubic_ne_zero {t b : ℚ_[3]} (hb : b ≠ 0) (ht : t ^ 3 - t / 3 = b) :
    t ≠ 0 := by
  rintro rfl
  simp only [zero_pow (by decide : 3 ≠ 0), zero_div, sub_self] at ht
  exact hb ht.symm

private lemma twentySeven_mul_of_val_neg_three {b : ℚ_[3]} (hbv : b.valuation = -3) :
    (27 : ℚ_[3]) * b = (unitPart b : ℚ_[3]) := by
  have hfac := eq_zpow_valuation_mul_unitPart b
  rw [hbv, show ((3 : ℕ) : ℚ_[3]) ^ (-3 : ℤ) = (27 : ℚ_[3])⁻¹ by norm_num] at hfac
  calc (27 : ℚ_[3]) * b = 27 * ((27 : ℚ_[3])⁻¹ * (unitPart b : ℚ_[3])) := by rw [← hfac]
    _ = (unitPart b : ℚ_[3]) := mul_inv_cancel_left₀ (by norm_num) _

private lemma finite_depressedCubicSet_three (b : ℚ_[3]) :
    {t : ℚ_[3] | t ^ 3 - t / 3 = b}.Finite := by
  classical
  let f : Polynomial ℚ_[3] :=
    Polynomial.X ^ 3 - Polynomial.C (1 / 3 : ℚ_[3]) * Polynomial.X - Polynomial.C b
  have hf0 : f ≠ 0 := fun h ↦ by
    have hc3 := congrArg (fun P : Polynomial ℚ_[3] ↦ P.coeff 3) h
    simp [f] at hc3
  refine Set.Finite.subset f.roots.toFinset.finite_toSet fun t ht ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf0]
  change f.eval t = 0
  have heval : f.eval t = t ^ 3 - t / 3 - b := by
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [heval, sub_eq_zero]
  exact ht

private lemma natCard_depressedCubic_shell1 {b : ℚ_[3]} (hb : ‖b‖ ^ 2 < 27) :
    Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = b} = 1 := by
  classical
  rcases eq_or_ne b 0 with rfl | hb0
  · have hset : {t : ℚ_[3] | t ^ 3 - t / 3 = 0} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ht ↦ ?_, fun h ↦ by rw [h]; ring⟩
      rcases mul_eq_zero.mp (by linear_combination ht : t * (t ^ 2 - 1 / 3) = 0) with rfl | hsq
      · rfl
      · exfalso
        obtain ⟨hev, -⟩ := (exists_sq_eq_iff (by norm_num : (1 / 3 : ℚ_[3]) ≠ 0)).mp
          ⟨t, sub_eq_zero.mp hsq⟩
        rw [one_div, Padic.valuation_inv, valuation_three] at hev
        exact (by decide : ¬ Even (-1 : ℤ)) hev
    rw [hset, Nat.card_unique]
  have hval_b : -1 ≤ b.valuation := (norm_sq_lt_twentySeven_iff.mp hb).resolve_left hb0
  set a₃ : ℚ_[3] := -27 * b ^ 2
  have ha₃_ne : a₃ ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb0)
  have ha₃_val_eq : a₃.valuation = 3 + 2 * b.valuation := by
    rw [show a₃ = -(3 : ℚ_[3]) ^ 3 * b ^ 2 by dsimp only [a₃]; ring,
      Padic.valuation_mul (by norm_num) (pow_ne_zero 2 hb0), valuation_neg_eq,
      Padic.valuation_pow, valuation_three, Padic.valuation_pow]
    norm_num
  have ha₃_val : 0 < a₃.valuation := by omega
  have ha₃_lt1 : ‖a₃‖ < 1 := by
    simpa using (norm_three_lt_zpow_iff ha₃_ne (k := 0)).mpr (by simpa using ha₃_val)
  let a₃_int : ℤ_[3] := Padic.lift a₃ ha₃_lt1.le
  set P : Polynomial ℤ_[3] := Polynomial.C a₃_int * Polynomial.X ^ 3 + Polynomial.X - 1
  have hPeval (z : ℤ_[3]) : P.aeval z = a₃_int * z ^ 3 + z - 1 := by
    simp only [P, map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  have hPderiv : P.derivative.aeval (1 : ℤ_[3]) = 1 + 3 * a₃_int := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one]
    simp only [Nat.cast_ofNat, sub_zero, map_add, map_mul, map_pow, map_one,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hPderiv_norm : ‖P.derivative.aeval (1 : ℤ_[3])‖ = 1 := by
    rw [hPderiv]
    refine padicInt_norm_add_eq_left norm_one ((norm_mul_le _ _).trans_lt ?_)
    have halt : ‖a₃_int‖ < 1 := by rwa [← PadicInt.norm_coe, PadicInt.coe_lift]
    nlinarith [norm_nonneg (3 : ℤ_[3]), norm_nonneg a₃_int, PadicInt.norm_le_one (3 : ℤ_[3])]
  have hP1 : ‖P.aeval (1 : ℤ_[3])‖ < ‖P.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    rw [hPderiv_norm, one_pow, ← PadicInt.norm_coe]
    have hcoe : (P.aeval (1 : ℤ_[3]) : ℚ_[3]) = a₃ := by
      rw [hPeval, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_one, PadicInt.coe_lift]
      ring
    rwa [hcoe]
  obtain ⟨y₁, hy₁_root, -, -, hy₁_uniq⟩ := hensels_lemma hP1
  have h3b : -3 * b ≠ 0 := mul_ne_zero (by norm_num) hb0
  have hequiv : {t : ℚ_[3] | t ^ 3 - t / 3 = b} ≃ {y : ℚ_[3] | a₃ * y ^ 3 + y - 1 = 0} :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨t / (-3 * b), by
        have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
        dsimp only [a₃]
        apply mul_left_cancel₀ hb0
        calc b * (-27 * b ^ 2 * (t / (-3 * b)) ^ 3 + t / (-3 * b) - 1)
            = (t ^ 3 - t / 3) - b := by field_simp; ring
          _ = b * 0 := by rw [sub_eq_zero.mpr ht, mul_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨-3 * b * y, by
        have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
        dsimp only [a₃] at hy
        calc (-3 * b * y) ^ 3 - (-3 * b * y) / 3
            = b * (-27 * b ^ 2 * y ^ 3 + y - 1) + b := by field_simp; ring
          _ = b := by rw [hy, mul_zero, zero_add]⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (mul_div_cancel₀ t h3b)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (mul_div_cancel_left₀ y h3b) }
  have hset_y : {y : ℚ_[3] | a₃ * y ^ 3 + y - 1 = 0} = {(y₁ : ℚ_[3])} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ ?_⟩
    · have hy_le : ‖y‖ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hnorm_ne : ‖a₃ * y ^ 3‖ ≠ ‖y‖ := norm_ne_of_valuation_ne
          (mul_ne_zero ha₃_ne (pow_ne_zero 3 hy0)) hy0 (by
            rw [Padic.valuation_mul ha₃_ne (pow_ne_zero 3 hy0), Padic.valuation_pow, ha₃_val_eq]
            omega)
        have hgt1 : 1 < max ‖a₃ * y ^ 3‖ ‖y‖ := lt_max_of_lt_right hgt
        have hsum_ne : a₃ * y ^ 3 + y - 1 ≠ 0 := by
          rw [← norm_ne_zero_iff, sub_eq_add_neg,
            norm_add_eq_max_of_ne (by
              rw [norm_add_eq_max_of_ne hnorm_ne, norm_neg, norm_one]; exact hgt1.ne'),
            norm_add_eq_max_of_ne hnorm_ne, norm_neg, norm_one, max_eq_left hgt1.le]
          linarith
        exact hsum_ne hy
      have hy_near : ‖Padic.lift y hy_le - 1‖ < ‖P.derivative.aeval (1 : ℤ_[3])‖ := by
        rw [hPderiv_norm, ← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_lift,
          PadicInt.coe_one, show y - 1 = -(a₃ * y ^ 3) by linear_combination hy,
          norm_neg, norm_mul, norm_pow]
        calc ‖a₃‖ * ‖y‖ ^ 3 ≤ ‖a₃‖ * 1 ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_le 3) (norm_nonneg _)
          _ < 1 := by linarith
      have heq := hy₁_uniq (Padic.lift y hy_le) (by
        apply PadicInt.ext
        rw [hPeval, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
          PadicInt.coe_one, PadicInt.coe_zero, PadicInt.coe_lift, PadicInt.coe_lift]
        exact hy) hy_near
      exact (PadicInt.coe_lift hy_le).symm.trans (congrArg ((↑) : ℤ_[3] → ℚ_[3]) heq)
    · rw [h]
      have hy₁' := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hy₁_root
      rwa [hPeval, PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
        PadicInt.coe_one, PadicInt.coe_zero, PadicInt.coe_lift] at hy₁'
  rw [Nat.card_congr hequiv, hset_y, Nat.card_unique]

private lemma depressedCubic_valuation_cases {t b : ℚ_[3]} (hb0 : b ≠ 0)
    (ht : t ^ 3 - t / 3 = b) :
    (0 ≤ t.valuation ∧ b.valuation = t.valuation - 1) ∨
      (t.valuation ≤ -1 ∧ b.valuation = 3 * t.valuation) := by
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  have ht0 : t ≠ 0 := depressedCubic_ne_zero hb0 ht
  have hnorm_ne : ‖t ^ 3‖ ≠ ‖t / 3‖ := norm_ne_of_valuation_ne (pow_ne_zero 3 ht0)
    (div_ne_zero ht0 h3)
    (by rw [Padic.valuation_pow, valuation_div_eq ht0 h3, valuation_three]; omega)
  rcases le_or_gt 0 t.valuation with hge | hlt
  · left
    have hle : ‖t ^ 3‖ ≤ ‖t / 3‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 3 ht0),
        Padic.norm_eq_zpow_neg_valuation (div_ne_zero ht0 h3),
        zpow_le_zpow_iff_right₀ (by norm_num), Padic.valuation_pow,
        valuation_div_eq ht0 h3, valuation_three]
      omega
    have hv : ‖b‖ = ‖t / 3‖ := by rw [← ht, norm_sub_eq_max_of_ne hnorm_ne, max_eq_right hle]
    rw [Padic.norm_eq_zpow_neg_valuation hb0,
      Padic.norm_eq_zpow_neg_valuation (div_ne_zero ht0 h3),
      zpow_right_inj₀ (by norm_num) (by norm_num), valuation_div_eq ht0 h3, valuation_three] at hv
    exact ⟨hge, by omega⟩
  · right
    have hle : ‖t / 3‖ ≤ ‖t ^ 3‖ := by
      rw [Padic.norm_eq_zpow_neg_valuation (div_ne_zero ht0 h3),
        Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 3 ht0),
        zpow_le_zpow_iff_right₀ (by norm_num), Padic.valuation_pow,
        valuation_div_eq ht0 h3, valuation_three]
      omega
    have hv : ‖b‖ = ‖t ^ 3‖ := by rw [← ht, norm_sub_eq_max_of_ne hnorm_ne, max_eq_left hle]
    rw [Padic.norm_eq_zpow_neg_valuation hb0,
      Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 3 ht0),
      zpow_right_inj₀ (by norm_num) (by norm_num), Padic.valuation_pow] at hv
    exact ⟨by omega, by omega⟩

private lemma shell2_root_valuation_and_mod {b t : ℚ_[3]} (hb : b ≠ 0) (hbv : b.valuation = -3)
    (ht : t ^ 3 - t / 3 = b) :
    t.valuation = -1 ∧
      ((unitPart b ∈ triadicUnitCylinder [1, 2, 2] ∧
          ∃ v : ℤ_[3], t = (1 + 3 * (v : ℚ_[3])) / 3 ∧
            (v ^ 2 * (v + 1) : ℚ_[3]) = b + 2 / 27) ∨
       (unitPart b ∈ triadicUnitCylinder [2, 0, 0] ∧
          ∃ v : ℤ_[3], t = (-1 - 3 * (v : ℚ_[3])) / 3 ∧
            (v ^ 2 * (v + 1) : ℚ_[3]) = -(b - 2 / 27))) := by
  have ht0 : t ≠ 0 := depressedCubic_ne_zero hb ht
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  have h27 : (27 : ℚ_[3]) ≠ 0 := by norm_num
  have htv : t.valuation = -1 := by
    rcases depressedCubic_valuation_cases hb ht with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  refine ⟨htv, ?_⟩
  have hu_norm : ‖3 * t‖ = 1 := by
    rw [norm_mul, norm_three_val, Padic.norm_eq_zpow_neg_valuation ht0, htv]; norm_num
  let u : ℤ_[3] := Padic.lift (3 * t) hu_norm.le
  have hu_unit : IsUnit u :=
    PadicInt.isUnit_iff.mpr (by rw [← PadicInt.norm_coe, PadicInt.coe_lift]; exact hu_norm)
  have hb_eq : (27 : ℚ_[3]) * b = (unitPart b : ℚ_[3]) := twentySeven_mul_of_val_neg_three hbv
  have hu_cubic : u ^ 3 - 3 * u = unitPart b := by
    apply PadicInt.ext
    change PadicInt.Coe.ringHom (u ^ 3 - 3 * u) = PadicInt.Coe.ringHom (unitPart b)
    rw [map_sub, map_pow, map_mul, map_ofNat]
    change (u : ℚ_[3]) ^ 3 - 3 * (u : ℚ_[3]) = (unitPart b : ℚ_[3])
    rw [PadicInt.coe_lift, ← hb_eq]
    field_simp at ht
    linear_combination 9 * ht
  have hub_unit : IsUnit (unitPart b) := isUnit_unitPart_of_ne_zero hb
  rcases padicInt_mod_three_cases u with hd0 | ⟨v, hv⟩ | ⟨v, hv⟩
  · exact absurd hd0 (PadicInt.not_isUnit_iff_dvd.mpr · hu_unit)
  · left
    have hu_eq : u = 1 + 3 * v := eq_add_of_sub_eq' hv
    have hub_eq : unitPart b + 2 = 27 * (v ^ 2 * (v + 1)) := by rw [← hu_cubic, hu_eq]; ring
    have hcyl : unitPart b ∈ triadicUnitCylinder [1, 2, 2] := by
      rw [mem_triadicUnitCylinder_three_iff hub_unit (by decide) (by decide) (by decide)]
      exact ⟨v ^ 2 * (v + 1) - 1, by linear_combination hub_eq⟩
    refine ⟨hcyl, v, ?_, ?_⟩
    · have hu_q := congrArg PadicInt.Coe.ringHom hu_eq
      rw [map_add, map_one, map_mul, map_ofNat] at hu_q
      change (u : ℚ_[3]) = 1 + 3 * (v : ℚ_[3]) at hu_q
      rw [PadicInt.coe_lift] at hu_q
      field_simp; linear_combination hu_q
    · have hub_q := congrArg PadicInt.Coe.ringHom hub_eq
      rw [map_add, map_ofNat, map_mul, map_ofNat, map_mul, map_pow, map_add, map_one] at hub_q
      change (unitPart b : ℚ_[3]) + 2 = 27 * ((v : ℚ_[3]) ^ 2 * ((v : ℚ_[3]) + 1)) at hub_q
      rw [← hb_eq] at hub_q
      field_simp; linear_combination -hub_q
  · right
    have hu_eq : u = -1 - 3 * (-v - 1) := by linear_combination eq_add_of_sub_eq' hv
    have hub_eq : unitPart b - 2 = -27 * ((-v - 1) ^ 2 * ((-v - 1) + 1)) := by
      rw [← hu_cubic, hu_eq]; ring
    have hcyl : unitPart b ∈ triadicUnitCylinder [2, 0, 0] := by
      rw [mem_triadicUnitCylinder_three_iff hub_unit (by decide) (by decide) (by decide)]
      exact ⟨-((-v - 1) ^ 2 * ((-v - 1) + 1)), by linear_combination hub_eq⟩
    refine ⟨hcyl, -v - 1, ?_, ?_⟩
    · have hu_q := congrArg PadicInt.Coe.ringHom hu_eq
      rw [map_sub, map_neg, map_one, map_mul, map_ofNat] at hu_q
      change (u : ℚ_[3]) = -1 - 3 * ((-v - 1 : ℤ_[3]) : ℚ_[3]) at hu_q
      rw [PadicInt.coe_lift] at hu_q
      field_simp; linear_combination hu_q
    · have hub_q := congrArg PadicInt.Coe.ringHom hub_eq
      rw [map_sub, map_ofNat, map_mul, map_neg, map_ofNat, map_mul, map_pow, map_add,
        map_one] at hub_q
      change (unitPart b : ℚ_[3]) - 2 =
          -27 * (((-v - 1 : ℤ_[3]) : ℚ_[3]) ^ 2 * (((-v - 1 : ℤ_[3]) : ℚ_[3]) + 1)) at hub_q
      rw [← hb_eq] at hub_q
      field_simp; linear_combination hub_q

private lemma natCard_depressedCubic_equiv_integral (b : ℚ_[3]) (r : ℤ_[3]) (s : ℚ_[3])
    (hs : s = 1 ∨ s = -1)
    (hfwd : ∀ {t : ℚ_[3]}, t ^ 3 - t / 3 = b →
      ∃ v : ℤ_[3], t = (s + 3 * s * (v : ℚ_[3])) / 3 ∧
        (v ^ 2 * (v + 1) : ℚ_[3]) = (r : ℚ_[3]))
    (hbwd : ∀ {v : ℤ_[3]}, v ^ 2 * (v + 1) = r →
      ((s + 3 * s * (v : ℚ_[3])) / 3) ^ 3 - ((s + 3 * s * (v : ℚ_[3])) / 3) / 3 = b) :
    Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = b} = triadicCubicIntegralCard (r : ℚ_[3]) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  have hv_le_of : ∀ {t : ℚ_[3]}, t ^ 3 - t / 3 = b →
      ‖(3 * t - s) / (3 * s)‖ ≤ 1 ∧
        (((3 * t - s) / (3 * s)) ^ 2 * ((3 * t - s) / (3 * s) + 1)) = (r : ℚ_[3]) := by
    intro t ht
    obtain ⟨v₀, hv₀, hveq⟩ := hfwd ht
    have hveq' : (3 * t - s) / (3 * s) = (v₀ : ℚ_[3]) := by rw [hv₀]; field_simp; ring
    refine ⟨by rw [hveq', PadicInt.norm_coe]; exact PadicInt.norm_le_one v₀, ?_⟩
    rwa [hveq']
  have hequiv : {t : ℚ_[3] | t ^ 3 - t / 3 = b} ≃ {v : ℤ_[3] | v ^ 2 * (v + 1) = r} :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨Padic.lift ((3 * t - s) / (3 * s)) (hv_le_of ht).1, by
        apply PadicInt.ext
        simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one,
          PadicInt.coe_lift]
        exact (hv_le_of ht).2⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨(s + 3 * s * (v : ℚ_[3])) / 3, hbwd hv⟩
      left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
        dsimp only; rw [PadicInt.coe_lift]; field_simp; ring
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| by
        apply PadicInt.ext; rw [PadicInt.coe_lift]; field_simp; ring }
  rw [Nat.card_congr hequiv, natCard_sq_mul_add_one_eq]

private lemma natCard_depressedCubic_shell2 {b : ℚ_[3]} (hb : ‖b‖ = 27) :
    Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = b} =
      @ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 2, 2]) (Classical.propDecidable _)
        (triadicCubicIntegralCard (b + 2 / 27))
        (@ite ℕ (unitPart b ∈ triadicUnitCylinder [2, 0, 0]) (Classical.propDecidable _)
          (triadicCubicIntegralCard (-(b - 2 / 27))) 0) := by
  classical
  obtain ⟨hb0, hbv⟩ := norm_eq_twentySeven_iff.mp hb
  have hub_unit : IsUnit (unitPart b) := isUnit_unitPart_of_ne_zero hb0
  have hb_eq : (27 : ℚ_[3]) * b = (unitPart b : ℚ_[3]) := twentySeven_mul_of_val_neg_three hbv
  have h27 : (27 : ℚ_[3]) ≠ 0 := by norm_num
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  by_cases hc1 : unitPart b ∈ triadicUnitCylinder [1, 2, 2]
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc1 h]
    obtain ⟨k, hk⟩ :=
      (mem_triadicUnitCylinder_three_iff hub_unit (by decide) (by decide) (by decide)).mp hc1
    have hc_eq : b + 2 / 27 = ((k + 1 : ℤ_[3]) : ℚ_[3]) := by
      have hk_q := congrArg PadicInt.Coe.ringHom hk
      rw [map_sub, map_natCast, map_mul, map_ofNat] at hk_q
      change (unitPart b : ℚ_[3]) - (25 : ℕ) = 27 * (k : ℚ_[3]) at hk_q
      rw [← hb_eq] at hk_q
      norm_num at hk_q; rw [PadicInt.coe_add, PadicInt.coe_one]; field_simp; linear_combination hk_q
    rw [hc_eq]
    refine natCard_depressedCubic_equiv_integral b (k + 1) 1 (Or.inl rfl) (fun ht ↦ ?_)
      (fun {v} hv ↦ ?_)
    · rcases (shell2_root_valuation_and_mod hb0 hbv ht).2 with ⟨_, v₀, hv₀, hveq⟩ | ⟨hc2, _⟩
      · exact ⟨v₀, by rw [hv₀]; ring, by rwa [← hc_eq]⟩
      · have d1 := (mem_triadicUnitCylinder_iff.mp hc1).2 ⟨0, by decide⟩
        have d2 := (mem_triadicUnitCylinder_iff.mp hc2).2 ⟨0, by decide⟩
        simp [-PadicInt.digit_zero] at d1 d2; omega
    · have hv_q := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hv
      rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one, ← hc_eq] at hv_q
      field_simp at hv_q ⊢; linear_combination hv_q
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc1]
    by_cases hc2 : unitPart b ∈ triadicUnitCylinder [2, 0, 0]
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc2 h]
      obtain ⟨k, hk⟩ :=
        (mem_triadicUnitCylinder_three_iff hub_unit (by decide) (by decide) (by decide)).mp hc2
      have hd_eq : -(b - 2 / 27) = ((-k : ℤ_[3]) : ℚ_[3]) := by
        have hk_q := congrArg PadicInt.Coe.ringHom hk
        rw [map_sub, map_natCast, map_mul, map_ofNat] at hk_q
        change (unitPart b : ℚ_[3]) - (2 : ℕ) = 27 * (k : ℚ_[3]) at hk_q
        rw [← hb_eq] at hk_q
        norm_num at hk_q; rw [PadicInt.coe_neg]; field_simp; linear_combination -hk_q
      rw [hd_eq]
      refine natCard_depressedCubic_equiv_integral b (-k) (-1) (Or.inr rfl) (fun ht ↦ ?_)
        (fun {v} hv ↦ ?_)
      · rcases (shell2_root_valuation_and_mod hb0 hbv ht).2 with ⟨hc1', _⟩ | ⟨_, v₀, hv₀, hveq⟩
        · exact absurd hc1' hc1
        · exact ⟨v₀, by rw [hv₀]; ring, by rwa [← hd_eq]⟩
      · have hv_q := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hv
        rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one, ← hd_eq]
          at hv_q
        field_simp at hv_q ⊢; linear_combination -hv_q
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc2]
      have hemp : IsEmpty {t : ℚ_[3] | t ^ 3 - t / 3 = b} :=
        ⟨fun ⟨t, ht⟩ ↦ (shell2_root_valuation_and_mod hb0 hbv ht).2.elim
          (fun ⟨h1, _⟩ ↦ hc1 h1) (fun ⟨h2, _⟩ ↦ hc2 h2)⟩
      exact Nat.card_of_isEmpty

private lemma natCard_depressedCubic_val_neg_two {b : ℚ_[3]} (hb0 : b ≠ 0)
    (hbv : b.valuation = -2) :
    Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = b} = 0 := by
  have hemp : IsEmpty {t : ℚ_[3] | t ^ 3 - t / 3 = b} := ⟨fun ⟨t, ht⟩ ↦ by
    rcases depressedCubic_valuation_cases hb0 ht with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩
  exact @Nat.card_of_isEmpty _ hemp

private lemma natCard_depressedCubic_shell3 {b : ℚ_[3]} (hb : 27 < ‖b‖) :
    Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = b} =
      @ite ℕ (3 ∣ b.valuation ∧
          unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2])
        (Classical.propDecidable _) 1 0 := by
  classical
  obtain ⟨hb0, hbv4⟩ := twentySeven_lt_norm_iff.mp hb
  have h3 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  have hval_rel : ∀ t : ℚ_[3], t ^ 3 - t / 3 = b → b.valuation = 3 * t.valuation := by
    intro t ht
    rcases depressedCubic_valuation_cases hb0 ht with ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · exact h
  by_cases hdiv : 3 ∣ b.valuation
  · obtain ⟨k, hk⟩ := hdiv
    set m : ℕ := (-k).toNat
    have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
    have hbv_m : b.valuation = -3 * (m : ℤ) := by dsimp only [m]; omega
    have hb_eq : (3 : ℚ_[3]) ^ (3 * m) * b = (unitPart b : ℚ_[3]) := by
      have hfac := eq_zpow_valuation_mul_unitPart b
      rw [hbv_m] at hfac
      have hz : ((3 : ℕ) : ℚ_[3]) ^ (-3 * (m : ℤ)) = ((3 : ℚ_[3]) ^ (3 * m))⁻¹ := by
        rw [Nat.cast_ofNat, neg_mul, ← zpow_natCast, ← zpow_neg, Nat.cast_mul, Nat.cast_ofNat]
      calc (3 : ℚ_[3]) ^ (3 * m) * b
          = (3 : ℚ_[3]) ^ (3 * m) * (((3 : ℚ_[3]) ^ (3 * m))⁻¹ * (unitPart b : ℚ_[3])) := by
              rw [← hz, ← hfac]
        _ = (unitPart b : ℚ_[3]) := mul_inv_cancel_left₀ (pow_ne_zero _ h3) _
    have hpow_rel : (3 : ℚ_[3]) ^ (2 * m - 1) * (3 : ℚ_[3]) ^ m = (3 : ℚ_[3]) ^ (3 * m) / 3 := by
      rw [← pow_add, show 2 * m - 1 + m = 3 * m - 1 by omega, eq_div_iff h3, ← pow_succ,
        Nat.sub_add_cancel (by omega)]
    have hequiv_u : {t : ℚ_[3] | t ^ 3 - t / 3 = b} ≃
        {u : ℤ_[3] | u ^ 3 - 3 ^ (2 * m - 1) * u = unitPart b} :=
      { toFun := fun ⟨t, ht⟩ ↦
          have htv : t.valuation = -(m : ℤ) := by have := hval_rel t ht; omega
          have ht0 : t ≠ 0 := depressedCubic_ne_zero hb0 ht
          have hu_norm : ‖(3 : ℚ_[3]) ^ m * t‖ = 1 := by
            rw [norm_mul, norm_pow, norm_three_val, Padic.norm_eq_zpow_neg_valuation ht0, htv,
              neg_neg, zpow_natCast, show ((3 : ℕ) : ℝ) = 3 by norm_num, ← mul_pow,
              inv_mul_cancel₀ (by norm_num), one_pow]
          ⟨Padic.lift ((3 : ℚ_[3]) ^ m * t) hu_norm.le, by
            apply PadicInt.ext
            rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_pow,
              padicInt_three_coe, PadicInt.coe_lift, ← hb_eq, ← ht]
            calc ((3 : ℚ_[3]) ^ m * t) ^ 3 -
                  (3 : ℚ_[3]) ^ (2 * m - 1) * ((3 : ℚ_[3]) ^ m * t)
                = (3 : ℚ_[3]) ^ (3 * m) * t ^ 3 -
                    ((3 : ℚ_[3]) ^ (2 * m - 1) * (3 : ℚ_[3]) ^ m) * t := by ring
              _ = (3 : ℚ_[3]) ^ (3 * m) * (t ^ 3 - t / 3) := by rw [hpow_rel]; ring⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨(u : ℚ_[3]) / (3 : ℚ_[3]) ^ m, by
          have hu_q := congrArg PadicInt.Coe.ringHom hu
          rw [map_sub, map_pow, map_mul, map_pow, map_ofNat] at hu_q
          change (u : ℚ_[3]) ^ 3 - (3 : ℚ_[3]) ^ (2 * m - 1) * (u : ℚ_[3]) =
            (unitPart b : ℚ_[3]) at hu_q
          rw [← hb_eq] at hu_q
          apply mul_left_cancel₀ (pow_ne_zero (3 * m) h3)
          calc (3 : ℚ_[3]) ^ (3 * m) * (((u : ℚ_[3]) / (3 : ℚ_[3]) ^ m) ^ 3 -
                ((u : ℚ_[3]) / (3 : ℚ_[3]) ^ m) / 3)
              = ((3 : ℚ_[3]) ^ m) ^ 3 * ((u : ℚ_[3]) / (3 : ℚ_[3]) ^ m) ^ 3 -
                  ((3 : ℚ_[3]) ^ (3 * m) / 3) * ((u : ℚ_[3]) / (3 : ℚ_[3]) ^ m) := by ring
            _ = (u : ℚ_[3]) ^ 3 - (3 : ℚ_[3]) ^ (2 * m - 1) * (u : ℚ_[3]) := by
                  rw [← mul_pow, mul_div_cancel₀ _ (pow_ne_zero m h3), ← hpow_rel, mul_assoc,
                    mul_div_cancel₀ _ (pow_ne_zero m h3)]
            _ = (3 : ℚ_[3]) ^ (3 * m) * b := hu_q⟩
        left_inv := fun ⟨t, _⟩ ↦ Subtype.ext <| by
          dsimp only; rw [PadicInt.coe_lift]; exact mul_div_cancel_left₀ t (pow_ne_zero m h3)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext <| by
          apply PadicInt.ext; rw [PadicInt.coe_lift]
          exact mul_div_cancel₀ (u : ℚ_[3]) (pow_ne_zero m h3) }
    have hub_unit : IsUnit (unitPart b) := isUnit_unitPart_of_ne_zero hb0
    have h27_dvd_pow : (27 : ℤ_[3]) ∣ (3 : ℤ_[3]) ^ (2 * m - 1) := by
      rw [show (27 : ℤ_[3]) = (3 : ℤ_[3]) ^ 3 by norm_num]; exact pow_dvd_pow 3 (by omega)
    have hcube_mod27 : ∀ u : ℤ_[3], u ^ 3 - 3 ^ (2 * m - 1) * u = unitPart b →
        unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2] ∧
          (9 : ℤ_[3]) ∣ u - (((unitPart b).digit 0 + 3 * (unitPart b).digit 2 : ℕ) : ℤ_[3]) := by
      intro u hu
      have hu_unit : IsUnit u := by
        by_contra hnu
        have hdvd3 := PadicInt.not_isUnit_iff_dvd.mp hnu
        exact PadicInt.not_isUnit_iff_dvd.mpr (hu ▸ dvd_sub (dvd_pow hdvd3 (by decide))
          (dvd_mul_of_dvd_right hdvd3 _)) hub_unit
      have h27_u : (27 : ℤ_[3]) ∣ u - (u.appr 3 : ℤ_[3]) := by
        rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 by norm_num]
        exact PadicInt.dvd_sub_appr u 3
      have happr3 : u.appr 3 = u.digit 0 + u.digit 1 * 3 + u.digit 2 * 9 := by
        rw [PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]; ring
      have hd0_lt := u.digit_lt 0
      have hd1_lt := u.digit_lt 1
      have hd0_ne : u.digit 0 ≠ 0 := fun h0 ↦ by
        have hdvd : (3 : ℤ_[3]) ∣ u := by
          simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (z := u) (d := 0)
            (by decide : 0 < 3)).mpr h0
        exact PadicInt.not_isUnit_iff_dvd.mpr hdvd hu_unit
      obtain ⟨q, hq⟩ := h27_u
      obtain ⟨r0, hr0⟩ := h27_dvd_pow
      have hu_exp : u = (u.digit 0 : ℤ_[3]) + 3 * (u.digit 1 : ℤ_[3]) +
          9 * (u.digit 2 : ℤ_[3]) + 27 * q := by
        have happr_q : (u.appr 3 : ℤ_[3]) = (u.digit 0 : ℤ_[3]) + 3 * (u.digit 1 : ℤ_[3]) +
            9 * (u.digit 2 : ℤ_[3]) := by
          rw [happr3]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
        linear_combination hq + happr_q
      have h9_u : (9 : ℤ_[3]) ∣ u - ((u.digit 0 + 3 * u.digit 1 : ℕ) : ℤ_[3]) := by
        refine ⟨u.digit 2 + 3 * q, ?_⟩
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linear_combination hu_exp
      have h27_cube : (27 : ℤ_[3]) ∣ unitPart b -
          ((u.digit 0 ^ 3 + 9 * u.digit 0 ^ 2 * u.digit 1 : ℕ) : ℤ_[3]) := by
        refine ⟨q * (u ^ 2 + u * ((u.digit 0 : ℤ_[3]) + 3 * (u.digit 1 : ℤ_[3]) +
            9 * (u.digit 2 : ℤ_[3])) + ((u.digit 0 : ℤ_[3]) + 3 * (u.digit 1 : ℤ_[3]) +
            9 * (u.digit 2 : ℤ_[3])) ^ 2) - r0 * u +
          ((u.digit 0 ^ 2 * u.digit 2 + u.digit 0 * u.digit 1 ^ 2 +
            6 * u.digit 0 * u.digit 1 * u.digit 2 + 9 * u.digit 0 * u.digit 2 ^ 2 +
            u.digit 1 ^ 3 + 9 * u.digit 1 ^ 2 * u.digit 2 +
            27 * u.digit 1 * u.digit 2 ^ 2 + 27 * u.digit 2 ^ 3 : ℕ) : ℤ_[3]), ?_⟩
        rw [← hu, hr0]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        set s : ℤ_[3] := (u.digit 0 : ℤ_[3]) + 3 * (u.digit 1 : ℤ_[3]) + 9 * (u.digit 2 : ℤ_[3])
        have hdiff : u ^ 3 - s ^ 3 = 27 * q * (u ^ 2 + u * s + s ^ 2) := by
          linear_combination (u ^ 2 + u * s + s ^ 2) * hu_exp
        dsimp only [s] at hdiff; linear_combination hdiff
      rcases (by omega : u.digit 0 = 1 ∨ u.digit 0 = 2) with hd0 | hd0
      · have h27_1 : (27 : ℤ_[3]) ∣ unitPart b - ((1 + 3 * 0 + 9 * u.digit 1 : ℕ) : ℤ_[3]) := by
          have hn : u.digit 0 ^ 3 + 9 * u.digit 0 ^ 2 * u.digit 1 =
              1 + 3 * 0 + 9 * u.digit 1 := by rw [hd0]; ring
          rwa [hn] at h27_cube
        have hcyl3 := (mem_triadicUnitCylinder_three_iff hub_unit
          (by decide) (by decide) hd1_lt).mpr h27_1
        have hb_d0 : (unitPart b).digit 0 = 1 := by
          simpa [-PadicInt.digit_zero] using (mem_triadicUnitCylinder_iff.mp hcyl3).2 ⟨0, by simp⟩
        have hb_d2 : (unitPart b).digit 2 = u.digit 1 := by
          simpa [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd1_lt] using
            (mem_triadicUnitCylinder_iff.mp hcyl3).2 ⟨2, by simp⟩
        refine ⟨Or.inl ((mem_triadicUnitCylinder_two_iff hub_unit (by decide) (by decide)).mpr ?_),
          by rw [hb_d0, hb_d2]; have h9' := h9_u; rwa [hd0] at h9'⟩
        obtain ⟨q', hq'⟩ := h27_1
        exact ⟨3 * q' + u.digit 1, by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq' ⊢; linear_combination hq'⟩
      · have h27_2 : (27 : ℤ_[3]) ∣ unitPart b - ((2 + 3 * 2 + 9 * u.digit 1 : ℕ) : ℤ_[3]) := by
          obtain ⟨q', hq'⟩ := h27_cube
          refine ⟨q' + u.digit 1, ?_⟩
          have hn : ((u.digit 0 ^ 3 + 9 * u.digit 0 ^ 2 * u.digit 1 : ℕ) : ℤ_[3]) =
              ((2 + 3 * 2 + 9 * u.digit 1 : ℕ) : ℤ_[3]) + 27 * (u.digit 1 : ℤ_[3]) := by
            rw [hd0]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
          rw [hn] at hq'; linear_combination hq'
        have hcyl3 := (mem_triadicUnitCylinder_three_iff hub_unit
          (by decide) (by decide) hd1_lt).mpr h27_2
        have hb_d0 : (unitPart b).digit 0 = 2 := by
          simpa [-PadicInt.digit_zero] using (mem_triadicUnitCylinder_iff.mp hcyl3).2 ⟨0, by simp⟩
        have hb_d2 : (unitPart b).digit 2 = u.digit 1 := by
          simpa [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd1_lt] using
            (mem_triadicUnitCylinder_iff.mp hcyl3).2 ⟨2, by simp⟩
        refine ⟨Or.inr ((mem_triadicUnitCylinder_two_iff hub_unit (by decide) (by decide)).mpr ?_),
          by rw [hb_d0, hb_d2]; have h9' := h9_u; rwa [hd0] at h9'⟩
        obtain ⟨q', hq'⟩ := h27_2
        exact ⟨3 * q' + u.digit 1, by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq' ⊢; linear_combination hq'⟩
    by_cases hcyl : unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
          fun h ↦ absurd ⟨⟨k, hk⟩, hcyl⟩ h,
        Nat.card_congr hequiv_u]
      set u₀ : ℕ := (unitPart b).digit 0
      set u₁ : ℕ := (unitPart b).digit 2
      let c : ℤ_[3] := ((u₀ + 3 * u₁ : ℕ) : ℤ_[3])
      have hu01 : (u₀ = 1 ∧ (unitPart b).digit 1 = 0) ∨
          (u₀ = 2 ∧ (unitPart b).digit 1 = 2) := by
        rcases hcyl with h10 | h22
        · exact Or.inl ⟨by simpa [-PadicInt.digit_zero, u₀] using
              (mem_triadicUnitCylinder_iff.mp h10).2 ⟨0, by decide⟩,
            by simpa [-PadicInt.digit_zero] using
              (mem_triadicUnitCylinder_iff.mp h10).2 ⟨1, by decide⟩⟩
        · exact Or.inr ⟨by simpa [-PadicInt.digit_zero, u₀] using
              (mem_triadicUnitCylinder_iff.mp h22).2 ⟨0, by decide⟩,
            by simpa [-PadicInt.digit_zero] using
              (mem_triadicUnitCylinder_iff.mp h22).2 ⟨1, by decide⟩⟩
      have hc_cube : (27 : ℤ_[3]) ∣ c ^ 3 - unitPart b := by
        have h := PadicInt.dvd_sub_appr (unitPart b) 3
        rw [show ((3 : ℕ) : ℤ_[3]) ^ 3 = 27 by norm_num, PadicInt.appr_eq_sum_digit_mul_pow,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
        obtain ⟨q, hq⟩ := h
        simp only [Nat.cast_add, Nat.cast_mul] at hq
        change unitPart b - ((u₀ : ℤ_[3]) * 1 + ((unitPart b).digit 1 : ℤ_[3]) * 3 +
          (u₁ : ℤ_[3]) * 9) = 27 * q at hq
        rcases hu01 with ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩
        · refine ⟨-q + u₁ ^ 2 + u₁ ^ 3, ?_⟩
          dsimp only [c]; rw [hd0]; rw [hd0, hd1] at hq
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq ⊢; linear_combination -hq
        · refine ⟨-q + u₁ + 2 * u₁ ^ 2 + u₁ ^ 3, ?_⟩
          dsimp only [c]; rw [hd0]; rw [hd0, hd1] at hq
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hq ⊢; linear_combination -hq
      have hc_unit : IsUnit c := PadicInt.isUnit_natCast_of_coprime
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
          (by rcases hu01 with ⟨hd0, _⟩ | ⟨hd0, _⟩ <;> omega))
      set P : Polynomial ℤ_[3] :=
        Polynomial.X ^ 3 - Polynomial.C ((3 : ℤ_[3]) ^ (2 * m - 1)) * Polynomial.X -
          Polynomial.C (unitPart b)
      have hPeval (z : ℤ_[3]) : P.aeval z = z ^ 3 - 3 ^ (2 * m - 1) * z - unitPart b := by
        simp only [P, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_self, RingHom.id_apply]
      have hPderiv : P.derivative.aeval c = 3 * (c ^ 2 - 3 ^ (2 * m - 2)) := by
        dsimp only [P]
        rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
          Polynomial.derivative_C_mul_X, Polynomial.derivative_C]
        simp only [Nat.cast_ofNat, sub_zero, map_sub, map_mul, map_pow, Polynomial.aeval_X,
          Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have hpow : (3 : ℤ_[3]) ^ (2 * m - 1) = 3 * (3 : ℤ_[3]) ^ (2 * m - 2) := by
          rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
        rw [hpow]; ring
      have hPderiv_norm : ‖P.derivative.aeval c‖ = (3 : ℝ)⁻¹ := by
        have hp2 : ‖-((3 : ℤ_[3]) ^ (2 * m - 2))‖ < 1 := by
          rw [norm_neg, PadicInt.norm_lt_one_iff_dvd, show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num]
          exact dvd_pow_self 3 (by omega)
        rw [hPderiv, norm_mul, norm_three_padicInt, sub_eq_add_neg,
          padicInt_norm_add_eq_left (by rw [norm_pow, PadicInt.isUnit_iff.mp hc_unit, one_pow])
            hp2,
          mul_one]
      have hPc_le : ‖P.aeval c‖ ≤ (27 : ℝ)⁻¹ := by
        obtain ⟨q, hq⟩ := dvd_sub hc_cube (dvd_mul_of_dvd_left h27_dvd_pow c)
        rw [hPeval, show c ^ 3 - 3 ^ (2 * m - 1) * c - unitPart b =
            (c ^ 3 - unitPart b) - 3 ^ (2 * m - 1) * c by ring, hq, norm_mul,
          show (27 : ℤ_[3]) = (3 : ℤ_[3]) ^ 3 by norm_num, norm_pow, norm_three_padicInt,
          show ((3 : ℝ)⁻¹) ^ 3 = (27 : ℝ)⁻¹ by norm_num]
        exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one q)
      have hP_hensel : ‖P.aeval c‖ < ‖P.derivative.aeval c‖ ^ 2 := by
        rw [hPderiv_norm]; linarith
      obtain ⟨u_star, hu_root, -, -, hu_uniq⟩ := hensels_lemma hP_hensel
      have hset_u : {u : ℤ_[3] | u ^ 3 - 3 ^ (2 * m - 1) * u = unitPart b} = {u_star} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hu ↦ hu_uniq u (by rw [hPeval, hu, sub_self]) ?_, fun h ↦ ?_⟩
        · rw [hPderiv_norm]
          obtain ⟨q, hq⟩ := (hcube_mod27 u hu).2
          have h9 : ‖u - c‖ ≤ (9 : ℝ)⁻¹ := by
            change ‖u - ((u₀ + 3 * u₁ : ℕ) : ℤ_[3])‖ ≤ (9 : ℝ)⁻¹
            rw [hq, norm_mul, show (9 : ℤ_[3]) = (3 : ℤ_[3]) ^ 2 by norm_num,
              norm_pow, norm_three_padicInt, show ((3 : ℝ)⁻¹) ^ 2 = (9 : ℝ)⁻¹ by norm_num]
            exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one q)
          linarith
        · rw [h, ← sub_eq_zero, ← hPeval, hu_root]
      rw [hset_u, Nat.card_unique]
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
          (fun ⟨_, h⟩ ↦ absurd h hcyl),
        Nat.card_congr hequiv_u]
      exact @Nat.card_of_isEmpty _ ⟨fun ⟨u, hu⟩ ↦ hcyl (hcube_mod27 u hu).1⟩
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
        (fun ⟨hd, _⟩ ↦ absurd hd hdiv)]
    exact @Nat.card_of_isEmpty _ ⟨fun ⟨t, ht⟩ ↦ hdiv ⟨t.valuation, hval_rel t ht⟩⟩

/-- Unconditional exact root count of the depressed cubic $t^3 - t/3 = \theta + 2/27$ over
$\mathbb{Q}_3$ across all three shells ($|\theta + 2/27|_3^2 < 27$, $|\theta + 2/27|_3 = 27$, and
$|\theta + 2/27|_3 > 27$). -/
theorem natCard_depressedCubicSet_three (θ : ℚ_[3]) :
    Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = θ + 2 / 27} =
      let b := θ + 2 / 27
      @ite ℕ (‖b‖ ^ 2 < 27) (Classical.propDecidable _) 1
        (@ite ℕ (‖b‖ = 27) (Classical.propDecidable _)
          (@ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 2, 2]) (Classical.propDecidable _)
            (triadicCubicIntegralCard (b + 2 / 27))
            (@ite ℕ (unitPart b ∈ triadicUnitCylinder [2, 0, 0]) (Classical.propDecidable _)
              (triadicCubicIntegralCard (-(b - 2 / 27))) 0))
          (@ite ℕ (3 ∣ b.valuation ∧
              unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2])
            (Classical.propDecidable _) 1 0)) := by
  classical
  set b := θ + 2 / 27
  by_cases hs1 : ‖b‖ ^ 2 < 27
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hs1 h]
    exact natCard_depressedCubic_shell1 hs1
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hs1]
    by_cases hs2 : ‖b‖ = 27
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hs2 h]
      exact natCard_depressedCubic_shell2 hs2
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hs2]
      have hb0 : b ≠ 0 := fun h0 ↦ hs1 (by simp [h0])
      have hlt_m1 : b.valuation < -1 := by
        by_contra hge
        push Not at hge
        exact hs1 (norm_sq_lt_twentySeven_iff.mpr (Or.inr hge))
      have hne_m3 : b.valuation ≠ -3 := fun h ↦ hs2 (norm_eq_twentySeven_iff.mpr ⟨hb0, h⟩)
      by_cases hm2 : b.valuation = -2
      · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun ⟨hd, _⟩ ↦ by
          rw [hm2] at hd; exact absurd hd (by decide)]
        exact natCard_depressedCubic_val_neg_two hb0 hm2
      · exact natCard_depressedCubic_shell3 (twentySeven_lt_norm_iff.mpr ⟨hb0, by omega⟩)

/-- Unconditional solvability criterion for the depressed cubic $t^3 - t/3 = \theta + 2/27$ in
$\mathbb{Q}_3$: a solution exists if and only if $|\theta + 2/27|_3^2 < 27$, or
$|\theta + 2/27|_3 = 27$ with $b^* \in \mathbb{Z}_3^*[1, 2, 2]$ and $\theta + 4/27 \not\equiv 1
\pmod 3$ (or $b^* \in \mathbb{Z}_3^*[2, 0, 0]$ and $-\theta \not\equiv 1 \pmod 3$), or
$|\theta + 2/27|_3 > 27$ with $3 \mid v_3(\theta + 2/27)$ and
$b^* \in \mathbb{Z}_3^*[1, 0] \cup \mathbb{Z}_3^*[2, 2]$. -/
theorem exists_hcDepressedCubic_three_iff (θ : ℚ_[3]) :
    (∃ t : ℚ_[3], t ^ 3 - t / 3 = θ + 2 / 27) ↔
      let b := θ + 2 / 27
      ‖b‖ ^ 2 < 27 ∨
        (‖b‖ = 27 ∧
          ((unitPart b ∈ triadicUnitCylinder [1, 2, 2] ∧
              triadicCubicIntegralSolvable (b + 2 / 27)) ∨
            (unitPart b ∈ triadicUnitCylinder [2, 0, 0] ∧
              triadicCubicIntegralSolvable (-(b - 2 / 27))))) ∨
        (27 < ‖b‖ ∧ 3 ∣ b.valuation ∧
          unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]) := by
  classical
  have hfin : Finite {t : ℚ_[3] | t ^ 3 - t / 3 = θ + 2 / 27} :=
    (finite_depressedCubicSet_three (θ + 2 / 27)).to_subtype
  have hne : (∃ t : ℚ_[3], t ^ 3 - t / 3 = θ + 2 / 27) ↔
      Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = θ + 2 / 27} ≠ 0 := by
    refine ⟨fun ⟨t, ht⟩ h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have : Nonempty {t : ℚ_[3] | t ^ 3 - t / 3 = θ + 2 / 27} := ⟨⟨t, ht⟩⟩
      have hpos : 0 < Nat.card {t : ℚ_[3] | t ^ 3 - t / 3 = θ + 2 / 27} :=
        Nat.card_pos_iff.mpr ⟨this, hfin⟩
      omega
    · by_contra hemp
      exact h0 (@Nat.card_of_isEmpty _ ⟨fun ⟨t, ht⟩ ↦ hemp ⟨t, ht⟩⟩)
  rw [hne, natCard_depressedCubicSet_three]
  dsimp only
  set b := θ + 2 / 27
  by_cases hs1 : ‖b‖ ^ 2 < 27
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hs1 h]
    exact ⟨fun _ ↦ Or.inl hs1, fun _ ↦ one_ne_zero⟩
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hs1]
    by_cases hs2 : ‖b‖ = 27
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hs2 h]
      have hlt27 : ¬ 27 < ‖b‖ := by linarith
      by_cases hc1 : unitPart b ∈ triadicUnitCylinder [1, 2, 2]
      · have hnc2 : unitPart b ∉ triadicUnitCylinder [2, 0, 0] := fun hc2 ↦ by
          have d1 := (mem_triadicUnitCylinder_iff.mp hc1).2 ⟨0, by decide⟩
          have d2 := (mem_triadicUnitCylinder_iff.mp hc2).2 ⟨0, by decide⟩
          simp [-PadicInt.digit_zero] at d1 d2
          omega
        rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc1 h,
          triadicCubicIntegralCard_ne_zero_iff]
        refine ⟨fun h ↦ Or.inr (Or.inl ⟨hs2, Or.inl ⟨hc1, h⟩⟩), ?_⟩
        rintro (h | ⟨-, ⟨-, h⟩ | ⟨hc2, -⟩⟩ | ⟨hgt, -⟩)
        · exact absurd h hs1
        · exact h
        · exact absurd hc2 hnc2
        · exact absurd hgt hlt27
      · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc1]
        by_cases hc2 : unitPart b ∈ triadicUnitCylinder [2, 0, 0]
        · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc2 h,
            triadicCubicIntegralCard_ne_zero_iff]
          refine ⟨fun h ↦ Or.inr (Or.inl ⟨hs2, Or.inr ⟨hc2, h⟩⟩), ?_⟩
          rintro (h | ⟨-, ⟨hc1', -⟩ | ⟨-, h⟩⟩ | ⟨hgt, -⟩)
          · exact absurd h hs1
          · exact absurd hc1' hc1
          · exact h
          · exact absurd hgt hlt27
        · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc2]
          refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
          rintro (h | ⟨-, ⟨hc1', -⟩ | ⟨hc2', -⟩⟩ | ⟨hgt, -⟩)
          · exact absurd h hs1
          · exact absurd hc1' hc1
          · exact absurd hc2' hc2
          · exact absurd hgt hlt27
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hs2]
      by_cases hs3 : 3 ∣ b.valuation ∧
          unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]
      · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hs3 h]
        have hb0 : b ≠ 0 := fun h0 ↦ hs1 (by simp [h0])
        have hlt_m1 : b.valuation < -1 := by
          by_contra hge; push Not at hge
          exact hs1 (norm_sq_lt_twentySeven_iff.mpr (Or.inr hge))
        have hne_m3 : b.valuation ≠ -3 := fun h ↦ hs2 (norm_eq_twentySeven_iff.mpr ⟨hb0, h⟩)
        have hne_m2 : b.valuation ≠ -2 := fun h ↦ by
          have := hs3.1; rw [h] at this; exact absurd this (by decide)
        have h27 : 27 < ‖b‖ := twentySeven_lt_norm_iff.mpr ⟨hb0, by omega⟩
        exact ⟨fun _ ↦ Or.inr (Or.inr ⟨h27, hs3⟩), fun _ ↦ one_ne_zero⟩
      · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hs3]
        refine ⟨fun h0 ↦ absurd rfl h0, ?_⟩
        rintro (h | ⟨heq, -⟩ | ⟨-, hdiv, hu⟩)
        · exact absurd h hs1
        · exact absurd heq hs2
        · exact absurd ⟨hdiv, hu⟩ hs3

/-- Exact cardinality of `fixedPointSet lam` for every parameter sequence
$\lambda \in C_0(\mathbb{N}, \mathbb{Q}_3)$, accounting both for the $\theta = 0$ pole removal
(`Nat.card = 1`) and for the shell $|\theta + 2/27|_3 = 27$ (where `Nat.card` takes values in
$\{0, 1, 2, 3\}$). -/
theorem natCard_fixedPointSet_three (lam : C₀(ℕ, ℚ_[3])) :
    Nat.card (fixedPointSet lam) =
      let θ := hcSum lam
      let b := θ + 2 / 27
      @ite ℕ (θ = 0) (Classical.propDecidable _) 1
        (@ite ℕ (‖b‖ ^ 2 < 27) (Classical.propDecidable _) 1
          (@ite ℕ (‖b‖ = 27) (Classical.propDecidable _)
            (@ite ℕ (unitPart b ∈ triadicUnitCylinder [1, 2, 2]) (Classical.propDecidable _)
              (triadicCubicIntegralCard (b + 2 / 27))
              (@ite ℕ (unitPart b ∈ triadicUnitCylinder [2, 0, 0]) (Classical.propDecidable _)
                (triadicCubicIntegralCard (-(b - 2 / 27))) 0))
            (@ite ℕ (3 ∣ b.valuation ∧
                unitPart b ∈ triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2])
              (Classical.propDecidable _) 1 0))) := by
  classical
  by_cases hθ : hcSum lam = 0
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hθ h]
    exact natCard_fixedPointSet_of_hcSum_eq_zero hθ
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hθ,
      natCard_fixedPointSet_eq_depressedCubic_of_ne_zero hθ, natCard_depressedCubicSet_three]

/-- When $|\sum_n \lambda_n + 2/27|_3^2 < 27$, the $3$-adic Hard-Core operator `hcOperator lam`
has a unique non-singular fixed point in $C_0(\mathbb{N}, \mathbb{Q}_3)$. -/
theorem natCard_fixedPointSet_three_of_norm_sq_lt_twentySeven {lam : C₀(ℕ, ℚ_[3])}
    (h : ‖hcSum lam + 2 / 27‖ ^ 2 < 27) :
    Nat.card (fixedPointSet lam) = 1 := by
  classical
  rw [natCard_fixedPointSet_three]; dsimp only
  by_cases h0 : hcSum lam = 0
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h0 h']
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' h0,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h h']

/-- When $|\sum_n \lambda_n + 2/27|_3 > 27$, $3 \mid v_3(\sum_n \lambda_n + 2/27)$, and
$b^* \in \mathbb{Z}_3^*[1, 0] \cup \mathbb{Z}_3^*[2, 2]$, the $3$-adic Hard-Core operator
`hcOperator lam` has a unique non-singular fixed point in $C_0(\mathbb{N}, \mathbb{Q}_3)$. -/
theorem natCard_fixedPointSet_three_of_twentySeven_lt_norm {lam : C₀(ℕ, ℚ_[3])}
    (h27 : 27 < ‖hcSum lam + 2 / 27‖)
    (hdiv : 3 ∣ (hcSum lam + 2 / 27).valuation)
    (hu : unitPart (hcSum lam + 2 / 27) ∈
      triadicUnitCylinder [1, 0] ∪ triadicUnitCylinder [2, 2]) :
    Nat.card (fixedPointSet lam) = 1 := by
  classical
  rw [natCard_fixedPointSet_three]; dsimp only
  by_cases h0 : hcSum lam = 0
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h0 h']
  · have hnsq : ¬ ‖hcSum lam + 2 / 27‖ ^ 2 < 27 := by
      have hsq : (27 : ℝ) ^ 2 < ‖hcSum lam + 2 / 27‖ ^ 2 :=
        pow_lt_pow_left₀ h27 (by norm_num) two_ne_zero
      linarith
    have hne27 : ‖hcSum lam + 2 / 27‖ ≠ 27 := by linarith
    rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' h0,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' hnsq,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' hne27,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd ⟨hdiv, hu⟩ h']

/-! ### Shell-$27$ $C_0(\mathbb{N}, \mathbb{Q}_3)$ witnesses (`0`, `1`, `2`, `3` fixed points) -/

private lemma shell27_122_witness_prep {a : ℚ_[3]} (ha0 : a ≠ 0) (u : ℤ_[3]) (hu : IsUnit u)
    (ha_eq : a + 2 / 27 = ((3 : ℕ) : ℚ_[3]) ^ (-3 : ℤ) * (u : ℚ_[3]))
    (hcyl_u : u ∈ triadicUnitCylinder [1, 2, 2]) :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 a
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      unitPart (hcSum lam + 2 / 27) ∈ triadicUnitCylinder [1, 2, 2] ∧
      Nat.card (fixedPointSet lam) = triadicCubicIntegralCard (a + 4 / 27) := by
  classical
  set lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 a
  have hsum : hcSum lam = a := hcSum_single 0 a
  have hθ0 : hcSum lam ≠ 0 := by rw [hsum]; exact ha0
  have hb_eq : hcSum lam + 2 / 27 = ((3 : ℕ) : ℚ_[3]) ^ (-3 : ℤ) * (u : ℚ_[3]) := by
    rw [hsum, ha_eq]
  have hnorm_b : ‖hcSum lam + 2 / 27‖ = 27 := by
    rw [hb_eq, norm_mul, Padic.norm_p_zpow, PadicInt.norm_coe, PadicInt.isUnit_iff.mp hu]
    norm_num
  have hcyl : unitPart (hcSum lam + 2 / 27) ∈ triadicUnitCylinder [1, 2, 2] := by
    have hup : unitPart (hcSum lam + 2 / 27) = u := by
      rw [hb_eq, unitPart_zpow_mul (PadicInt.coe_ne_zero.mpr hu.ne_zero),
        unitPart_coe_of_isUnit hu]
    exact hup ▸ hcyl_u
  refine ⟨hnorm_b, hcyl, ?_⟩
  rw [natCard_fixedPointSet_three]; dsimp only
  rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hθ0,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (by rw [hnorm_b]; norm_num),
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hnorm_b h,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hcyl h, hsum]
  congr 1; ring

private lemma smul_single_mem_fixedPointSet {a c : ℚ_[3]} (hsum : c * a ≠ -1)
    (hinv : ((1 + c * a) ^ 2)⁻¹ = c) :
    (c • ZeroAtInftyContinuousMap.single 0 a) ∈
      fixedPointSet (ZeroAtInftyContinuousMap.single 0 a) := by
  rw [mem_fixedPointSet_iff, isOperatorFixedPoint_iff, hcOperator_def,
    hcSum_smul, hcSum_single, hinv]
  exact ⟨hsum, rfl⟩

/-- Concrete shell-$27$ $0$-root witness at
$\lambda = (23/27) e_0 \in C_0(\mathbb{N}, \mathbb{Q}_3)$: here $b = \theta + 2/27 = 25/27$ has
$|b|_3 = 27$ and $b^* = 25 \in \mathbb{Z}_3^*[1, 2, 2]$, while $b + 2/27 = 1 \equiv 1 \pmod 3$,
so `fixedPointSet lam = ∅` and `Nat.card (fixedPointSet lam) = 0`. -/
theorem natCard_fixedPointSet_three_twentyThree_div_twentySeven_witness :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (23 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      unitPart (hcSum lam + 2 / 27) ∈ triadicUnitCylinder [1, 2, 2] ∧
      fixedPointSet lam = ∅ ∧
      Nat.card (fixedPointSet lam) = 0 := by
  classical
  set lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (23 / 27)
  have h25_u : IsUnit ((25 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  obtain ⟨hnorm_b, hcyl, hcard⟩ := shell27_122_witness_prep (a := 23 / 27) (by norm_num)
    ((25 : ℕ) : ℤ_[3]) h25_u (by rw [PadicInt.coe_natCast]; norm_num)
    ((mem_triadicUnitCylinder_three_iff h25_u (by decide) (by decide) (by decide)).mpr
      ⟨0, by norm_num⟩)
  have hc_eq : (23 / 27 + 4 / 27 : ℚ_[3]) = (((1 : ℕ) : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_natCast]; norm_num
  have hc_ne : (23 / 27 + 4 / 27 : ℚ_[3]) ≠ 0 := by norm_num
  have hc_val : (23 / 27 + 4 / 27 : ℚ_[3]).valuation = 0 :=
    valuation_eq_zero_of_norm_eq_one hc_ne
      (by rw [hc_eq, PadicInt.norm_coe, Nat.cast_one, norm_one])
  have hc_dig : canonicalDigit (23 / 27 + 4 / 27 : ℚ_[3]) 0 = 1 := by
    rw [hc_eq, canonicalDigit_coe_of_isUnit (by simp : IsUnit ((1 : ℕ) : ℤ_[3])),
      natCast_digit_three]; decide
  rw [triadicCubicIntegralCard_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc_ne,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc_val h,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc_dig h] at hcard
  have hfin_t : Finite {t : ℚ_[3] | t ^ 3 - t / 3 = hcSum lam + 2 / 27} :=
    (finite_depressedCubicSet_three _).to_subtype
  have hfin : Finite (fixedPointSet lam) :=
    Finite.of_equiv _ (fixedPointEquivDepressedCubic (by rw [hcSum_single]; norm_num)).symm
  have his : IsEmpty (fixedPointSet lam) := by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    have hpos : 0 < Nat.card (fixedPointSet lam) := Nat.card_pos_iff.mpr ⟨hne, hfin⟩
    change Nat.card (fixedPointSet lam) = 0 at hcard
    omega
  exact ⟨hnorm_b, hcyl, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ his.false ⟨x, hx⟩, hcard⟩

/-- Concrete shell-$27$ $1$-root witness at
$\lambda = (50/27) e_0 \in C_0(\mathbb{N}, \mathbb{Q}_3)$: here $b = \theta + 2/27 = 52/27$ has
$|b|_3 = 27$, $(9/25) \lambda$ (with sum $z = 2/3$) is a valid fixed point, and `fixedPointSet lam`
has cardinality $1$. -/
theorem natCard_fixedPointSet_three_fifty_div_twentySeven_counterexample :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (50 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      ((9 / 25 : ℚ_[3]) • lam) ∈ fixedPointSet lam ∧
      Nat.card (fixedPointSet lam) = 1 := by
  classical
  have h52_u : IsUnit ((52 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  obtain ⟨hnorm_b, _, hcard⟩ := shell27_122_witness_prep (a := 50 / 27) (by norm_num)
    ((52 : ℕ) : ℤ_[3]) h52_u (by rw [PadicInt.coe_natCast]; norm_num)
    ((mem_triadicUnitCylinder_three_iff h52_u (by decide) (by decide) (by decide)).mpr
      ⟨1, by norm_num⟩)
  have hc_eq : (50 / 27 + 4 / 27 : ℚ_[3]) = (((2 : ℕ) : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_natCast]; norm_num
  have h2_u : IsUnit ((2 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  have hc_ne : (50 / 27 + 4 / 27 : ℚ_[3]) ≠ 0 := by norm_num
  have hc_val : (50 / 27 + 4 / 27 : ℚ_[3]).valuation = 0 :=
    valuation_eq_zero_of_norm_eq_one hc_ne
      (by rw [hc_eq, PadicInt.norm_coe]; exact PadicInt.isUnit_iff.mp h2_u)
  have hc_dig : canonicalDigit (50 / 27 + 4 / 27 : ℚ_[3]) 0 = 2 := by
    rw [hc_eq, canonicalDigit_coe_of_isUnit h2_u, natCast_digit_three]; decide
  rw [triadicCubicIntegralCard_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc_ne,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hc_val h,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h (by omega)]
    at hcard
  exact ⟨hnorm_b, smul_single_mem_fixedPointSet (by norm_num) (by norm_num), hcard⟩

/-- Concrete shell-$27$ $2$-root witness at
$\lambda = (-4/27) e_0 \in C_0(\mathbb{N}, \mathbb{Q}_3)$: here $b = \theta + 2/27 = -2/27$ has
$|b|_3 = 27$, and both $(9/4) \lambda$ (with sum $z = -1/3$) and $9 \lambda$ (with sum $z = -4/3$)
are distinct valid fixed points, so `fixedPointSet lam` has cardinality $2$. -/
theorem natCard_fixedPointSet_three_neg_four_div_twentySeven_counterexample :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (-4 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      ((9 / 4 : ℚ_[3]) • lam) ∈ fixedPointSet lam ∧
      ((9 : ℚ_[3]) • lam) ∈ fixedPointSet lam ∧
      ((9 / 4 : ℚ_[3]) • lam) ≠ ((9 : ℚ_[3]) • lam) ∧
      Nat.card (fixedPointSet lam) = 2 := by
  classical
  set lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (-4 / 27)
  have h2_u : IsUnit (-2 : ℤ_[3]) := (PadicInt.isUnit_two (by decide : 3 ≠ 2)).neg
  obtain ⟨hnorm_b, _, hcard⟩ := shell27_122_witness_prep (a := -4 / 27) (by norm_num)
    (-2 : ℤ_[3]) h2_u (by rw [PadicInt.coe_neg, show ((2 : ℤ_[3]) : ℚ_[3]) = 2 from rfl]; norm_num)
    ((mem_triadicUnitCylinder_three_iff h2_u (by decide) (by decide) (by decide)).mpr
      ⟨-1, by norm_num⟩)
  rw [triadicCubicIntegralCard_def,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd (by norm_num) h]
    at hcard
  have hne : ((9 / 4 : ℚ_[3]) • lam) ≠ ((9 : ℚ_[3]) • lam) := fun heq ↦ by
    have hs := congrArg hcSum heq; rw [hcSum_smul, hcSum_smul, hcSum_single] at hs; norm_num at hs
  exact ⟨hnorm_b, smul_single_mem_fixedPointSet (by norm_num) (by norm_num),
    smul_single_mem_fixedPointSet (by norm_num) (by norm_num), hne, hcard⟩

/-- Concrete shell-$27$ $3$-root witness at
$\lambda = (239/27) e_0 \in C_0(\mathbb{N}, \mathbb{Q}_3)$: here $b = \theta + 2/27 = 241/27$ has
$|b|_3 = 27$ and $b^* = 241 \in \mathbb{Z}_3^*[1, 2, 2]$, while $b + 2/27 = 9$ has even valuation
$v_3(9) = 2$ and leading digit $(9)_0 = 1$, so `fixedPointSet lam` has cardinality $3$. -/
theorem natCard_fixedPointSet_three_twoThirtyNine_div_twentySeven_witness :
    let lam : C₀(ℕ, ℚ_[3]) := ZeroAtInftyContinuousMap.single 0 (239 / 27)
    ‖hcSum lam + 2 / 27‖ = 27 ∧
      unitPart (hcSum lam + 2 / 27) ∈ triadicUnitCylinder [1, 2, 2] ∧
      Nat.card (fixedPointSet lam) = 3 := by
  classical
  have h241_u : IsUnit ((241 : ℕ) : ℤ_[3]) := PadicInt.isUnit_natCast_of_coprime (by decide)
  obtain ⟨hnorm_b, hcyl, hcard⟩ := shell27_122_witness_prep (a := 239 / 27) (by norm_num)
    ((241 : ℕ) : ℤ_[3]) h241_u (by rw [PadicInt.coe_natCast]; norm_num)
    ((mem_triadicUnitCylinder_three_iff h241_u (by decide) (by decide) (by decide)).mpr
      ⟨8, by norm_num⟩)
  have hc_eq : (239 / 27 + 4 / 27 : ℚ_[3]) =
      ((3 : ℕ) : ℚ_[3]) ^ (2 : ℤ) * (((1 : ℕ) : ℤ_[3]) : ℚ_[3]) := by
    rw [PadicInt.coe_natCast]; norm_num
  have hc_ne : (239 / 27 + 4 / 27 : ℚ_[3]) ≠ 0 := by norm_num
  have hc_val : (239 / 27 + 4 / 27 : ℚ_[3]).valuation = 2 := by
    rw [show (239 / 27 + 4 / 27 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 by norm_num,
      Padic.valuation_pow, valuation_three]; norm_num
  have hc_dig : canonicalDigit (239 / 27 + 4 / 27 : ℚ_[3]) 0 = 1 := by
    rw [hc_eq, canonicalDigit_zpow_mul (by simp : (((1 : ℕ) : ℤ_[3]) : ℚ_[3]) ≠ 0),
      canonicalDigit_coe_of_isUnit (by simp : IsUnit ((1 : ℕ) : ℤ_[3])), natCast_digit_three]
    decide
  rw [triadicCubicIntegralCard_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc_ne,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (by rw [hc_val]; decide),
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd
      ⟨⟨1, by rw [hc_val]; ring⟩, hc_dig⟩ h] at hcard
  exact ⟨hnorm_b, hcyl, hcard⟩

end TriadicClassification

end Papers.arxiv_2207_04379
