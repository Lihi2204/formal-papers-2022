module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.A1SplitDefs
public import Papers.arxiv_2204_03677.FirstDualLimit
import all Papers.arxiv_2204_03677.RationalShiftOp
import Mathlib.Tactic.FinCases

/-!
# Split $A_1$ Difference Operators and Diagonal Equivalence

This module formalizes, under standard Lean axioms, Proposition 7.3 and the accompanying symmetry
remark of Feigin and Vrabec on the rank-two realization of the $A_1$ Macdonald–Ruijsenaars
system in $\mathbb{C}^2$: swap asymmetry and unconditional ring preservation for $\widehat{D}_0,
D_1, D_2, D^{\mathrm{msl}}$, exact commutativity in `RationalShiftOp 2`, and the diagonal
equivalence relations along $z_1 + z_2 = \mathrm{const}$ with $D^{\mathrm{qm}}$.

## Main declarations

* `swap2Equiv`, `mapShiftOp`, `a1SplitD1_ne_a1SplitD2`,
  `applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1HatD0_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1MslD_mem_a1QuasiInvariantSubring`: swap asymmetry and unconditional ring
  preservation.
* `commute_a1SplitD1_a1SplitD2`, `commute_a1SplitD1_a1MslD`, `commute_a1SplitD2_a1MslD`:
  exact commutativity in `RationalShiftOp 2`.
* `ConstAlongDiag`, `diagReduce`, `DiagSim`, `diagReduce_mul_of_diagShiftInvariant`,
  `diagReduce_pow_of_diagShiftInvariant`, `applyEntire_eq_of_diagSim`,
  `sum_evalRatFunc_eq_of_diagSim`, `diagSim_a1HatD0_sq`,
  `diagSim_a1SplitD1_mul_a1SplitD2_qm`, `diagSim_a1SplitD1_mul_a1SplitD2_msl_sq`,
  `diagSim_a1QmD_msl_sq`, `hasEntireApplication_a1QmD`,
  `applyEntire_a1QmD_mem_a1QuasiInvariantSubring`, `a1WitnessPoly`: diagonal equivalence
  relations, quasiminuscule preservation on diagonal-constant quasi-invariants, and non-vacuity.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 7 (, lines 1303–1339):

* Proposition 7.3 (lines 1307–1335): `applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1HatD0_mem_a1QuasiInvariantSubring`,
  `commute_a1SplitD1_a1SplitD2`, `commute_a1SplitD1_a1MslD`, `commute_a1SplitD2_a1MslD`,
  `diagSim_a1HatD0_sq`, `diagSim_a1SplitD1_mul_a1SplitD2_qm`,
  `diagSim_a1SplitD1_mul_a1SplitD2_msl_sq`, `diagSim_a1QmD_msl_sq`,
  `hasEntireApplication_a1QmD`, `applyEntire_a1QmD_mem_a1QuasiInvariantSubring`, `a1WitnessPoly`.
* Symmetry Remark (line 1338): `mapShiftOp_a1MslD`, `mapShiftOp_a1SplitD1`,
  `mapShiftOp_a1SplitD2`, `a1SplitD1_ne_a1SplitD2`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Exact Commutativity in `RationalShiftOp 2` -/

section Commutativity

private lemma bilinPair_fin2 (u v : Fin 2 → ℂ) : bilinPair u v = u 0 * v 0 + u 1 * v 1 := by
  rw [bilinPair_def, Fin.sum_univ_two]

private noncomputable def uDiff : RatFuncn 2 :=
  algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.X 0 - MvPolynomial.X 1)

private lemma uDiff_add_ne_zero (c : ℂ) :
    uDiff + algebraMap ℂ (RatFuncn 2) c ≠ 0 := by
  have h10 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by simp
  have heq : uDiff + algebraMap ℂ (RatFuncn 2) c =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (affineLinearForm ![1, -1] (-c)) := by
    rw [uDiff, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq, ← map_add]
    congr 1
    refine MvPolynomial.funext fun z ↦ ?_
    simp [eval_affineLinearForm, bilinPair_fin2]; ring
  rw [heq]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero h10 (-c))

private lemma shiftRatFunc_uDiff (τ : Fin 2 → ℂ) :
    shiftRatFunc τ uDiff = uDiff + algebraMap ℂ (RatFuncn 2) (τ 0 - τ 1) := by
  rw [uDiff, shiftRatFunc_algebraMap,
    IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
    MvPolynomial.algebraMap_eq, ← map_add]
  congr 1
  refine MvPolynomial.funext fun z ↦ ?_
  simp only [MvPolynomial.eval_taylor, map_sub, MvPolynomial.eval_X, map_add, MvPolynomial.eval_C,
    Pi.add_apply]
  ring

private lemma ratLinFactor_pos_eq_uDiff (a b : ℂ) :
    ratLinFactor ![1, -1] a b =
      (uDiff + algebraMap ℂ (RatFuncn 2) (-(b + a))) /
        (uDiff + algebraMap ℂ (RatFuncn 2) (-b)) := by
  have h10 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by simp
  rw [ratLinFactor_eq_div (n := 2) h10]
  congr 1 <;>
  · rw [uDiff, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq, ← map_add]
    congr 1
    refine MvPolynomial.funext fun z ↦ ?_
    simp [eval_affineLinearForm, bilinPair_fin2]; ring

private lemma ratLinFactor_neg_eq_uDiff (a b : ℂ) :
    ratLinFactor ![-1, 1] a b =
      (uDiff + algebraMap ℂ (RatFuncn 2) (b + a)) /
        (uDiff + algebraMap ℂ (RatFuncn 2) b) := by
  have hn10 : (![-1, 1] : Fin 2 → ℂ) ≠ 0 := by simp
  rw [ratLinFactor_eq_div (n := 2) hn10]
  have heq : ∀ c : ℂ, algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (affineLinearForm ![-1,
    1] c) =
      -(uDiff + algebraMap ℂ (RatFuncn 2) c) := fun c ↦ by
    rw [uDiff, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq, ← map_add, ← map_neg]
    congr 1
    refine MvPolynomial.funext fun z ↦ ?_
    simp [eval_affineLinearForm, bilinPair_fin2]; ring
  rw [heq, heq, neg_div_neg_eq]

private lemma a1SplitD1_uDiff :
    a1SplitD1 =
      singleShift ![1, 2]
          (algebraMap ℂ (RatFuncn 2) 3 *
            ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) 1))) +
        singleShift ![3, 0]
          ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 1)) := by
  rw [a1SplitD1_def, ratLinFactor_neg_eq_uDiff, ratLinFactor_pos_eq_uDiff]
  norm_num

private lemma a1SplitD2_uDiff :
    a1SplitD2 =
      singleShift ![2, 1]
          (algebraMap ℂ (RatFuncn 2) 3 *
            ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) (-1)))) +
        singleShift ![0, 3]
          ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-1))) := by
  rw [a1SplitD2_def, ratLinFactor_pos_eq_uDiff, ratLinFactor_neg_eq_uDiff]
  norm_num

private lemma a1MslD_uDiff :
    a1MslD =
      singleShift ![2, 0] ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / uDiff) +
        singleShift ![0, 2] ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / uDiff) := by
  rw [a1MslD_def, ratLinFactor_pos_eq_uDiff, ratLinFactor_neg_eq_uDiff]
  norm_num

private lemma uDiff_add_int_ne_zero (k : ℤ) : uDiff + (k : RatFuncn 2) ≠ 0 := by
  simpa only [map_intCast] using uDiff_add_ne_zero (k : ℂ)

private lemma uDiff_sub_int_ne_zero (k : ℤ) : uDiff - (k : RatFuncn 2) ≠ 0 := by
  simpa only [sub_eq_add_neg, ← Int.cast_neg] using uDiff_add_int_ne_zero (-k)

private lemma a1QmD_uDiff :
    a1QmD =
      (singleShift ![4, 0]
          ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 2)) -
        singleShift 0
          ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 2))) +
      (singleShift ![0, 4]
          ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-2))) -
        singleShift 0
          ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-2)))) := by
  have h1 : ratLinFactor ![1, -1] 2 0 * ratLinFactor ![1, -1] 2 (-2) =
      (uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 2) := by
    rw [ratLinFactor_pos_eq_uDiff, ratLinFactor_pos_eq_uDiff]
    have h0' : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
    have h2 : uDiff + 2 ≠ 0 := by simpa using uDiff_add_int_ne_zero 2
    norm_num
    simp only [map_ofNat, ← sub_eq_add_neg]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h0' h2) h2]
    ring
  have h2 : ratLinFactor ![-1, 1] 2 0 * ratLinFactor ![-1, 1] 2 (-2) =
      (uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-2)) := by
    rw [ratLinFactor_neg_eq_uDiff, ratLinFactor_neg_eq_uDiff]
    have h0' : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
    have hm2 : uDiff - 2 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 2
    norm_num
    simp only [map_ofNat, ← sub_eq_add_neg]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h0' hm2) hm2]
    ring
  rw [a1QmD_def, h1, h2]

private lemma shiftRatFunc_uDiff_add (τ : Fin 2 → ℂ) (c : ℂ) :
    shiftRatFunc τ (uDiff + algebraMap ℂ (RatFuncn 2) c) =
      uDiff + algebraMap ℂ (RatFuncn 2) ((τ 0 - τ 1) + c) := by
  rw [map_add, shiftRatFunc_uDiff, AlgEquiv.commutes, add_assoc, ← map_add]

private lemma shiftRatFunc_uDiff_div (τ : Fin 2 → ℂ) (a b : ℂ) :
    shiftRatFunc τ ((uDiff + algebraMap ℂ (RatFuncn 2) a) /
        (uDiff + algebraMap ℂ (RatFuncn 2) b)) =
      (uDiff + algebraMap ℂ (RatFuncn 2) ((τ 0 - τ 1) + a)) /
        (uDiff + algebraMap ℂ (RatFuncn 2) ((τ 0 - τ 1) + b)) := by
  rw [map_div₀, shiftRatFunc_uDiff_add, shiftRatFunc_uDiff_add]

private lemma shiftRatFunc_uDiff_div_uDiff (τ : Fin 2 → ℂ) (a : ℂ) :
    shiftRatFunc τ ((uDiff + algebraMap ℂ (RatFuncn 2) a) / uDiff) =
      (uDiff + algebraMap ℂ (RatFuncn 2) ((τ 0 - τ 1) + a)) /
        (uDiff + algebraMap ℂ (RatFuncn 2) (τ 0 - τ 1)) := by
  rw [map_div₀, shiftRatFunc_uDiff_add, shiftRatFunc_uDiff]

private lemma rat_mul_div_l (a b c d e : RatFuncn 2) :
    (a * (b / c)) * (d / e) = (a * b * d) / (c * e) := by ring

private lemma rat_mul_div_r (a b c d e : RatFuncn 2) :
    (a / b) * (c * (d / e)) = (a * c * d) / (b * e) := by ring

private lemma rat_mul_div_lr (a b c d e f : RatFuncn 2) :
    (a * (b / c)) * (d * (e / f)) = (a * b * d * e) / (c * f) := by ring

private lemma vec2_add_const (a b c d : ℂ) :
    (![a, b] : Fin 2 → ℂ) + ![c, d] = ![a + c, b + d] := by
  ext i; fin_cases i <;> rfl

private lemma vec2_ne_zero {a b : ℂ} (ha : a ≠ 0) : (![a, b] : Fin 2 → ℂ) ≠ 0 :=
  fun h ↦ ha (by simpa using congrFun h 0)

private lemma vec2_ne_vec2 {a b c d : ℂ} (ha : a ≠ c) : (![a, b] : Fin 2 → ℂ) ≠ ![c, d] :=
  fun h ↦ ha (by simpa using congrFun h 0)

/-- Proposition 7.3: $D_1$ and $D_2$ commute in `RationalShiftOp 2`. -/
theorem commute_a1SplitD1_a1SplitD2 : Commute a1SplitD1 a1SplitD2 := by
  change a1SplitD1 * a1SplitD2 = a1SplitD2 * a1SplitD1
  rw [a1SplitD1_uDiff, a1SplitD2_uDiff]
  simp only [add_mul, mul_add, singleShift_mul_singleShift, vec2_add_const, map_mul,
    AlgEquiv.commutes, shiftRatFunc_uDiff_div]
  norm_num
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have hm2 : uDiff - 2 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 2
  have hm1 : uDiff - 1 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 1
  have hp1 : uDiff + 1 ≠ 0 := by simpa using uDiff_add_int_ne_zero 1
  have hp2 : uDiff + 2 ≠ 0 := by simpa using uDiff_add_int_ne_zero 2
  by_cases hA : ν = ![3, 3]
  · subst hA
    simp only [↓reduceIte]
    norm_num [show (![1, 5] : Fin 2 → ℂ) ≠ ![3, 3] by simp,
      show (![5, 1] : Fin 2 → ℂ) ≠ ![3, 3] by simp]
    simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_lr, div_mul_div_comm]
    rw [div_add_div _ _ (mul_ne_zero hp1 hm2) (mul_ne_zero hp1 hp2),
      div_add_div _ _ (mul_ne_zero hm1 hp2) (mul_ne_zero hm1 hm2),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hp1 hm2) (mul_ne_zero hp1 hp2))
        (mul_ne_zero (mul_ne_zero hm1 hp2) (mul_ne_zero hm1 hm2))]
    ring
  · by_cases hB : ν = ![1, 5]
    · subst hB
      simp only [↓reduceIte]
      norm_num [show (![3, 3] : Fin 2 → ℂ) ≠ ![1, 5] by simp,
        show (![5, 1] : Fin 2 → ℂ) ≠ ![1, 5] by simp]
      simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_l, rat_mul_div_r]
      rw [div_eq_div_iff (mul_ne_zero hp1 hm2) (mul_ne_zero hm1 hm2)]
      ring
    · by_cases hC : ν = ![5, 1]
      · subst hC
        simp only [↓reduceIte]
        norm_num [show (![3, 3] : Fin 2 → ℂ) ≠ ![5, 1] by simp,
          show (![1, 5] : Fin 2 → ℂ) ≠ ![5, 1] by simp]
        simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_r, rat_mul_div_l]
        rw [div_eq_div_iff (mul_ne_zero hp1 hp2) (mul_ne_zero hm1 hp2)]
        ring
      · simp [Ne.symm hA, Ne.symm hB, Ne.symm hC]

/-- Proposition 7.3: $D_1$ and $D^{\mathrm{msl}}$ commute in `RationalShiftOp 2`. -/
theorem commute_a1SplitD1_a1MslD : Commute a1SplitD1 a1MslD := by
  change a1SplitD1 * a1MslD = a1MslD * a1SplitD1
  rw [a1SplitD1_uDiff, a1MslD_uDiff]
  simp only [add_mul, mul_add, singleShift_mul_singleShift, vec2_add_const, map_mul,
    AlgEquiv.commutes, shiftRatFunc_uDiff_div, shiftRatFunc_uDiff_div_uDiff]
  norm_num
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have h0 : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
  have hm1 : uDiff - 1 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 1
  have hp1 : uDiff + 1 ≠ 0 := by simpa using uDiff_add_int_ne_zero 1
  have hp3 : uDiff + 3 ≠ 0 := by simpa using uDiff_add_int_ne_zero 3
  by_cases hA : ν = ![3, 2]
  · subst hA
    simp only [↓reduceIte]
    norm_num [show (![1, 4] : Fin 2 → ℂ) ≠ ![3, 2] by simp,
      show (![5, 0] : Fin 2 → ℂ) ≠ ![3, 2] by simp]
    simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_l, rat_mul_div_r,
      div_mul_div_comm]
    rw [div_add_div _ _ (mul_ne_zero hp1 hm1) (mul_ne_zero hp1 hp3),
      div_add_div _ _ (mul_ne_zero h0 hp3) (mul_ne_zero h0 hm1),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hp1 hm1) (mul_ne_zero hp1 hp3))
        (mul_ne_zero (mul_ne_zero h0 hp3) (mul_ne_zero h0 hm1))]
    ring
  · by_cases hB : ν = ![1, 4]
    · subst hB
      simp only [↓reduceIte]
      norm_num [show (![3, 2] : Fin 2 → ℂ) ≠ ![1, 4] by simp,
        show (![5, 0] : Fin 2 → ℂ) ≠ ![1, 4] by simp]
      simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_l, rat_mul_div_r]
      rw [div_eq_div_iff (mul_ne_zero hp1 hm1) (mul_ne_zero h0 hm1)]
      ring
    · by_cases hC : ν = ![5, 0]
      · subst hC
        simp only [↓reduceIte]
        norm_num [show (![3, 2] : Fin 2 → ℂ) ≠ ![5, 0] by simp,
          show (![1, 4] : Fin 2 → ℂ) ≠ ![5, 0] by simp]
        simp only [map_ofNat, ← sub_eq_add_neg, div_mul_div_comm]
        rw [div_eq_div_iff (mul_ne_zero hp1 hp3) (mul_ne_zero h0 hp3)]
        ring
      · simp [Ne.symm hA, Ne.symm hB, Ne.symm hC]

/-- Proposition 7.3: $D_2$ and $D^{\mathrm{msl}}$ commute in `RationalShiftOp 2`. -/
theorem commute_a1SplitD2_a1MslD : Commute a1SplitD2 a1MslD := by
  change a1SplitD2 * a1MslD = a1MslD * a1SplitD2
  have h := congrArg (mapShiftOp swap2Equiv) commute_a1SplitD1_a1MslD
  rwa [mapShiftOp_mul, mapShiftOp_mul, mapShiftOp_a1SplitD1, mapShiftOp_a1MslD] at h

end Commutativity

/-! ### 5. Diagonal Equivalence $\sim$, Prop 7.3 Relations, and Non-Vacuity -/

section DiagonalEquivalence

/-- Functions $p : \mathbb{C}^2 \to \mathbb{C}$ constant along the direction $(1, 1)$ normal to
the hyperplane $z_1 + z_2 = 0$. -/
def ConstAlongDiag (p : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ (z : Fin 2 → ℂ) (c : ℂ), p (z + c • ![1, 1]) = p z

theorem constAlongDiag_iff (p : (Fin 2 → ℂ) → ℂ) :
    ConstAlongDiag p ↔ ∀ (z : Fin 2 → ℂ) (c : ℂ), p (z + c • ![1, 1]) = p z := Iff.rfl

private lemma constAlongDiag_shift_eq {p : (Fin 2 → ℂ) → ℂ} (hp : ConstAlongDiag p)
    (z τ : Fin 2 → ℂ) : p (z + τ) = p (z + ![τ 0 - τ 1, 0]) := by
  have hvec : z + τ = (z + ![τ 0 - τ 1, 0]) + (τ 1) • ![1, 1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  rw [hvec, hp]

/-- Normal form of a rational shift operator modulo shifts in $\mathbb{C}(1, 1)$:
$\sum_\tau a_\tau(z) T_{(\tau_1 - \tau_2, 0)}$. -/
noncomputable def diagReduce (D : RationalShiftOp 2) : RationalShiftOp 2 :=
  ∑ τ ∈ D.support, singleShift ![τ 0 - τ 1, 0] (D.coeff τ)

theorem diagReduce_def (D : RationalShiftOp 2) :
    diagReduce D = ∑ τ ∈ D.support, singleShift ![τ 0 - τ 1, 0] (D.coeff τ) := by rfl

/-- Diagonal equivalence relation $D_1 \sim D_2$ along $z_1 + z_2 = \mathrm{const}$:
`diagReduce D₁ = diagReduce D₂`. -/
def DiagSim (D₁ D₂ : RationalShiftOp 2) : Prop :=
  diagReduce D₁ = diagReduce D₂

theorem diagSim_iff (D₁ D₂ : RationalShiftOp 2) :
    DiagSim D₁ D₂ ↔ diagReduce D₁ = diagReduce D₂ := Iff.rfl

private lemma diagReduce_eq_sum_of_subset (D : RationalShiftOp 2) {U : Finset (Fin 2 → ℂ)}
    (hU : D.support ⊆ U) :
    diagReduce D = ∑ τ ∈ U, singleShift ![τ 0 - τ 1, 0] (D.coeff τ) := by
  rw [diagReduce_def, Finset.sum_subset hU]
  intro τ _ hτ
  rw [D.coeff_eq_zero_of_notMem_support hτ, singleShift_zero]

@[simp]
theorem diagReduce_zero : diagReduce 0 = 0 := by simp [diagReduce_def]

@[simp]
theorem diagReduce_singleShift (τ : Fin 2 → ℂ) (c : RatFuncn 2) :
    diagReduce (singleShift τ c) = singleShift ![τ 0 - τ 1, 0] c := by
  rw [diagReduce_eq_sum_of_subset _ (support_singleShift_subset τ c)]; simp

theorem diagReduce_add (D₁ D₂ : RationalShiftOp 2) :
    diagReduce (D₁ + D₂) = diagReduce D₁ + diagReduce D₂ := by
  classical
  rw [diagReduce_eq_sum_of_subset (D₁ + D₂) (RationalShiftOp.support_add_subset D₁ D₂),
    diagReduce_eq_sum_of_subset D₁ Finset.subset_union_left,
    diagReduce_eq_sum_of_subset D₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [RationalShiftOp.coeff_add, singleShift_add]

theorem diagReduce_neg (D : RationalShiftOp 2) : diagReduce (-D) = -diagReduce D := by
  have h := diagReduce_add D (-D)
  rw [add_neg_cancel, diagReduce_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem diagReduce_sub (D₁ D₂ : RationalShiftOp 2) :
    diagReduce (D₁ - D₂) = diagReduce D₁ - diagReduce D₂ := by
  rw [sub_eq_add_neg, diagReduce_add, diagReduce_neg, sub_eq_add_neg]

private lemma diagReduce_finset_sum {ι : Type*} (s : Finset ι) (f : ι → RationalShiftOp 2) :
    diagReduce (∑ i ∈ s, f i) = ∑ i ∈ s, diagReduce (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, diagReduce_add, ih, Finset.sum_insert ha]

theorem diagReduce_smul (c : ℂ) (D : RationalShiftOp 2) :
    diagReduce (c • D) = c • diagReduce D := by
  rw [diagReduce_def, diagReduce_def, Finset.smul_sum]
  refine (Finset.sum_subset (fun τ hτ ↦ ?_) fun τ _ hτ ↦ ?_).trans
    (Finset.sum_congr rfl fun τ _ ↦ ?_)
  · rw [RationalShiftOp.mem_support_iff, RationalShiftOp.coeff_smul] at hτ
    exact RationalShiftOp.mem_support_iff.mpr (right_ne_zero_of_mul hτ)
  · rw [(c • D).coeff_eq_zero_of_notMem_support hτ, singleShift_zero]
  · rw [RationalShiftOp.coeff_smul, Algebra.smul_def, RationalShiftOp.algebraMap_eq,
      singleShift_mul_singleShift, zero_add, shiftRatFunc_zero]

private lemma nsmul_eq_complex_smul (k : ℕ) (D : RationalShiftOp 2) :
    k • D = (k : ℂ) • D := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]

private lemma three_nsmul_eq_smul (D : RationalShiftOp 2) :
    (3 : ℕ) • D = (3 : ℂ) • D := by
  rw [nsmul_eq_complex_smul]
  norm_num

theorem diagReduce_nsmul (k : ℕ) (D : RationalShiftOp 2) :
    diagReduce (k • D) = k • diagReduce D := by
  rw [nsmul_eq_complex_smul k D, diagReduce_smul, ← nsmul_eq_complex_smul k (diagReduce D)]

@[simp]
theorem diagReduce_algebraMap (c : ℂ) :
    diagReduce (algebraMap ℂ (RationalShiftOp 2) c) = algebraMap ℂ (RationalShiftOp 2) c := by
  rw [RationalShiftOp.algebraMap_eq, diagReduce_singleShift]
  congr 1; ext i; fin_cases i <;> simp

theorem diagReduce_mul_of_diagShiftInvariant (A B : RationalShiftOp 2)
    (hB : ∀ σ ∈ B.support, ∀ c : ℂ, shiftRatFunc (c • ![1, 1]) (B.coeff σ) = B.coeff σ) :
    diagReduce (A * B) = diagReduce A * diagReduce B := by
  have hB' : ∀ σ : Fin 2 → ℂ, ∀ c : ℂ, shiftRatFunc (c • ![1, 1]) (B.coeff σ) = B.coeff σ :=
    fun σ c ↦ by
      by_cases hσ : σ ∈ B.support
      · exact hB σ hσ c
      · rw [B.coeff_eq_zero_of_notMem_support hσ, map_zero]
  conv_lhs => rw [← A.sum_support_singleShift, ← B.sum_support_singleShift, Finset.sum_mul]
  rw [diagReduce_finset_sum]
  conv_rhs => rw [diagReduce_def, diagReduce_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, diagReduce_finset_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [singleShift_mul_singleShift, diagReduce_singleShift, singleShift_mul_singleShift]
  have hshift_eq : ![(τ + σ) 0 - (τ + σ) 1, 0] = ![τ 0 - τ 1, 0] + ![σ 0 - σ 1, 0] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hτ_split : τ = ![τ 0 - τ 1, 0] + (τ 1) • ![1, 1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  rw [hshift_eq]
  congr 2
  conv_lhs => rw [hτ_split, shiftRatFunc_add, hB' σ (τ 1)]

theorem diagReduce_pow_of_diagShiftInvariant (A : RationalShiftOp 2)
    (hA : ∀ σ ∈ A.support, ∀ c : ℂ, shiftRatFunc (c • ![1, 1]) (A.coeff σ) = A.coeff σ)
    (k : ℕ) :
    diagReduce (A ^ k) = (diagReduce A) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, RationalShiftOp.one_def, diagReduce_singleShift]
    congr 1; funext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, diagReduce_mul_of_diagShiftInvariant (A ^ k) A hA, ih]

private lemma coeff_diagReduce (D : RationalShiftOp 2) (ν : Fin 2 → ℂ) :
    (diagReduce D).coeff ν =
      ∑ τ ∈ D.support with ![τ 0 - τ 1, 0] = ν, D.coeff τ := by
  classical
  rw [diagReduce_def, RationalShiftOp.coeff_finset_sum]
  simp only [coeff_singleShift, Finset.sum_filter]

private lemma sum_eval_eq_of_diagSim {D₁ D₂ : RationalShiftOp 2} (hsim : DiagSim D₁ D₂)
    {p : (Fin 2 → ℂ) → ℂ} (hp_diag : ConstAlongDiag p)
    {Q : MvPolynomial (Fin 2) ℂ} {P₁ P₂ : (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ}
    (hc₁ : ∀ τ ∈ D₁.support, D₁.coeff τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P₁ τ))
    (hc₂ : ∀ σ ∈ D₂.support, D₂.coeff σ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q =
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P₂ σ))
    (z : Fin 2 → ℂ) :
    ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ) * p (z + τ) =
      ∑ σ ∈ D₂.support, MvPolynomial.eval z (P₂ σ) * p (z + σ) := by
  classical
  let f : (Fin 2 → ℂ) → Fin 2 → ℂ := fun τ ↦ ![τ 0 - τ 1, 0]
  let U := D₁.support.image f ∪ D₂.support.image f
  have hmaps₁ : ∀ τ ∈ D₁.support, f τ ∈ U := fun τ hτ ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)
  have hmaps₂ : ∀ σ ∈ D₂.support, f σ ∈ U := fun σ hσ ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)
  have hpoly : ∀ ν : Fin 2 → ℂ,
      ∑ τ ∈ D₁.support with f τ = ν, P₁ τ = ∑ σ ∈ D₂.support with f σ = ν, P₂ σ := fun ν ↦ by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
    have hL : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (∑ τ ∈ D₁.support with f τ = ν, P₁ τ) =
        (diagReduce D₁).coeff ν * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q := by
      rw [map_sum, coeff_diagReduce, Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      exact (hc₁ τ (Finset.mem_filter.mp hτ).1).symm
    have hR : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (∑ σ ∈ D₂.support with f σ = ν, P₂ σ) =
        (diagReduce D₂).coeff ν * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q := by
      rw [map_sum, coeff_diagReduce, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      exact (hc₂ σ (Finset.mem_filter.mp hσ).1).symm
    rw [hL, hR, show diagReduce D₁ = diagReduce D₂ from hsim]
  have h1 : ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ) * p (z + τ) =
      ∑ ν ∈ U, MvPolynomial.eval z (∑ τ ∈ D₁.support with f τ = ν, P₁ τ) * p (z + ν) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps₁ (fun τ ↦ MvPolynomial.eval z (P₁ τ) * p (z + τ))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [constAlongDiag_shift_eq hp_diag z τ, show ![τ 0 - τ 1, 0] = ν from
      (Finset.mem_filter.mp hτ).2]
  have h2 : ∑ σ ∈ D₂.support, MvPolynomial.eval z (P₂ σ) * p (z + σ) =
      ∑ ν ∈ U, MvPolynomial.eval z (∑ σ ∈ D₂.support with f σ = ν, P₂ σ) * p (z + ν) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps₂ (fun σ ↦ MvPolynomial.eval z (P₂ σ) * p (z + σ))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [constAlongDiag_shift_eq hp_diag z σ, show ![σ 0 - σ 1, 0] = ν from
      (Finset.mem_filter.mp hσ).2]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [hpoly ν]

theorem isEntireExtension_of_diagSim {D₁ D₂ : RationalShiftOp 2} (hsim : DiagSim D₁ D₂)
    {p q : (Fin 2 → ℂ) → ℂ} (hp_cont : Continuous p) (hp_diag : ConstAlongDiag p)
    (h₁ : IsEntireExtension D₁ p q) : IsEntireExtension D₂ p q := by
  obtain ⟨Q₁, P₁, hQ₁, hc₁⟩ := exists_commonDenom D₁
  obtain ⟨Q₂, P₂, hQ₂, hc₂⟩ := exists_commonDenom D₂
  have hQ_ne : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁ hQ₂
  have hc₁' : ∀ τ ∈ D₁.support, D₁.coeff τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (Q₁ * Q₂) = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P₁ τ * Q₂) :=
    fun τ _ ↦ by rw [map_mul, ← mul_assoc, hc₁ τ, map_mul]
  have hc₂' : ∀ σ ∈ D₂.support, D₂.coeff σ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (Q₁ * Q₂) = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P₂ σ * Q₁) :=
    fun σ _ ↦ by rw [map_mul, mul_comm (algebraMap _ _ Q₁), ← mul_assoc, hc₂ σ, map_mul]
  rw [isEntireExtension_iff_exists hp_cont]
  refine ⟨h₁.1, Q₁ * Q₂, fun σ ↦ P₂ σ * Q₁, hQ_ne, hc₂', fun z ↦ ?_⟩
  have hev₁ := h₁.2 Q₁ P₁ hQ₁ (fun τ _ ↦ hc₁ τ) z
  calc MvPolynomial.eval z (Q₁ * Q₂) * q z
      = MvPolynomial.eval z Q₂ * (MvPolynomial.eval z Q₁ * q z) := by rw [map_mul]; ring
    _ = MvPolynomial.eval z Q₂ * ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ) * p (z + τ) := by
      rw [hev₁]
    _ = ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ * Q₂) * p (z + τ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [map_mul]; ring
    _ = ∑ σ ∈ D₂.support, MvPolynomial.eval z (P₂ σ * Q₁) * p (z + σ) :=
      sum_eval_eq_of_diagSim hsim hp_diag hc₁' hc₂' z

theorem hasEntireApplication_of_diagSim {D₁ D₂ : RationalShiftOp 2} (hsim : DiagSim D₁ D₂)
    {p : (Fin 2 → ℂ) → ℂ} (hp_cont : Continuous p) (hp_diag : ConstAlongDiag p)
    (h₁ : HasEntireApplication D₁ p) : HasEntireApplication D₂ p :=
  ⟨applyEntire D₁ p, isEntireExtension_of_diagSim hsim hp_cont hp_diag (applyEntire_spec h₁)⟩

theorem applyEntire_eq_of_diagSim {D₁ D₂ : RationalShiftOp 2} (hsim : DiagSim D₁ D₂)
    {p : (Fin 2 → ℂ) → ℂ} (hp_diag : ConstAlongDiag p)
    (h₁ : HasEntireApplication D₁ p) (h₂ : HasEntireApplication D₂ p) :
    applyEntire D₁ p = applyEntire D₂ p := by
  obtain ⟨Q₁, P₁, hQ₁, hc₁⟩ := exists_commonDenom D₁
  obtain ⟨Q₂, P₂, hQ₂, hc₂⟩ := exists_commonDenom D₂
  have hQ_ne : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁ hQ₂
  have hc₁' : ∀ τ ∈ D₁.support, D₁.coeff τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (Q₁ * Q₂) = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P₁ τ * Q₂) :=
    fun τ _ ↦ by rw [map_mul, ← mul_assoc, hc₁ τ, map_mul]
  have hc₂' : ∀ σ ∈ D₂.support, D₂.coeff σ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (Q₁ * Q₂) = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P₂ σ * Q₁) :=
    fun σ _ ↦ by rw [map_mul, mul_comm (algebraMap _ _ Q₁), ← mul_assoc, hc₂ σ, map_mul]
  have hdiff_cont : Continuous fun z ↦ applyEntire D₁ p z - applyEntire D₂ p z :=
    (continuous_iff_continuousAt.mpr fun z ↦
      (analyticOnNhd_applyEntire D₁ p z (mem_univ z)).continuousAt).sub
      (continuous_iff_continuousAt.mpr fun z ↦
        (analyticOnNhd_applyEntire D₂ p z (mem_univ z)).continuousAt)
  have hzero := eq_zero_of_eval_mul_eq_zero hQ_ne hdiff_cont fun z ↦ by
    have hev₁ := (applyEntire_spec h₁).2 Q₁ P₁ hQ₁ (fun τ _ ↦ hc₁ τ) z
    have hev₂ := (applyEntire_spec h₂).2 Q₂ P₂ hQ₂ (fun σ _ ↦ hc₂ σ) z
    have hL : MvPolynomial.eval z (Q₁ * Q₂) * applyEntire D₁ p z =
        ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ * Q₂) * p (z + τ) := by
      calc MvPolynomial.eval z (Q₁ * Q₂) * applyEntire D₁ p z
          = MvPolynomial.eval z Q₂ * (MvPolynomial.eval z Q₁ * applyEntire D₁ p z) := by
            rw [map_mul]; ring
        _ = MvPolynomial.eval z Q₂ * ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ) * p (z + τ) :=
            by rw [hev₁]
        _ = ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ * Q₂) * p (z + τ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ ↦ by rw [map_mul]; ring
    have hR : MvPolynomial.eval z (Q₁ * Q₂) * applyEntire D₂ p z =
        ∑ σ ∈ D₂.support, MvPolynomial.eval z (P₂ σ * Q₁) * p (z + σ) := by
      calc MvPolynomial.eval z (Q₁ * Q₂) * applyEntire D₂ p z
          = MvPolynomial.eval z Q₁ * (MvPolynomial.eval z Q₂ * applyEntire D₂ p z) := by
            rw [map_mul]; ring
        _ = MvPolynomial.eval z Q₁ * ∑ σ ∈ D₂.support, MvPolynomial.eval z (P₂ σ) * p (z + σ) :=
            by rw [hev₂]
        _ = ∑ σ ∈ D₂.support, MvPolynomial.eval z (P₂ σ * Q₁) * p (z + σ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_mul]; ring
    rw [mul_sub, hL, hR, sum_eval_eq_of_diagSim hsim hp_diag hc₁' hc₂' z, sub_self]
  ext z
  exact sub_eq_zero.mp (congrFun hzero z)

private lemma ratFunc_add_eq_div {n : ℕ} (f g : RatFuncn n) : f + g =
    algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (IsFractionRing.num (MvPolynomial (Fin n) ℂ) f *
            (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1 +
          IsFractionRing.num (MvPolynomial (Fin n) ℂ) g *
            (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1) /
      algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        ((IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 *
          (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1) := by
  have hdf : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero _)
  have hdg : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero _)
  conv_lhs =>
    rw [← IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) f,
      ← IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) g]
  rw [div_add_div _ _ hdf hdg, map_add, map_mul, map_mul, map_mul]
  ring

private lemma evalRatFunc_den_ne_zero_add {n : ℕ} {f g : RatFuncn n} {z : Fin n → ℂ}
    (hf : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ≠ 0)
    (hg : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1 ≠ 0) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f + g)).1 ≠ 0 := by
  rw [ratFunc_add_eq_div]
  exact evalRatFunc_den_ne_zero_of_div
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero _) (nonZeroDivisors.coe_ne_zero _))
    (by rw [map_mul]; exact mul_ne_zero hf hg)

private lemma evalRatFunc_add {n : ℕ} {f g : RatFuncn n} {z : Fin n → ℂ}
    (hf : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) f).1 ≠ 0)
    (hg : MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) g).1 ≠ 0) :
    evalRatFunc (f + g) z = evalRatFunc f z + evalRatFunc g z := by
  rw [ratFunc_add_eq_div, evalRatFunc_div
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero _) (nonZeroDivisors.coe_ne_zero _))
    (by rw [map_mul]; exact mul_ne_zero hf hg)]
  simp only [map_add, map_mul, evalRatFunc_def]
  rw [div_add_div _ _ hf hg]
  ring

private lemma evalRatFunc_den_ne_zero_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RatFuncn n) {z : Fin n → ℂ}
    (h : ∀ i ∈ s, MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f i)).1 ≠ 0) :
    MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (∑ i ∈ s, f i)).1 ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, ← map_zero (algebraMap ℂ (RatFuncn n))] using
      evalRatFunc_den_ne_zero_algebraMap_C (n := n) 0 z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact evalRatFunc_den_ne_zero_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma evalRatFunc_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RatFuncn n) {z : Fin n → ℂ}
    (h : ∀ i ∈ s, MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (f i)).1 ≠ 0) :
    evalRatFunc (∑ i ∈ s, f i) z = ∑ i ∈ s, evalRatFunc (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalRatFunc_add (h a (Finset.mem_insert_self a s))
        (evalRatFunc_den_ne_zero_finset_sum s f fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

theorem sum_evalRatFunc_eq_of_diagSim {D₁ D₂ : RationalShiftOp 2} (hsim : DiagSim D₁ D₂)
    {p : (Fin 2 → ℂ) → ℂ} (hp : ConstAlongDiag p) {z : Fin 2 → ℂ}
    (hz₁ : ∀ τ ∈ D₁.support,
      MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin 2) ℂ) (D₁.coeff τ)).1 ≠ 0)
    (hz₂ : ∀ σ ∈ D₂.support,
      MvPolynomial.eval z (IsFractionRing.den (MvPolynomial (Fin 2) ℂ) (D₂.coeff σ)).1 ≠ 0) :
    ∑ τ ∈ D₁.support, evalRatFunc (D₁.coeff τ) z * p (z + τ) =
      ∑ σ ∈ D₂.support, evalRatFunc (D₂.coeff σ) z * p (z + σ) := by
  classical
  let f : (Fin 2 → ℂ) → Fin 2 → ℂ := fun τ ↦ ![τ 0 - τ 1, 0]
  let U := D₁.support.image f ∪ D₂.support.image f
  have hmaps₁ : ∀ τ ∈ D₁.support, f τ ∈ U := fun τ hτ ↦
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨τ, hτ, rfl⟩)
  have hmaps₂ : ∀ σ ∈ D₂.support, f σ ∈ U := fun σ hσ ↦
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)
  have h1 : ∑ τ ∈ D₁.support, evalRatFunc (D₁.coeff τ) z * p (z + τ) =
      ∑ ν ∈ U, evalRatFunc ((diagReduce D₁).coeff ν) z * p (z + ν) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps₁
      (fun τ ↦ evalRatFunc (D₁.coeff τ) z * p (z + τ))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [coeff_diagReduce, evalRatFunc_finset_sum _ _ fun τ hτ ↦ hz₁ τ (Finset.mem_filter.mp hτ).1,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [constAlongDiag_shift_eq hp z τ, show ![τ 0 - τ 1, 0] = ν from
      (Finset.mem_filter.mp hτ).2]
  have h2 : ∑ σ ∈ D₂.support, evalRatFunc (D₂.coeff σ) z * p (z + σ) =
      ∑ ν ∈ U, evalRatFunc ((diagReduce D₂).coeff ν) z * p (z + ν) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps₂
      (fun σ ↦ evalRatFunc (D₂.coeff σ) z * p (z + σ))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [coeff_diagReduce, evalRatFunc_finset_sum _ _ fun σ hσ ↦ hz₂ σ (Finset.mem_filter.mp hσ).1,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [constAlongDiag_shift_eq hp z σ, show ![σ 0 - σ 1, 0] = ν from
      (Finset.mem_filter.mp hσ).2]
  rw [h1, h2, show diagReduce D₁ = diagReduce D₂ from hsim]

private lemma shiftRatFunc_diag_uDiff (c : ℂ) :
    shiftRatFunc (c • ![1, 1]) uDiff = uDiff := by
  rw [shiftRatFunc_uDiff]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    sub_self, map_zero, add_zero]

private lemma shiftRatFunc_diag_uDiff_add (c a : ℂ) :
    shiftRatFunc (c • ![1, 1]) (uDiff + algebraMap ℂ (RatFuncn 2) a) =
      uDiff + algebraMap ℂ (RatFuncn 2) a := by
  rw [map_add, shiftRatFunc_diag_uDiff, AlgEquiv.commutes]

private lemma shiftRatFunc_diag_uDiff_div (c a b : ℂ) :
    shiftRatFunc (c • ![1, 1]) ((uDiff + algebraMap ℂ (RatFuncn 2) a) /
        (uDiff + algebraMap ℂ (RatFuncn 2) b)) =
      (uDiff + algebraMap ℂ (RatFuncn 2) a) / (uDiff + algebraMap ℂ (RatFuncn 2) b) := by
  rw [map_div₀, shiftRatFunc_diag_uDiff_add, shiftRatFunc_diag_uDiff_add]

private lemma shiftRatFunc_diag_uDiff_div_uDiff (c a : ℂ) :
    shiftRatFunc (c • ![1, 1]) ((uDiff + algebraMap ℂ (RatFuncn 2) a) / uDiff) =
      (uDiff + algebraMap ℂ (RatFuncn 2) a) / uDiff := by
  rw [map_div₀, shiftRatFunc_diag_uDiff_add, shiftRatFunc_diag_uDiff]

private lemma diagShiftInvariant_singleShift {τ : Fin 2 → ℂ} {f : RatFuncn 2}
    (hf : ∀ c : ℂ, shiftRatFunc (c • ![1, 1]) f = f) :
    ∀ σ ∈ (singleShift τ f).support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) ((singleShift τ f).coeff σ) = (singleShift τ f).coeff σ := by
  intro σ _ c
  classical
  rw [coeff_singleShift]
  split_ifs
  · exact hf c
  · exact map_zero _

private lemma diagShiftInvariant_add {A B : RationalShiftOp 2}
    (hA : ∀ σ ∈ A.support, ∀ c : ℂ, shiftRatFunc (c • ![1, 1]) (A.coeff σ) = A.coeff σ)
    (hB : ∀ σ ∈ B.support, ∀ c : ℂ, shiftRatFunc (c • ![1, 1]) (B.coeff σ) = B.coeff σ) :
    ∀ σ ∈ (A + B).support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) ((A + B).coeff σ) = (A + B).coeff σ := by
  intro σ _ c
  rw [RationalShiftOp.coeff_add, map_add]
  have hA' : shiftRatFunc (c • ![1, 1]) (A.coeff σ) = A.coeff σ := by
    by_cases hσ : σ ∈ A.support
    · exact hA σ hσ c
    · rw [A.coeff_eq_zero_of_notMem_support hσ, map_zero]
  have hB' : shiftRatFunc (c • ![1, 1]) (B.coeff σ) = B.coeff σ := by
    by_cases hσ : σ ∈ B.support
    · exact hB σ hσ c
    · rw [B.coeff_eq_zero_of_notMem_support hσ, map_zero]
  rw [hA', hB']

private lemma diagShiftInvariant_a1SplitD2 :
    ∀ σ ∈ a1SplitD2.support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) (a1SplitD2.coeff σ) = a1SplitD2.coeff σ := by
  rw [a1SplitD2_uDiff]
  refine diagShiftInvariant_add
    (diagShiftInvariant_singleShift fun c ↦ by
      rw [map_mul, AlgEquiv.commutes, shiftRatFunc_diag_uDiff_div])
    (diagShiftInvariant_singleShift fun c ↦ shiftRatFunc_diag_uDiff_div c 2 (-1))

private lemma diagShiftInvariant_a1SplitD1 :
    ∀ σ ∈ a1SplitD1.support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) (a1SplitD1.coeff σ) = a1SplitD1.coeff σ := by
  rw [a1SplitD1_uDiff]
  refine diagShiftInvariant_add
    (diagShiftInvariant_singleShift fun c ↦ by
      rw [map_mul, AlgEquiv.commutes, shiftRatFunc_diag_uDiff_div])
    (diagShiftInvariant_singleShift fun c ↦ shiftRatFunc_diag_uDiff_div c (-2) 1)

private lemma diagShiftInvariant_a1HatD0 :
    ∀ σ ∈ a1HatD0.support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) (a1HatD0.coeff σ) = a1HatD0.coeff σ := by
  rw [a1HatD0_eq_add]
  exact diagShiftInvariant_add diagShiftInvariant_a1SplitD1 diagShiftInvariant_a1SplitD2

private lemma diagShiftInvariant_a1MslD :
    ∀ σ ∈ a1MslD.support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) (a1MslD.coeff σ) = a1MslD.coeff σ := by
  rw [a1MslD_uDiff]
  exact diagShiftInvariant_add
    (diagShiftInvariant_singleShift fun c ↦ shiftRatFunc_diag_uDiff_div_uDiff c (-2))
    (diagShiftInvariant_singleShift fun c ↦ shiftRatFunc_diag_uDiff_div_uDiff c 2)

private lemma diagShiftInvariant_a1MslD_add_two :
    ∀ σ ∈ (a1MslD + algebraMap ℂ (RationalShiftOp 2) 2).support, ∀ c : ℂ,
      shiftRatFunc (c • ![1, 1]) ((a1MslD + algebraMap ℂ (RationalShiftOp 2) 2).coeff σ) =
        (a1MslD + algebraMap ℂ (RationalShiftOp 2) 2).coeff σ := by
  refine diagShiftInvariant_add diagShiftInvariant_a1MslD ?_
  rw [RationalShiftOp.algebraMap_eq]
  exact diagShiftInvariant_singleShift fun c ↦ AlgEquiv.commutes _ _

private lemma diagReduce_a1SplitD1 :
    diagReduce a1SplitD1 =
      singleShift ![-1, 0]
          (algebraMap ℂ (RatFuncn 2) 3 *
            ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) 1))) +
        singleShift ![3, 0]
          ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 1)) := by
  rw [a1SplitD1_uDiff, diagReduce_add, diagReduce_singleShift, diagReduce_singleShift]
  norm_num

private lemma diagReduce_a1SplitD2 :
    diagReduce a1SplitD2 =
      singleShift ![1, 0]
          (algebraMap ℂ (RatFuncn 2) 3 *
            ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) (-1)))) +
        singleShift ![-3, 0]
          ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-1))) := by
  rw [a1SplitD2_uDiff, diagReduce_add, diagReduce_singleShift, diagReduce_singleShift]
  norm_num

private lemma diagReduce_a1MslD :
    diagReduce a1MslD =
      singleShift ![2, 0] ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / uDiff) +
        singleShift ![-2, 0] ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / uDiff) := by
  rw [a1MslD_uDiff, diagReduce_add, diagReduce_singleShift, diagReduce_singleShift]
  norm_num

private lemma diagReduce_a1QmD :
    diagReduce a1QmD =
      (singleShift ![4, 0]
          ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 2)) -
        singleShift 0
          ((uDiff + algebraMap ℂ (RatFuncn 2) (-2)) / (uDiff + algebraMap ℂ (RatFuncn 2) 2))) +
      (singleShift ![-4, 0]
          ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-2))) -
        singleShift 0
          ((uDiff + algebraMap ℂ (RatFuncn 2) 2) / (uDiff + algebraMap ℂ (RatFuncn 2) (-2)))) := by
  rw [a1QmD_uDiff, diagReduce_add, diagReduce_sub, diagReduce_sub, diagReduce_singleShift,
    diagReduce_singleShift, diagReduce_singleShift]
  norm_num
  have h0 : (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 := by
    funext i; revert i; refine Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [h0]

private lemma div_add_const_eq {R : Type*} [Field R] (a b c : R) (hb : b ≠ 0) :
    a / b + c = (a + c * b) / b := by
  rw [div_add', mul_comm c b]
  exact hb

private lemma neg_div_add_neg_div_add_const {R : Type*} [Field R] (a b c d e : R)
    (hb : b ≠ 0) (hd : d ≠ 0) :
    -(a / b) + -(c / d) + e = (-a * d + -c * b + e * (b * d)) / (b * d) := by
  rw [← neg_div, ← neg_div, div_add_div _ _ hb hd, div_add_const_eq _ _ _ (mul_ne_zero hb hd)]
  ring

/-- Proposition 7.3: $D_1 D_2 \sim 3 D^{\mathrm{qm}} + 16$. -/
theorem diagSim_a1SplitD1_mul_a1SplitD2_qm :
    DiagSim (a1SplitD1 * a1SplitD2) (3 • a1QmD + algebraMap ℂ (RationalShiftOp 2) 16) := by
  have h00 : (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 := by
    funext i; revert i; refine Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [diagSim_iff, diagReduce_mul_of_diagShiftInvariant _ _ diagShiftInvariant_a1SplitD2,
    diagReduce_add, diagReduce_nsmul, diagReduce_algebraMap,
    diagReduce_a1SplitD1, diagReduce_a1SplitD2, diagReduce_a1QmD, three_nsmul_eq_smul]
  rw [Algebra.smul_def (3 : ℂ), RationalShiftOp.algebraMap_eq, RationalShiftOp.algebraMap_eq]
  simp only [add_mul, mul_add, mul_sub, singleShift_mul_singleShift, vec2_add_const,
    zero_add, add_zero, shiftRatFunc_zero, shiftRatFunc_uDiff_div, map_mul, AlgEquiv.commutes]
  norm_num
  rw [h00]
  ext ν
  simp only [RationalShiftOp.coeff_add, RationalShiftOp.coeff_sub, coeff_singleShift]
  have hm2 : uDiff - 2 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 2
  have hm1 : uDiff - 1 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 1
  have hp1 : uDiff + 1 ≠ 0 := by simpa using uDiff_add_int_ne_zero 1
  have hp2 : uDiff + 2 ≠ 0 := by simpa using uDiff_add_int_ne_zero 2
  by_cases h0 : ν = 0
  · subst h0
    simp only [↓reduceIte]
    norm_num [vec2_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
      vec2_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)]
    simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_lr, div_mul_div_comm]
    rw [div_add_div _ _ (mul_ne_zero hp1 hm2) (mul_ne_zero hp1 hp2)]
    rw [show -(3 * ((uDiff - 2) / (uDiff + 2))) - 3 * ((uDiff + 2) / (uDiff - 2)) + 16 =
        -(3 * (uDiff - 2) / (uDiff + 2)) + -(3 * (uDiff + 2) / (uDiff - 2)) + 16 by ring]
    rw [neg_div_add_neg_div_add_const _ _ _ _ _ hp2 hm2,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hp1 hm2) (mul_ne_zero hp1 hp2))
        (mul_ne_zero hp2 hm2)]
    ring
  · by_cases h4 : ν = ![4, 0]
    · subst h4
      simp only [↓reduceIte]
      norm_num [(vec2_ne_zero (by norm_num : (4 : ℂ) ≠ 0)).symm,
        vec2_ne_vec2 (by norm_num : (-4 : ℂ) ≠ 4)]
      simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_r]
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hp1 hp2) hp2]
      ring
    · by_cases hm4 : ν = ![-4, 0]
      · subst hm4
        simp only [↓reduceIte]
        norm_num [(vec2_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)).symm,
          vec2_ne_vec2 (by norm_num : (4 : ℂ) ≠ -4)]
        simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_l]
        rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hp1 hm2) hm2]
        ring
      · simp [Ne.symm h0, Ne.symm h4, Ne.symm hm4]

private lemma diagReduce_a1MslD_sq :
    (diagReduce a1MslD) ^ 2 =
      singleShift ![4, 0] ((uDiff - 2) / (uDiff + 2)) +
        singleShift ![-4, 0] ((uDiff + 2) / (uDiff - 2)) +
        singleShift 0
          ((2 * uDiff ^ 2 - 24) / ((uDiff + 2) * (uDiff - 2))) := by
  have h00 : (![(0 : ℂ), 0] : Fin 2 → ℂ) = 0 := by
    funext i; revert i; refine Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [sq, diagReduce_a1MslD]
  simp only [add_mul, mul_add, singleShift_mul_singleShift, vec2_add_const,
    shiftRatFunc_uDiff_div_uDiff]
  norm_num
  rw [h00]
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have h0 : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
  have hp2 : uDiff + 2 ≠ 0 := by simpa using uDiff_add_int_ne_zero 2
  have hm2 : uDiff - 2 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 2
  by_cases h4 : ν = ![4, 0]
  · subst h4
    have hne1 : (![-4, 0] : Fin 2 → ℂ) ≠ ![4, 0] := vec2_ne_vec2 (by norm_num)
    have hne2 : (0 : Fin 2 → ℂ) ≠ ![4, 0] := (vec2_ne_zero (by norm_num)).symm
    simp only [↓reduceIte, hne1, hne2, add_zero]
    simp only [div_mul_div_comm, map_ofNat, ← sub_eq_add_neg]
    rw [div_eq_div_iff (mul_ne_zero h0 hp2) hp2]
    ring
  · by_cases hm4 : ν = ![-4, 0]
    · subst hm4
      have hne1 : (![4, 0] : Fin 2 → ℂ) ≠ ![-4, 0] := vec2_ne_vec2 (by norm_num)
      have hne2 : (0 : Fin 2 → ℂ) ≠ ![-4, 0] := (vec2_ne_zero (by norm_num)).symm
      simp only [↓reduceIte, hne1, hne2, add_zero, zero_add]
      simp only [div_mul_div_comm, map_ofNat, ← sub_eq_add_neg]
      rw [div_eq_div_iff (mul_ne_zero h0 hm2) hm2]
      ring
    · by_cases hzero : ν = 0
      · subst hzero
        have hne1 : (![4, 0] : Fin 2 → ℂ) ≠ 0 := vec2_ne_zero (by norm_num)
        have hne2 : (![-4, 0] : Fin 2 → ℂ) ≠ 0 := vec2_ne_zero (by norm_num)
        simp only [↓reduceIte, hne1, hne2, add_zero, zero_add]
        simp only [div_mul_div_comm, map_ofNat, ← sub_eq_add_neg]
        rw [show uDiff * (uDiff - 2) + 2 * (uDiff - 2) = (uDiff + 2) * (uDiff - 2) by ring,
          div_add_div _ _ (mul_ne_zero h0 hm2) (mul_ne_zero h0 hp2),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero h0 hm2) (mul_ne_zero h0 hp2))
            (mul_ne_zero hp2 hm2)]
        ring
      · simp [Ne.symm h4, Ne.symm hm4, Ne.symm hzero]

/-- Proposition 7.3: $3 D^{\mathrm{qm}} + 16 \sim 3 (D^{\mathrm{msl}})^2 + 4$. -/
theorem diagSim_a1QmD_msl_sq :
    DiagSim (3 • a1QmD + algebraMap ℂ (RationalShiftOp 2) 16)
      (3 • (a1MslD ^ 2) + algebraMap ℂ (RationalShiftOp 2) 4) := by
  rw [diagSim_iff, diagReduce_add, diagReduce_nsmul, diagReduce_algebraMap,
    diagReduce_add, diagReduce_nsmul, diagReduce_algebraMap,
    diagReduce_pow_of_diagShiftInvariant _ diagShiftInvariant_a1MslD 2,
    diagReduce_a1QmD, diagReduce_a1MslD_sq, three_nsmul_eq_smul, three_nsmul_eq_smul]
  rw [Algebra.smul_def (3 : ℂ), Algebra.smul_def (3 : ℂ), RationalShiftOp.algebraMap_eq,
    RationalShiftOp.algebraMap_eq, RationalShiftOp.algebraMap_eq]
  simp only [add_mul, mul_add, mul_sub, singleShift_mul_singleShift, zero_add, shiftRatFunc_zero]
  ext ν
  simp only [RationalShiftOp.coeff_add, RationalShiftOp.coeff_sub, coeff_singleShift]
  have hp2 : uDiff + 2 ≠ 0 := by simpa using uDiff_add_int_ne_zero 2
  have hm2 : uDiff - 2 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 2
  by_cases h0 : ν = 0
  · subst h0
    simp only [↓reduceIte]
    norm_num [vec2_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
      vec2_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)]
    simp only [map_ofNat, ← sub_eq_add_neg]
    rw [show -(3 * ((uDiff - 2) / (uDiff + 2))) - 3 * ((uDiff + 2) / (uDiff - 2)) + 16 =
        -(3 * (uDiff - 2) / (uDiff + 2)) + -(3 * (uDiff + 2) / (uDiff - 2)) + 16 by ring]
    rw [neg_div_add_neg_div_add_const _ _ _ _ _ hp2 hm2,
      show uDiff * uDiff + 2 * uDiff - (uDiff * 2 + 4) = (uDiff + 2) * (uDiff - 2) by ring,
      mul_div_assoc',
      div_add_const_eq _ _ _ (mul_ne_zero hp2 hm2),
      div_eq_div_iff (mul_ne_zero hp2 hm2) (mul_ne_zero hp2 hm2)]
    ring
  · by_cases h4 : ν = ![4, 0]
    · subst h4
      simp only [↓reduceIte]
      norm_num [(vec2_ne_zero (by norm_num : (4 : ℂ) ≠ 0)).symm,
        vec2_ne_vec2 (by norm_num : (-4 : ℂ) ≠ 4)]
      simp only [map_ofNat, ← sub_eq_add_neg]
    · by_cases hm4 : ν = ![-4, 0]
      · subst hm4
        simp only [↓reduceIte]
        norm_num [(vec2_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)).symm,
          vec2_ne_vec2 (by norm_num : (4 : ℂ) ≠ -4)]
        simp only [map_ofNat, ← sub_eq_add_neg]
      · simp [Ne.symm h0, Ne.symm h4, Ne.symm hm4]

/-- Proposition 7.3: $D_1 D_2 \sim 3 (D^{\mathrm{msl}})^2 + 4$. -/
theorem diagSim_a1SplitD1_mul_a1SplitD2_msl_sq :
    DiagSim (a1SplitD1 * a1SplitD2) (3 • (a1MslD ^ 2) + algebraMap ℂ (RationalShiftOp 2) 4) :=
  diagSim_a1SplitD1_mul_a1SplitD2_qm.trans diagSim_a1QmD_msl_sq

private lemma diagReduce_a1SplitD1_sq :
    (diagReduce a1SplitD1) ^ 2 =
      singleShift ![-2, 0] ((9 * (uDiff + 2)) / uDiff) +
        singleShift ![2, 0] ((6 * uDiff ^ 2 + 12 * uDiff - 72) / (uDiff * (uDiff + 4))) +
        singleShift ![6, 0] ((uDiff - 2) / (uDiff + 4)) := by
  rw [sq, diagReduce_a1SplitD1]
  simp only [add_mul, mul_add, singleShift_mul_singleShift, vec2_add_const, map_mul,
    AlgEquiv.commutes, shiftRatFunc_uDiff_div]
  norm_num
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have h0 : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
  have hp1 : uDiff + 1 ≠ 0 := by simpa using uDiff_add_int_ne_zero 1
  have hp4 : uDiff + 4 ≠ 0 := by simpa using uDiff_add_int_ne_zero 4
  by_cases hm2 : ν = ![-2, 0]
  · subst hm2
    have hne1 : (![2, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
    have hne2 : (![6, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
    simp only [↓reduceIte, hne1, hne2, add_zero]
    simp only [map_ofNat, rat_mul_div_lr]
    rw [div_eq_div_iff (mul_ne_zero hp1 h0) h0]; ring
  · by_cases h2 : ν = ![2, 0]
    · subst h2
      have hne1 : (![-2, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
      have hne2 : (![6, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
      simp only [↓reduceIte, hne1, hne2, add_zero, zero_add]
      simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_l, rat_mul_div_r]
      rw [show uDiff * uDiff + uDiff * 4 = uDiff * (uDiff + 4) by ring,
        div_add_div _ _ (mul_ne_zero hp1 hp4) (mul_ne_zero hp1 h0),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hp1 hp4) (mul_ne_zero hp1 h0))
          (mul_ne_zero h0 hp4)]
      ring
    · by_cases h6 : ν = ![6, 0]
      · subst h6
        have hne1 : (![-2, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
        have hne2 : (![2, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
        simp only [↓reduceIte, hne1, hne2, zero_add]
        simp only [map_ofNat, ← sub_eq_add_neg, div_mul_div_comm]
        rw [div_eq_div_iff (mul_ne_zero hp1 hp4) hp4]; ring
      · simp [Ne.symm hm2, Ne.symm h2, Ne.symm h6]

private lemma diagReduce_a1SplitD2_sq :
    (diagReduce a1SplitD2) ^ 2 =
      singleShift ![2, 0] ((9 * (uDiff - 2)) / uDiff) +
        singleShift ![-2, 0] ((6 * uDiff ^ 2 - 12 * uDiff - 72) / (uDiff * (uDiff - 4))) +
        singleShift ![-6, 0] ((uDiff + 2) / (uDiff - 4)) := by
  rw [sq, diagReduce_a1SplitD2]
  simp only [add_mul, mul_add, singleShift_mul_singleShift, vec2_add_const, map_mul,
    AlgEquiv.commutes, shiftRatFunc_uDiff_div]
  norm_num
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have h0 : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
  have hm1 : uDiff - 1 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 1
  have hm4 : uDiff - 4 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 4
  by_cases h2 : ν = ![2, 0]
  · subst h2
    have hne1 : (![-2, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
    have hne2 : (![-6, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
    simp only [↓reduceIte, hne1, hne2, add_zero]
    simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_lr]
    rw [div_eq_div_iff (mul_ne_zero hm1 h0) h0]; ring
  · by_cases hm2 : ν = ![-2, 0]
    · subst hm2
      have hne1 : (![2, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
      have hne2 : (![-6, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
      simp only [↓reduceIte, hne1, hne2, add_zero, zero_add]
      simp only [map_ofNat, ← sub_eq_add_neg, rat_mul_div_l, rat_mul_div_r]
      rw [div_add_div _ _ (mul_ne_zero hm1 hm4) (mul_ne_zero hm1 h0),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hm1 hm4) (mul_ne_zero hm1 h0))
          (mul_ne_zero h0 hm4)]
      ring
    · by_cases hm6 : ν = ![-6, 0]
      · subst hm6
        have hne1 : (![2, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
        have hne2 : (![-2, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
        simp only [↓reduceIte, hne1, hne2, zero_add]
        simp only [map_ofNat, ← sub_eq_add_neg, div_mul_div_comm]
        rw [div_eq_div_iff (mul_ne_zero hm1 hm4) hm4]; ring
      · simp [Ne.symm h2, Ne.symm hm2, Ne.symm hm6]

private lemma diagReduce_a1MslD_cube :
    (diagReduce a1MslD) ^ 2 * diagReduce a1MslD =
      singleShift ![6, 0] ((uDiff - 2) / (uDiff + 4)) +
        singleShift ![-6, 0] ((uDiff + 2) / (uDiff - 4)) +
        singleShift ![2, 0] ((3 * uDiff ^ 2 + 6 * uDiff - 48) / (uDiff * (uDiff + 4))) +
        singleShift ![-2, 0] ((3 * uDiff ^ 2 - 6 * uDiff - 48) / (uDiff * (uDiff - 4))) := by
  rw [diagReduce_a1MslD_sq, diagReduce_a1MslD]
  simp only [add_mul, mul_add, singleShift_mul_singleShift, vec2_add_const, zero_add,
    shiftRatFunc_uDiff_div_uDiff]
  norm_num
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have h0 : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
  have hp2 : uDiff + 2 ≠ 0 := by simpa using uDiff_add_int_ne_zero 2
  have hm2 : uDiff - 2 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 2
  have hp4 : uDiff + 4 ≠ 0 := by simpa using uDiff_add_int_ne_zero 4
  have hm4 : uDiff - 4 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 4
  by_cases h6 : ν = ![6, 0]
  · subst h6
    have hne1 : (![2, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
    have hne2 : (![-2, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
    have hne3 : (![-6, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
    simp only [↓reduceIte, hne1, hne2, hne3, add_zero]
    simp only [div_mul_div_comm, map_ofNat]
    rw [div_eq_div_iff (mul_ne_zero hp2 hp4) hp4]; ring
  · by_cases hm6 : ν = ![-6, 0]
    · subst hm6
      have hne1 : (![6, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
      have hne2 : (![2, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
      have hne3 : (![-2, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
      simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
      simp only [div_mul_div_comm, map_ofNat, ← sub_eq_add_neg]
      rw [div_eq_div_iff (mul_ne_zero hm2 hm4) hm4]; ring
    · by_cases h2 : ν = ![2, 0]
      · subst h2
        have hne1 : (![6, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
        have hne2 : (![-2, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
        have hne3 : (![-6, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
        simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
        simp only [div_mul_div_comm, map_ofNat, ← sub_eq_add_neg]
        rw [show uDiff * (uDiff - 2) + 2 * (uDiff - 2) = (uDiff + 2) * (uDiff - 2) by ring,
          show uDiff * uDiff + uDiff * 4 = uDiff * (uDiff + 4) by ring,
          div_add_div _ _ (mul_ne_zero (mul_ne_zero hp2 hm2) h0) (mul_ne_zero hp2 hp4),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hp2 hm2) h0) (mul_ne_zero hp2 hp4))
            (mul_ne_zero h0 hp4)]
        ring
      · by_cases hm2s : ν = ![-2, 0]
        · subst hm2s
          have hne1 : (![6, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
          have hne2 : (![2, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
          have hne3 : (![-6, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
          simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
          simp only [div_mul_div_comm, map_ofNat, ← sub_eq_add_neg]
          rw [show uDiff * (uDiff - 2) + 2 * (uDiff - 2) = (uDiff + 2) * (uDiff - 2) by ring,
            div_add_div _ _ (mul_ne_zero hm2 hm4) (mul_ne_zero (mul_ne_zero hp2 hm2) h0),
            div_eq_div_iff
              (mul_ne_zero (mul_ne_zero hm2 hm4) (mul_ne_zero (mul_ne_zero hp2 hm2) h0))
              (mul_ne_zero h0 hm4)]
          ring
        · simp [Ne.symm h6, Ne.symm hm6, Ne.symm h2, Ne.symm hm2s]

/-- Proposition 7.3: $\widehat{D}_0^2 \sim (D^{\mathrm{msl}} + 2)^3$. -/
theorem diagSim_a1HatD0_sq :
    DiagSim (a1HatD0 ^ 2) ((a1MslD + algebraMap ℂ (RationalShiftOp 2) 2) ^ 3) := by
  rw [diagSim_iff, diagReduce_pow_of_diagShiftInvariant _ diagShiftInvariant_a1HatD0 2,
    diagReduce_pow_of_diagShiftInvariant _ diagShiftInvariant_a1MslD_add_two 3,
    a1HatD0_eq_add, diagReduce_add, diagReduce_add, diagReduce_algebraMap]
  set A := diagReduce a1SplitD1
  set B := diagReduce a1SplitD2
  set M := diagReduce a1MslD
  have hAB_comm : A * B = B * A := by
    dsimp only [A, B]
    rw [← diagReduce_mul_of_diagShiftInvariant _ _ diagShiftInvariant_a1SplitD2,
      ← diagReduce_mul_of_diagShiftInvariant _ _ diagShiftInvariant_a1SplitD1,
      commute_a1SplitD1_a1SplitD2.eq]
  have hAB_eq : A * B = (3 : ℂ) • (M ^ 2) + algebraMap ℂ (RationalShiftOp 2) 4 := by
    have h := diagSim_a1SplitD1_mul_a1SplitD2_msl_sq
    rw [diagSim_iff, diagReduce_mul_of_diagShiftInvariant _ _ diagShiftInvariant_a1SplitD2,
      diagReduce_add, diagReduce_nsmul, diagReduce_algebraMap,
      diagReduce_pow_of_diagShiftInvariant _ diagShiftInvariant_a1MslD 2,
      three_nsmul_eq_smul] at h
    exact h
  have hL_exp : (A + B) ^ 2 =
      (A ^ 2 + B ^ 2) + ((6 : ℂ) • (M ^ 2) + algebraMap ℂ (RationalShiftOp 2) 8) := by
    have h2 : (A + B) ^ 2 = A ^ 2 + B ^ 2 + (2 : ℂ) • (A * B) := by
      calc (A + B) ^ 2 = (A + B) * (A + B) := sq _
        _ = A * A + (A * B + B * A) + B * B := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = A ^ 2 + B ^ 2 + (A * B + A * B) := by rw [← hAB_comm, sq, sq]; abel
        _ = A ^ 2 + B ^ 2 + (2 : ℂ) • (A * B) := by
            rw [← two_smul ℂ (A * B), two_smul]
    rw [h2, hAB_eq, smul_add, smul_smul, show (2 : ℂ) * 3 = 6 by norm_num,
      Algebra.smul_def (2 : ℂ), ← map_mul, show (2 : ℂ) * 4 = 8 by norm_num]
  have hM2 : M * algebraMap ℂ (RationalShiftOp 2) 2 = algebraMap ℂ (RationalShiftOp 2) 2 * M :=
    (Algebra.commutes (2 : ℂ) M).symm
  have hR_exp : (M + algebraMap ℂ (RationalShiftOp 2) 2) ^ 3 =
      (M ^ 2 * M + (12 : ℂ) • M) +
        ((6 : ℂ) • (M ^ 2) + algebraMap ℂ (RationalShiftOp 2) 8) := by
    set c2 := algebraMap ℂ (RationalShiftOp 2) 2
    have hc2_smul : ∀ X : RationalShiftOp 2, c2 * X = (2 : ℂ) • X := fun X ↦
      (Algebra.smul_def (2 : ℂ) X).symm
    have hsq : (M + c2) * (M + c2) = M ^ 2 + (2 : ℂ) • (c2 * M) + c2 * c2 := by
      calc (M + c2) * (M + c2) = M * M + (M * c2 + c2 * M) + c2 * c2 := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = M ^ 2 + (c2 * M + c2 * M) + c2 * c2 := by rw [sq, hM2]
        _ = M ^ 2 + (2 : ℂ) • (c2 * M) + c2 * c2 := by rw [← two_smul ℂ (c2 * M), two_smul]
    have hcub : (M + c2) ^ 3 = (M + c2) * (M + c2) * (M + c2) := by
      rw [pow_succ, pow_succ, pow_one]
    have hc4 : c2 * c2 = algebraMap ℂ (RationalShiftOp 2) 4 := by
      dsimp only [c2]; rw [← map_mul]; norm_num
    have hc8 : c2 * c2 * c2 = algebraMap ℂ (RationalShiftOp 2) 8 := by
      rw [hc4]; dsimp only [c2]; rw [← map_mul]; norm_num
    have hM2c : M ^ 2 * c2 = c2 * M ^ 2 := (Algebra.commutes (2 : ℂ) (M ^ 2)).symm
    have h6 : M ^ 2 * c2 + (2 : ℂ) • (c2 * M) * M = (6 : ℂ) • (M ^ 2) := by
      rw [hM2c, smul_mul_assoc, mul_assoc, ← sq, hc2_smul, smul_smul, ← add_smul]
      norm_num
    have h12 : (2 : ℂ) • (c2 * M) * c2 + c2 * c2 * M = (12 : ℂ) • M := by
      rw [smul_mul_assoc, mul_assoc, hM2, hc2_smul, hc2_smul, hc4, ← Algebra.smul_def (4 : ℂ),
        smul_smul, smul_smul, ← add_smul]
      norm_num
    calc (M + c2) ^ 3 = (M ^ 2 + (2 : ℂ) • (c2 * M) + c2 * c2) * (M + c2) := by rw [hcub, hsq]
      _ = M ^ 2 * M + (2 : ℂ) • (c2 * M) * M + c2 * c2 * M +
            (M ^ 2 * c2 + (2 : ℂ) • (c2 * M) * c2 + c2 * c2 * c2) := by
          rw [mul_add, add_mul, add_mul, add_mul, add_mul]
      _ = (M ^ 2 * M + ((2 : ℂ) • (c2 * M) * c2 + c2 * c2 * M)) +
            ((M ^ 2 * c2 + (2 : ℂ) • (c2 * M) * M) + c2 * c2 * c2) := by abel
      _ = (M ^ 2 * M + (12 : ℂ) • M) + ((6 : ℂ) • (M ^ 2) + algebraMap ℂ (RationalShiftOp 2) 8) :=
          by rw [h6, h12, hc8]
  rw [hL_exp, hR_exp]
  congr 1
  dsimp only [A, B, M]
  rw [diagReduce_a1SplitD1_sq, diagReduce_a1SplitD2_sq, diagReduce_a1MslD_cube,
    diagReduce_a1MslD, Algebra.smul_def (12 : ℂ), RationalShiftOp.algebraMap_eq]
  simp only [mul_add, singleShift_mul_singleShift, zero_add, shiftRatFunc_zero]
  ext ν
  simp only [RationalShiftOp.coeff_add, coeff_singleShift]
  have h0 : uDiff ≠ 0 := by simpa using uDiff_add_int_ne_zero 0
  have hp4 : uDiff + 4 ≠ 0 := by simpa using uDiff_add_int_ne_zero 4
  have hm4 : uDiff - 4 ≠ 0 := by simpa using uDiff_sub_int_ne_zero 4
  by_cases h6 : ν = ![6, 0]
  · subst h6
    have hne1 : (![-2, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
    have hne2 : (![2, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
    have hne3 : (![-6, 0] : Fin 2 → ℂ) ≠ ![6, 0] := vec2_ne_vec2 (by norm_num)
    simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
  · by_cases hm6 : ν = ![-6, 0]
    · subst hm6
      have hne1 : (![-2, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
      have hne2 : (![2, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
      have hne3 : (![6, 0] : Fin 2 → ℂ) ≠ ![-6, 0] := vec2_ne_vec2 (by norm_num)
      simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
    · by_cases h2 : ν = ![2, 0]
      · subst h2
        have hne1 : (![-2, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
        have hne2 : (![6, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
        have hne3 : (![-6, 0] : Fin 2 → ℂ) ≠ ![2, 0] := vec2_ne_vec2 (by norm_num)
        simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
        simp only [map_neg, map_ofNat, ← sub_eq_add_neg]
        rw [show uDiff * uDiff + uDiff * 4 = uDiff * (uDiff + 4) by ring,
          mul_div_assoc',
          div_add_div _ _ (mul_ne_zero h0 hp4) h0,
          div_add_div _ _ (mul_ne_zero h0 hp4) h0,
          div_eq_div_iff (mul_ne_zero (mul_ne_zero h0 hp4) h0)
            (mul_ne_zero (mul_ne_zero h0 hp4) h0)]
        ring
      · by_cases hm2s : ν = ![-2, 0]
        · subst hm2s
          have hne1 : (![2, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
          have hne2 : (![6, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
          have hne3 : (![-6, 0] : Fin 2 → ℂ) ≠ ![-2, 0] := vec2_ne_vec2 (by norm_num)
          simp only [↓reduceIte, hne1, hne2, hne3, add_zero, zero_add]
          simp only [map_ofNat]
          rw [mul_div_assoc',
            div_add_div _ _ h0 (mul_ne_zero h0 hm4),
            div_add_div _ _ (mul_ne_zero h0 hm4) h0,
            div_eq_div_iff (mul_ne_zero h0 (mul_ne_zero h0 hm4))
              (mul_ne_zero (mul_ne_zero h0 hm4) h0)]
          ring
        · simp [Ne.symm h6, Ne.symm hm6, Ne.symm h2, Ne.symm hm2s]

/-- Proposition 7.3: $D^{\mathrm{qm}}$ admits an entire application on every diagonal-constant
quasi-invariant $p \in \mathcal{R}^a_{A_1}$. -/
theorem hasEntireApplication_a1QmD {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring)
    (hp_diag : ConstAlongDiag p) : HasEntireApplication a1QmD p := by
  have hp_anal : AnalyticOnNhd ℂ p Set.univ := (mem_a1QuasiInvariantSubring.mp hp).1
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp_anal z (mem_univ z)).continuousAt
  have h12 : HasEntireApplication (a1SplitD1 * a1SplitD2) p :=
    HasEntireApplication.mul hp_anal (hasEntireApplication_a1SplitD2 hp)
      (hasEntireApplication_a1SplitD1 (applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring hp))
  have hqm16 : HasEntireApplication (3 • a1QmD + algebraMap ℂ (RationalShiftOp 2) 16) p :=
    hasEntireApplication_of_diagSim diagSim_a1SplitD1_mul_a1SplitD2_qm hp_cont hp_diag h12
  have h3qm : HasEntireApplication ((3 : ℂ) • a1QmD) p := by
    have hsub := hqm16.sub hp_cont (hasEntireApplication_algebraMap 16 hp_anal)
    rw [add_sub_cancel_right, three_nsmul_eq_smul] at hsub
    exact hsub
  have hsmul := (applyEntire_smul (3⁻¹ : ℂ) hp_anal h3qm).1
  rwa [inv_smul_smul₀ (by norm_num : (3 : ℂ) ≠ 0)] at hsmul

/-- Proposition 7.3: $D^{\mathrm{qm}}$ preserves diagonal-constant functions in
$\mathcal{R}^a_{A_1}$. -/
theorem applyEntire_a1QmD_mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a1QuasiInvariantSubring) (hp_diag : ConstAlongDiag p) :
    applyEntire a1QmD p ∈ a1QuasiInvariantSubring := by
  have hp_anal : AnalyticOnNhd ℂ p Set.univ := (mem_a1QuasiInvariantSubring.mp hp).1
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp_anal z (mem_univ z)).continuousAt
  have hD2 : HasEntireApplication a1SplitD2 p := hasEntireApplication_a1SplitD2 hp
  have hD1 : HasEntireApplication a1SplitD1 (applyEntire a1SplitD2 p) :=
    hasEntireApplication_a1SplitD1 (applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring hp)
  have h12 : HasEntireApplication (a1SplitD1 * a1SplitD2) p :=
    HasEntireApplication.mul hp_anal hD2 hD1
  have h12_mem : applyEntire (a1SplitD1 * a1SplitD2) p ∈ a1QuasiInvariantSubring := by
    rw [applyEntire_mul hp_anal hD2 hD1]
    exact applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring
      (applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring hp)
  have hqm : HasEntireApplication a1QmD p := hasEntireApplication_a1QmD hp hp_diag
  have h3qm := applyEntire_smul (3 : ℂ) hp_anal hqm
  have h16 := hasEntireApplication_algebraMap 16 hp_anal
  have hqm16 : HasEntireApplication ((3 : ℂ) • a1QmD + algebraMap ℂ (RationalShiftOp 2) 16) p :=
    h3qm.1.add hp_cont h16
  have hsim' : DiagSim (a1SplitD1 * a1SplitD2)
      ((3 : ℂ) • a1QmD + algebraMap ℂ (RationalShiftOp 2) 16) := by
    rw [← three_nsmul_eq_smul a1QmD]
    exact diagSim_a1SplitD1_mul_a1SplitD2_qm
  have heq_diag := applyEntire_eq_of_diagSim hsim' hp_diag h12 hqm16
  rw [applyEntire_add hp_cont h3qm.1 h16, h3qm.2, applyEntire_algebraMap 16 hp_anal] at heq_diag
  have h_formula : applyEntire a1QmD p =
      fun z ↦ (3⁻¹ : ℂ) * (applyEntire (a1SplitD1 * a1SplitD2) p z - 16 * p z) := by
    ext z
    have hz := congrFun heq_diag z
    change applyEntire (a1SplitD1 * a1SplitD2) p z = 3 * applyEntire a1QmD p z + 16 * p z at hz
    linear_combination -(3⁻¹ : ℂ) * hz
  rw [h_formula]
  have h3inv_mem : (fun _ : Fin 2 → ℂ ↦ (3⁻¹ : ℂ)) ∈ a1QuasiInvariantSubring :=
    mem_a1QuasiInvariantSubring.mpr ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ rfl⟩
  have h16_mem : (fun _ : Fin 2 → ℂ ↦ (16 : ℂ)) ∈ a1QuasiInvariantSubring :=
    mem_a1QuasiInvariantSubring.mpr ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ rfl⟩
  exact a1QuasiInvariantSubring.mul_mem h3inv_mem
    (a1QuasiInvariantSubring.sub_mem h12_mem (a1QuasiInvariantSubring.mul_mem h16_mem hp))

/-- Non-vacuity witness polynomial $(z_1 - z_2)^2$ lying in $\mathcal{R}^a_{A_1}$ and constant
along the diagonal direction $(1, 1)$. -/
noncomputable def a1WitnessPoly : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2

theorem a1WitnessPoly_def :
    a1WitnessPoly = (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 := by rfl

/-- Non-vacuity of Proposition 7.3: $(z_1 - z_2)^2$ belongs to $\mathcal{R}^a_{A_1}$ and is
constant along $(1, 1)$. -/
theorem a1WitnessPoly_mem_and_constAlongDiag :
    (fun z ↦ MvPolynomial.eval z a1WitnessPoly) ∈ a1QuasiInvariantSubring ∧
      ConstAlongDiag (fun z ↦ MvPolynomial.eval z a1WitnessPoly) := by
  refine ⟨mem_a1QuasiInvariantSubring.mpr ⟨?_, fun z hz ↦ ?_⟩, fun z c ↦ ?_⟩
  · intro z _
    have hz01 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ y 0 - y 1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt z |>.sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt z)
    exact (hz01.mul hz01).congr (Filter.Eventually.of_forall fun y ↦ by
      simp only [a1WitnessPoly_def, Pi.mul_apply, sq, map_mul, map_sub, MvPolynomial.eval_X])
  · simp only [a1WitnessPoly_def, map_pow, map_sub, MvPolynomial.eval_X,
      Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]
    ring
  · simp only [a1WitnessPoly_def, map_pow, map_sub, MvPolynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem a1WitnessPoly_eval_ne_zero :
    MvPolynomial.eval ![1, 0] a1WitnessPoly = 1 := by
  simp [a1WitnessPoly_def]

end DiagonalEquivalence

end Papers.arxiv_2204_03677
