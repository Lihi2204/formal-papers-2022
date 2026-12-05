module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2201_05704.DualSOCPTable8
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix II Non-Vacuity, Table 5 `N`-Scaled Dual, Lemma 10 Reuse, Figure 2, and Errata

Formalizes the remainder of Appendix II.1 and all of Appendix II.3 (`minimum_overlap_7.tex`,
lines 934–1237, Tables 7–8 , , Lemma 10
, `\eqref{changeinobj}`, `\eqref{geineq}`, and Figure 2 ) of
`arXiv:2201.05704v1` under standard Lean axioms, building on `DualSOCPTable8.lean`:

1. **Non-vacuity witnesses (`DualSOCPTable8`)**: `dualWitnessQuarter` (`dualSOCPObj = 1 / 4` for
   all `0 < N`) and `dualWitnessStrict` (positive `ye_obnd`, `ye_ckbnd2`, `ye_dkbnd2`, `ye_ep2`,
   `ye_del2` for all `0 < N`).
2. **Table 5 `N`-scaled `cosup` dual interface**: `scaleCosupDual`, `*Scaled` expressions, exact
   equivalences with `DualSOCPTable8` for `0 < N`, and weak duality to `overlapSupNorm`.
3. **Appendix II.3 Solution Reuse Lemma**: exact shift identities
   `dualSOCPObj_sub_eq` and `dualSOCPObjScaled_sub_eq` (matching `\eqref{changeinobj}` verbatim),
   general parametric density bounds `overlapSupNorm_ge_of_dualReuse` and
   `overlapSupNorm_ge_of_dualReuseScaled`, and unconditional joint non-vacuity
   `dualReuseScaled_nonvacuity_constHalfDensity`.
4. **Appendix II.3 Figure 2 ( / `\eqref{geineq}`)**: `oneEllipseCondition`,
   explicit admissible witness `oneEllipseDensity`, and `(25000, 7000, 10)` bounds
   `overlapSupNorm_ge_of_oneEllipse` and `overlapSupNorm_ge_of_oneEllipse_unscaled`.
5. **Counterexamples to literal Appendix II formulas**: `not_literal_table8_yeObnd`,
   `not_literal_table8_yeCkbnd2_dkbnd2_ep2_del2`, `not_literal_changeinobj`, `not_literal_geineq`.

## Source correspondence

* Appendix II.1 (`minimum_overlap_7.tex`, lines 934–1160, Tables 7–8 ,
  ): dual feasibility witnesses and sign errata counterexamples.
* Appendix II.3 (`minimum_overlap_7.tex`, lines 1188–1237, ,
  , , Fig. 2 ): parameter-reuse lemma and
  ellipse density bound.

## Formalization Notes

* Appendix II.1 (`minimum_overlap_7.tex`, Table 8 lines 1109–1123, `arXiv:2201.05704v1`): literal
  Table 8 negates `ye_obnd`, `ye_ckbnd_2`, `ye_dkbnd_2`, `ye_ep_2`, and `ye_del_2`
  (`not_literal_table8_yeObnd`, `not_literal_table8_yeCkbnd2_dkbnd2_ep2_del2`).
* Appendix II.3 (`minimum_overlap_7.tex`, lines 1195–1197, 1215–1217, ,
  ): `\eqref{changeinobj}` reflects the `N`-scaled Table 5 `cosup` constraint
  (valid for `IsDualSOCPFeasibleScaled` via `dualSOCPObjScaled_sub_eq`, but false on unscaled
  `DualSOCPTable8` as proved by `not_literal_changeinobj`), and `\eqref{geineq}` reverses the sign
  of `(p - 0.385) * 0.35962` (`not_literal_geineq`).
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Non-Vacuity Dual Witnesses (`1 / 4` Witness and Strict Interior Witness) -/

/-- Uniform averaging dual witness attaining `dualSOCPObj = 1 / 4` for arbitrary `0 < N`. -/
noncomputable def dualWitnessQuarter (N T R : ℕ) : DualSOCPPoint N T R where
  zCoscone := fun _ _ ↦ 0
  yCoscone := fun _ ↦ 0
  zPar := fun _ ↦ 0
  yPar := 0
  yWbnd1 := fun _ ↦ 1 / (2 * (N : ℝ))
  yVbnd1 := fun _ ↦ 1 / (2 * (N : ℝ))
  ySum := fun i ↦ if i.1 = 0 then 1 / (2 * (N : ℝ)) else 0
  yMean := 0
  yMome := 0
  ySinLower := fun _ ↦ 0
  ySinUpper := fun _ ↦ 0
  yCkbnd1 := fun _ ↦ 0
  yDkbnd1 := fun _ ↦ 0
  yC1bnd := fun _ ↦ 0
  yD1bnd := fun _ ↦ 0
  yEp1 := fun _ ↦ 0
  yDel1 := fun _ ↦ 0
  yCosup := 0

/-- Definitional expansion of `dualWitnessQuarter`. -/
theorem dualWitnessQuarter_def (N T R : ℕ) :
    dualWitnessQuarter N T R =
      { zCoscone := fun _ _ ↦ 0
        yCoscone := fun _ ↦ 0
        zPar := fun _ ↦ 0
        yPar := 0
        yWbnd1 := fun _ ↦ 1 / (2 * (N : ℝ))
        yVbnd1 := fun _ ↦ 1 / (2 * (N : ℝ))
        ySum := fun i ↦ if i.1 = 0 then 1 / (2 * (N : ℝ)) else 0
        yMean := 0
        yMome := 0
        ySinLower := fun _ ↦ 0
        ySinUpper := fun _ ↦ 0
        yCkbnd1 := fun _ ↦ 0
        yDkbnd1 := fun _ ↦ 0
        yC1bnd := fun _ ↦ 0
        yD1bnd := fun _ ↦ 0
        yEp1 := fun _ ↦ 0
        yDel1 := fun _ ↦ 0
        yCosup := 0 } := by rfl

/-- Strict interior dual witness showing positive `ye_obnd = 2 N - 1`, `ye_ckbnd2 = 1`,
`ye_dkbnd2 = 1`, `ye_ep2 = 1`, `ye_del2 = 1` for all `0 < N`. -/
noncomputable def dualWitnessStrict (N T R : ℕ) : DualSOCPPoint N T R where
  zCoscone := fun _ _ ↦ 0
  yCoscone := fun _ ↦ 0
  zPar := fun _ ↦ 0
  yPar := 0
  yWbnd1 := fun _ ↦ 1
  yVbnd1 := fun _ ↦ 1
  ySum := fun i ↦ if i.1 = 0 then 1 else 0
  yMean := 0
  yMome := 0
  ySinLower := fun _ ↦ 0
  ySinUpper := fun _ ↦ 0
  yCkbnd1 := fun _ ↦ 1
  yDkbnd1 := fun _ ↦ 1
  yC1bnd := fun _ ↦ 0
  yD1bnd := fun _ ↦ 0
  yEp1 := fun _ ↦ 1
  yDel1 := fun _ ↦ 1
  yCosup := 0

/-- Definitional expansion of `dualWitnessStrict`. -/
theorem dualWitnessStrict_def (N T R : ℕ) :
    dualWitnessStrict N T R =
      { zCoscone := fun _ _ ↦ 0
        yCoscone := fun _ ↦ 0
        zPar := fun _ ↦ 0
        yPar := 0
        yWbnd1 := fun _ ↦ 1
        yVbnd1 := fun _ ↦ 1
        ySum := fun i ↦ if i.1 = 0 then 1 else 0
        yMean := 0
        yMome := 0
        ySinLower := fun _ ↦ 0
        ySinUpper := fun _ ↦ 0
        yCkbnd1 := fun _ ↦ 1
        yDkbnd1 := fun _ ↦ 1
        yC1bnd := fun _ ↦ 0
        yD1bnd := fun _ ↦ 0
        yEp1 := fun _ ↦ 1
        yDel1 := fun _ ↦ 1
        yCosup := 0 } := by rfl

private lemma dualSOCPSubtotal_of_sparse {N T R : ℕ} {P : DualSOCPPoint N T R}
    (hzC : P.zCoscone = 0) (hyC : P.yCoscone = 0) (hzP : P.zPar = 0) (hyMean : P.yMean = 0)
    (hyMome : P.yMome = 0) (hySL : P.ySinLower = 0) (hySU : P.ySinUpper = 0)
    (hyC1 : P.yC1bnd = 0) (hyD1 : P.yD1bnd = 0) (j : Fin (paperPrimalDim N T R)) :
    dualSOCPSubtotal N T R P j =
      (∑ i : Fin N, paperC N T R (paperRemIdx N T R (.wbnd1 i)) j * P.yWbnd1 (i.1 + 1)) +
      (∑ i : Fin N, paperC N T R (paperRemIdx N T R (.vbnd1 i)) j * P.yVbnd1 (i.1 + 1)) +
      (∑ i : Fin 2, paperC N T R (paperRemIdx N T R (.sum i)) j * P.ySum i) +
      (∑ k : Fin T, paperC N T R (paperRemIdx N T R (.ckbnd1 k)) j * P.yCkbnd1 (k.1 + 1)) +
      (∑ k : Fin T, paperC N T R (paperRemIdx N T R (.dkbnd1 k)) j * P.yDkbnd1 (k.1 + 1)) +
      (∑ m : Fin R, paperC N T R (paperRemIdx N T R (.ep1 m)) j * P.yEp1 (m.1 + 1)) +
      (∑ m : Fin R, paperC N T R (paperRemIdx N T R (.del1 m)) j * P.yDel1 (m.1 + 1)) +
      paperC N T R (paperRemIdx N T R .cosup) j * P.yCosup := by
  rw [dualSOCPSubtotal_def, dualSOCPATzCoscone_def, dualSOCPCyCoscone_def, dualSOCPATzPar_def,
    dualSOCPCyWbnd1_def, dualSOCPCyVbnd1_def, dualSOCPCySum_def, dualSOCPCyMean_def,
    dualSOCPCyMome_def, dualSOCPCySine_def, dualSOCPCyCd_def, dualSOCPCyEpdel_def,
    dualSOCPCyCosup_def]
  simp only [hzC, hyC, hzP, hyMean, hyMome, hySL, hySU, hyC1, hyD1, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

private lemma sum_paperC_wbnd1_const {N T R : ℕ} (c : ℝ) (j : Fin (paperPrimalDim N T R)) :
    (∑ i : Fin N, paperC N T R (paperRemIdx N T R (.wbnd1 i)) j * c) =
      (if j.1 = 0 then (N : ℝ) * c else if 1 ≤ j.1 ∧ j.1 ≤ N then -c else 0) := by
  simp_rw [paperC_paperRemIdx_wbnd1]
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · by_cases hjN : j.1 ≤ N
    · have hc : 1 ≤ j.1 ∧ j.1 ≤ N := ⟨Nat.pos_of_ne_zero hj0, hjN⟩
      rw [ite_eq_right hj0, ite_eq_left hc]
      let i0 : Fin N := ⟨j.1 - 1, by omega⟩
      rw [Finset.sum_eq_single i0 (fun i _ hi ↦ by
          have hne : i.1 + 1 ≠ j.1 := fun h ↦ hi (Fin.ext (by dsimp [i0]; omega))
          simp [hne]) (fun h ↦ absurd (Finset.mem_univ i0) h)]
      simp [i0, hj0, show j.1 - 1 + 1 = j.1 by omega]
    · have hc : ¬ (1 ≤ j.1 ∧ j.1 ≤ N) := by omega
      simp only [hj0, ↓reduceIte, hc]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]

private lemma sum_paperC_vbnd1_const {N T R : ℕ} (c : ℝ) (j : Fin (paperPrimalDim N T R)) :
    (∑ i : Fin N, paperC N T R (paperRemIdx N T R (.vbnd1 i)) j * c) =
      (if j.1 = 0 then (N : ℝ) * c else if N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N then -c else 0) := by
  simp_rw [paperC_paperRemIdx_vbnd1]
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · by_cases hj2N : N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N
    · rw [ite_eq_right hj0, ite_eq_left hj2N]
      let i0 : Fin N := ⟨j.1 - N - 1, by omega⟩
      rw [Finset.sum_eq_single i0 (fun i _ hi ↦ by
          have hne : N + (i.1 + 1) ≠ j.1 := fun h ↦ hi (Fin.ext (by dsimp [i0]; omega))
          simp [hne]) (fun h ↦ absurd (Finset.mem_univ i0) h)]
      simp [i0, hj0, show N + (j.1 - N - 1 + 1) = j.1 by omega]
    · simp only [hj0, ↓reduceIte, hj2N]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show N + (i.1 + 1) ≠ j.1 by omega]

private lemma sum_paperC_single_const {N T R n : ℕ}
    {f : Fin n → Fin (paperPrimalDim N T R) → ℝ}
    {base : ℕ} (hf : ∀ i j, f i j = if base + (i.1 + 1) = j.1 then (1 : ℝ) else 0)
    (c : ℝ) (j : Fin (paperPrimalDim N T R)) :
    (∑ i : Fin n, f i j * c) =
      if base + 1 ≤ j.1 ∧ j.1 ≤ base + n then c else 0 := by
  simp_rw [hf]
  by_cases hc : base + 1 ≤ j.1 ∧ j.1 ≤ base + n
  · rw [ite_eq_left hc]
    let i0 : Fin n := ⟨j.1 - base - 1, by omega⟩
    rw [Finset.sum_eq_single i0 (fun i _ hi ↦ by
        have hne : base + (i.1 + 1) ≠ j.1 := fun h ↦ hi (Fin.ext (by dsimp [i0]; omega))
        simp [hne]) (fun h ↦ absurd (Finset.mem_univ i0) h)]
    simp [i0, show base + (j.1 - base - 1 + 1) = j.1 by omega]
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show base + (i.1 + 1) ≠ j.1 by omega]

private lemma dualWitnessQuarter_subtotal {N T R : ℕ} (hN : 0 < N)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPSubtotal N T R (dualWitnessQuarter N T R) j = if j.1 = 0 then 1 else 0 := by
  rw [dualSOCPSubtotal_of_sparse (P := dualWitnessQuarter N T R)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp only [dualWitnessQuarter_def, mul_zero, Finset.sum_const_zero, add_zero]
  rw [sum_paperC_wbnd1_const, sum_paperC_vbnd1_const, Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, mul_zero, add_zero,
    paperC_paperRemIdx_sum, one_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hj0 : j.1 = 0
  · simp [hj0]; field_simp [hNne]; norm_num
  · rw [ite_eq_right hj0, ite_eq_right hj0, ite_eq_right hj0]
    by_cases hjN : j.1 ≤ N
    · rw [ite_eq_left (⟨Nat.pos_of_ne_zero hj0, hjN⟩ : 1 ≤ j.1 ∧ j.1 ≤ N),
        ite_eq_right (by omega : ¬(N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N)),
        ite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ 2 * N)]
      ring
    · by_cases hj2N : j.1 ≤ 2 * N
      · rw [ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ N)),
          ite_eq_left (⟨by omega, hj2N⟩ : N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N),
          ite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ 2 * N)]
        ring
      · rw [ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ N)),
          ite_eq_right (by omega : ¬(N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N)),
          ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ 2 * N))]
        ring

/-- `dualWitnessQuarter N T R` is feasible for `IsDualSOCPFeasible` whenever `0 < N`. -/
theorem isDualSOCPFeasible_dualWitnessQuarter {N T R : ℕ} (hN : 0 < N) :
    IsDualSOCPFeasible N T R (dualWitnessQuarter N T R) := by
  rw [isDualSOCPFeasible_def]
  simp only [dualSOCPYeObnd_def, dualSOCPYeWbnd2_def, dualSOCPYeVbnd2_def, dualSOCPYeCkbnd2_def,
    dualSOCPYeDkbnd2_def, dualSOCPYeEp2_def, dualSOCPYeDel2_def, dualWitnessQuarter_subtotal hN]
  refine ⟨by norm_num, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ ⟨le_rfl, by simp [dualWitnessQuarter_def]⟩,
    ⟨le_rfl, by simp [dualWitnessQuarter_def]⟩,
    fun _ ↦ ⟨by simp [dualWitnessQuarter_def], by simp [dualWitnessQuarter_def]⟩,
    fun i ↦ by fin_cases i <;> simp [dualWitnessQuarter_def], le_rfl, le_rfl,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩, le_rfl⟩

/-- Objective value of `dualWitnessQuarter N T R` equals `1 / 4` whenever `0 < N`. -/
theorem dualSOCPObj_dualWitnessQuarter {N T R : ℕ} (hN : 0 < N) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ (dualWitnessQuarter N T R) = 1 / 4 := by
  have hsub := fun j ↦ dualWitnessQuarter_subtotal (T := T) (R := R) hN j
  have hye0 : dualSOCPYeObnd N T R (dualWitnessQuarter N T R) = 0 := by
    rw [dualSOCPYeObnd_def, hsub]; norm_num
  have hyec (k : Fin T) : dualSOCPYeCkbnd2 N T R (dualWitnessQuarter N T R) k = 0 := by
    rw [dualSOCPYeCkbnd2_def, hsub]; simp
  have hyed (k : Fin T) : dualSOCPYeDkbnd2 N T R (dualWitnessQuarter N T R) k = 0 := by
    rw [dualSOCPYeDkbnd2_def, hsub]; simp
  have hyee (m : Fin R) : dualSOCPYeEp2 N T R (dualWitnessQuarter N T R) m = 0 := by
    rw [dualSOCPYeEp2_def, hsub]; simp
  have hyedel (m : Fin R) : dualSOCPYeDel2 N T R (dualWitnessQuarter N T R) m = 0 := by
    rw [dualSOCPYeDel2_def, hsub]; simp
  rw [dualSOCPObj_def, dualSOCPBTzCoscone_def, dualSOCPDyCoscone_def, dualSOCPDyPar_def,
    dualSOCPDyObnd_def, dualSOCPDySum_def, dualSOCPDyMean_def, dualSOCPDyMome_def,
    dualSOCPDyCd_def, dualSOCPDyEpdel_def, dualSOCPDyCosup_def, hye0]
  simp only [hyec, hyed, hyee, hyedel, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [dualWitnessQuarter_def, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one,
    one_ne_zero, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNne]; ring

/-- Whenever `0 < N`, `1 ≤ R ≤ T`, and a primal-feasible point exists, `1 / 4 ≤ dualSOCPOpt`. -/
theorem quarter_le_dualSOCPOpt_of_primalFeasible {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R)
    (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hne : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p) :
    (1 / 4 : ℝ) ≤ dualSOCPOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ := by
  rw [← dualSOCPObj_dualWitnessQuarter (T := T) (R := R) hN h₁ h₂ p₁ p₂ q₁ q₂]
  exact dualSOCPObj_le_dualSOCPOpt_of_primalFeasible hN hR hRT hne
    (isDualSOCPFeasible_dualWitnessQuarter hN)

private lemma dualWitnessStrict_subtotal {N T R : ℕ} (j : Fin (paperPrimalDim N T R)) :
    dualSOCPSubtotal N T R (dualWitnessStrict N T R) j =
      if j.1 = 0 then 2 * (N : ℝ) else if 2 * N < j.1 then 1 else 0 := by
  rw [dualSOCPSubtotal_of_sparse (P := dualWitnessStrict N T R) rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp only [dualWitnessStrict_def, mul_zero, add_zero]
  rw [sum_paperC_wbnd1_const, sum_paperC_vbnd1_const, Fin.sum_univ_two,
    sum_paperC_single_const (paperC_paperRemIdx_ckbnd1 N T R),
    sum_paperC_single_const (paperC_paperRemIdx_dkbnd1 N T R),
    sum_paperC_single_const (paperC_paperRemIdx_ep1 N T R),
    sum_paperC_single_const (paperC_paperRemIdx_del1 N T R)]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, mul_zero, add_zero,
    paperC_paperRemIdx_sum, one_mul]
  have hjlt : j.1 < 2 * N + 2 * T + 2 * R + 1 := by
    rw [← paperPrimalDim_def N T R]; exact j.isLt
  by_cases hj0 : j.1 = 0
  · simp [hj0]; ring
  · simp only [hj0, ↓reduceIte]
    by_cases hj2N : j.1 ≤ 2 * N
    · rw [ite_eq_right (by omega : ¬(2 * N < j.1)),
        ite_eq_right (by omega : ¬(2 * N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T)),
        ite_eq_right (by omega : ¬(2 * N + T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T + T)),
        ite_eq_right (by omega : ¬(2 * N + 2 * T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R)),
        ite_eq_right (by omega : ¬(2 * N + 2 * T + R + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R + R))]
      by_cases hjN : j.1 ≤ N
      · rw [ite_eq_left (⟨Nat.pos_of_ne_zero hj0, hjN⟩ : 1 ≤ j.1 ∧ j.1 ≤ N),
          ite_eq_right (by omega : ¬(N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N)),
          ite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ 2 * N)]
        ring
      · rw [ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ N)),
          ite_eq_left (⟨by omega, hj2N⟩ : N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N),
          ite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ 2 * N)]
        ring
    · rw [ite_eq_left (by omega : 2 * N < j.1),
        ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ N)),
        ite_eq_right (by omega : ¬(N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N)),
        ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ 2 * N))]
      by_cases c1 : j.1 ≤ 2 * N + T
      · rw [ite_eq_left (by omega : 2 * N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T),
          ite_eq_right (by omega : ¬(2 * N + T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T + T)),
          ite_eq_right (by omega : ¬(2 * N + 2 * T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R)),
          ite_eq_right (by omega : ¬(2 * N + 2 * T + R + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R + R))]
        ring
      · by_cases c2 : j.1 ≤ 2 * N + 2 * T
        · rw [ite_eq_right (by omega : ¬(2 * N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T)),
            ite_eq_left (by omega : 2 * N + T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T + T),
            ite_eq_right (by omega : ¬(2 * N + 2 * T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R)),
            ite_eq_right
              (by omega : ¬(2 * N + 2 * T + R + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R + R))]
          ring
        · by_cases c3 : j.1 ≤ 2 * N + 2 * T + R
          · rw [ite_eq_right (by omega : ¬(2 * N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T)),
              ite_eq_right (by omega : ¬(2 * N + T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T + T)),
              ite_eq_left (by omega : 2 * N + 2 * T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R),
              ite_eq_right
                (by omega : ¬(2 * N + 2 * T + R + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R + R))]
            ring
          · rw [ite_eq_right (by omega : ¬(2 * N + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T)),
              ite_eq_right (by omega : ¬(2 * N + T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + T + T)),
              ite_eq_right (by omega : ¬(2 * N + 2 * T + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R)),
              ite_eq_left
                (by omega : 2 * N + 2 * T + R + 1 ≤ j.1 ∧ j.1 ≤ 2 * N + 2 * T + R + R)]
            ring

/-- `dualWitnessStrict N T R` is feasible for `IsDualSOCPFeasible` whenever `0 < N`. -/
theorem isDualSOCPFeasible_dualWitnessStrict {N T R : ℕ} (hN : 0 < N) :
    IsDualSOCPFeasible N T R (dualWitnessStrict N T R) := by
  rw [isDualSOCPFeasible_def]
  simp only [dualSOCPYeObnd_def, dualSOCPYeWbnd2_def, dualSOCPYeVbnd2_def, dualSOCPYeCkbnd2_def,
    dualSOCPYeDkbnd2_def, dualSOCPYeEp2_def, dualSOCPYeDel2_def, dualWitnessStrict_subtotal]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨by norm_num; linarith, fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun m ↦ ?_, fun m ↦ ?_, fun _ ↦ ⟨le_rfl, by simp [dualWitnessStrict_def]⟩,
    ⟨le_rfl, by simp [dualWitnessStrict_def]⟩, fun _ ↦ ⟨zero_le_one, zero_le_one⟩,
    fun i ↦ ?_, le_rfl, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨zero_le_one, zero_le_one⟩,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨zero_le_one, zero_le_one⟩, le_rfl⟩
  · simp [show ¬(2 * N < j.1 + 1) by omega]
  · simp [show ¬(2 * N < N + (j.1 + 1)) by omega]
  · simp [show 2 * N < 2 * N + (k.1 + 1) by omega]
  · simp [show 2 * N < 2 * N + T + (k.1 + 1) by omega]
  · simp [show 2 * N < 2 * N + 2 * T + (m.1 + 1) by omega]
  · simp [show 2 * N < 2 * N + 2 * T + R + (m.1 + 1) by omega]
  · fin_cases i <;> simp [dualWitnessStrict_def]

/-- Exact values of the strictly positive eliminated multipliers on `dualWitnessStrict`. -/
theorem dualWitnessStrict_elim_values {N T R : ℕ} :
    dualSOCPYeObnd N T R (dualWitnessStrict N T R) = 2 * (N : ℝ) - 1 ∧
      (∀ k : Fin T, dualSOCPYeCkbnd2 N T R (dualWitnessStrict N T R) k = 1) ∧
      (∀ k : Fin T, dualSOCPYeDkbnd2 N T R (dualWitnessStrict N T R) k = 1) ∧
      (∀ m : Fin R, dualSOCPYeEp2 N T R (dualWitnessStrict N T R) m = 1) ∧
      (∀ m : Fin R, dualSOCPYeDel2 N T R (dualWitnessStrict N T R) m = 1) := by
  simp only [dualSOCPYeObnd_def, dualSOCPYeCkbnd2_def, dualSOCPYeDkbnd2_def, dualSOCPYeEp2_def,
    dualSOCPYeDel2_def, dualWitnessStrict_subtotal]
  refine ⟨by norm_num, fun k ↦ ?_, fun k ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · simp [show 2 * N < 2 * N + (k.1 + 1) by omega]
  · simp [show 2 * N < 2 * N + T + (k.1 + 1) by omega]
  · simp [show 2 * N < 2 * N + 2 * T + (m.1 + 1) by omega]
  · simp [show 2 * N < 2 * N + 2 * T + R + (m.1 + 1) by omega]

/-! ### Table 5 `N`-Scaled `cosup` Dual Interface and Equivalences -/

/-- Rescale `yCosup` by `(N : ℝ)` to translate a Table 5 `N`-scaled `cosup` dual point into an
unscaled `DualSOCPTable8` dual point. -/
noncomputable def scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R) : DualSOCPPoint N T R :=
  { P with yCosup := (N : ℝ) * P.yCosup }

/-- Definitional expansion of `scaleCosupDual`. -/
theorem scaleCosupDual_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    scaleCosupDual N T R P = { P with yCosup := (N : ℝ) * P.yCosup } := by rfl

/-- Table 5 `N`-scaled `[0, E]` vector `(N * c_cosup)[j] * y_cosup`. -/
noncomputable def dualSOCPCyCosupScaled (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ((N : ℝ) * paperC N T R (paperRemIdx N T R .cosup) j) * P.yCosup

/-- Definitional expansion of `dualSOCPCyCosupScaled`. -/
theorem dualSOCPCyCosupScaled_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyCosupScaled N T R P j =
      ((N : ℝ) * paperC N T R (paperRemIdx N T R .cosup) j) * P.yCosup := by rfl

/-- Table 5 `N`-scaled `[0, E]` subtotal vector. -/
noncomputable def dualSOCPSubtotalScaled (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  dualSOCPATzCoscone N T R P j + dualSOCPCyCoscone N T R P j +
    dualSOCPATzPar N T R P j + dualSOCPCyWbnd1 N T R P j +
    dualSOCPCyVbnd1 N T R P j + dualSOCPCySum N T R P j +
    dualSOCPCyMean N T R P j + dualSOCPCyMome N T R P j +
    dualSOCPCySine N T R P j + dualSOCPCyCd N T R P j +
    dualSOCPCyEpdel N T R P j + dualSOCPCyCosupScaled N T R P j

/-- Definitional expansion of `dualSOCPSubtotalScaled`. -/
theorem dualSOCPSubtotalScaled_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPSubtotalScaled N T R P j =
      dualSOCPATzCoscone N T R P j + dualSOCPCyCoscone N T R P j +
        dualSOCPATzPar N T R P j + dualSOCPCyWbnd1 N T R P j +
        dualSOCPCyVbnd1 N T R P j + dualSOCPCySum N T R P j +
        dualSOCPCyMean N T R P j + dualSOCPCyMome N T R P j +
        dualSOCPCySine N T R P j + dualSOCPCyCd N T R P j +
        dualSOCPCyEpdel N T R P j + dualSOCPCyCosupScaled N T R P j := by rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_obnd = subtotalScaled[0] - 1`. -/
noncomputable def dualSOCPYeObndScaled (N T R : ℕ) (P : DualSOCPPoint N T R) : ℝ :=
  dualSOCPSubtotalScaled N T R P ⟨0, by rw [paperPrimalDim_def]; omega⟩ - 1

/-- Definitional expansion of `dualSOCPYeObndScaled`. -/
theorem dualSOCPYeObndScaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPYeObndScaled N T R P =
      dualSOCPSubtotalScaled N T R P ⟨0, by rw [paperPrimalDim_def]; omega⟩ - 1 := by rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_wbnd_2[j] = -subtotalScaled[j + 1]`. -/
noncomputable def dualSOCPYeWbnd2Scaled (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) : ℝ :=
  -dualSOCPSubtotalScaled N T R P ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeWbnd2Scaled`. -/
theorem dualSOCPYeWbnd2Scaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) :
    dualSOCPYeWbnd2Scaled N T R P j =
      -dualSOCPSubtotalScaled N T R P ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_vbnd_2[j] = -subtotalScaled[N + j + 1]`. -/
noncomputable def dualSOCPYeVbnd2Scaled (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) : ℝ :=
  -dualSOCPSubtotalScaled N T R P ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeVbnd2Scaled`. -/
theorem dualSOCPYeVbnd2Scaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) :
    dualSOCPYeVbnd2Scaled N T R P j =
      -dualSOCPSubtotalScaled N T R P ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_ckbnd_2[k] = subtotalScaled[2N + k + 1]`. -/
noncomputable def dualSOCPYeCkbnd2Scaled (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) : ℝ :=
  dualSOCPSubtotalScaled N T R P ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeCkbnd2Scaled`. -/
theorem dualSOCPYeCkbnd2Scaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) :
    dualSOCPYeCkbnd2Scaled N T R P k =
      dualSOCPSubtotalScaled N T R P ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by
  rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_dkbnd_2[k] = subtotalScaled[2N + T + k + 1]`. -/
noncomputable def dualSOCPYeDkbnd2Scaled (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) : ℝ :=
  dualSOCPSubtotalScaled N T R P ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeDkbnd2Scaled`. -/
theorem dualSOCPYeDkbnd2Scaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) :
    dualSOCPYeDkbnd2Scaled N T R P k =
      dualSOCPSubtotalScaled N T R P ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ :=
  by rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_ep_2[m] = subtotalScaled[2N + 2T + m + 1]`. -/
noncomputable def dualSOCPYeEp2Scaled (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) : ℝ :=
  dualSOCPSubtotalScaled N T R P ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeEp2Scaled`. -/
theorem dualSOCPYeEp2Scaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) :
    dualSOCPYeEp2Scaled N T R P m =
      dualSOCPSubtotalScaled N T R P ⟨2 * N + 2 * T + (m.1 +
        1), by rw [paperPrimalDim_def]; omega⟩ :=
  by rfl

/-- Table 5 `N`-scaled eliminated multiplier `ye_del_2[m] = subtotalScaled[2N + 2T + R + m + 1]`. -/
noncomputable def dualSOCPYeDel2Scaled (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) : ℝ :=
  dualSOCPSubtotalScaled N T R P ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeDel2Scaled`. -/
theorem dualSOCPYeDel2Scaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) :
    dualSOCPYeDel2Scaled N T R P m =
      dualSOCPSubtotalScaled N T R P
        ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Table 5 `N`-scaled objective term `dy_cosup = (N / 2) * (p₂^2 + max q₁^2 q₂^2) * y_cosup`. -/
noncomputable def dualSOCPDyCosupScaled (N _T _R : ℕ) (p₂ q₁ q₂ : ℝ)
    (P : DualSOCPPoint N _T _R) : ℝ :=
  (((N : ℝ) / 2) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2))) * P.yCosup

/-- Definitional expansion of `dualSOCPDyCosupScaled`. -/
theorem dualSOCPDyCosupScaled_def (N T R : ℕ) (p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPDyCosupScaled N T R p₂ q₁ q₂ P =
      (((N : ℝ) / 2) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2))) * P.yCosup := by rfl

/-- Table 5 `N`-scaled dual SOCP objective (`-` sum of all 10 objective terms). -/
noncomputable def dualSOCPObjScaled (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (P : DualSOCPPoint N T R) : ℝ :=
  -(dualSOCPBTzCoscone N T R P + dualSOCPDyCoscone N T R P + dualSOCPDyPar N T R P +
    dualSOCPYeObndScaled N T R P + dualSOCPDySum N T R P + dualSOCPDyMean N T R h₁ P +
    dualSOCPDyMome N T R h₂ P + dualSOCPDyCd N T R p₁ p₂ q₁ q₂ P +
    dualSOCPDyEpdel N T R P + dualSOCPDyCosupScaled N T R p₂ q₁ q₂ P)

/-- Definitional expansion of `dualSOCPObjScaled`. -/
theorem dualSOCPObjScaled_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P =
      -(dualSOCPBTzCoscone N T R P + dualSOCPDyCoscone N T R P + dualSOCPDyPar N T R P +
        dualSOCPYeObndScaled N T R P + dualSOCPDySum N T R P + dualSOCPDyMean N T R h₁ P +
        dualSOCPDyMome N T R h₂ P + dualSOCPDyCd N T R p₁ p₂ q₁ q₂ P +
        dualSOCPDyEpdel N T R P + dualSOCPDyCosupScaled N T R p₂ q₁ q₂ P) := by rfl

/-- Table 5 `N`-scaled dual feasibility predicate. -/
def IsDualSOCPFeasibleScaled (N T R : ℕ) (P : DualSOCPPoint N T R) : Prop :=
  0 ≤ dualSOCPYeObndScaled N T R P ∧
    (∀ j : Fin N, 0 ≤ dualSOCPYeWbnd2Scaled N T R P j) ∧
    (∀ j : Fin N, 0 ≤ dualSOCPYeVbnd2Scaled N T R P j) ∧
    (∀ k : Fin T, 0 ≤ dualSOCPYeCkbnd2Scaled N T R P k) ∧
    (∀ k : Fin T, 0 ≤ dualSOCPYeDkbnd2Scaled N T R P k) ∧
    (∀ m : Fin R, 0 ≤ dualSOCPYeEp2Scaled N T R P m) ∧
    (∀ m : Fin R, 0 ≤ dualSOCPYeDel2Scaled N T R P m) ∧
    (∀ m : Fin (2 * R), 0 ≤ P.yCoscone (m.1 + 1) ∧
      ∑ i : Fin 3, (P.zCoscone (m.1 + 1) i) ^ 2 ≤ (P.yCoscone (m.1 + 1)) ^ 2) ∧
    (0 ≤ P.yPar ∧ ∑ k : Fin (2 * T), (P.zPar (k.1 + 1)) ^ 2 ≤ P.yPar ^ 2) ∧
    (∀ j : Fin N, 0 ≤ P.yWbnd1 (j.1 + 1) ∧ 0 ≤ P.yVbnd1 (j.1 + 1)) ∧
    (∀ i : Fin 2, 0 ≤ P.ySum i) ∧ 0 ≤ P.yMean ∧ 0 ≤ P.yMome ∧
    (∀ m : Fin (2 * R), 0 ≤ P.ySinLower (m.1 + 1) ∧ 0 ≤ P.ySinUpper (m.1 + 1)) ∧
    (∀ k : Fin T, 0 ≤ P.yCkbnd1 (k.1 + 1) ∧ 0 ≤ P.yDkbnd1 (k.1 + 1)) ∧
    (∀ i : Fin 2, 0 ≤ P.yC1bnd i ∧ 0 ≤ P.yD1bnd i) ∧
    (∀ m : Fin R, 0 ≤ P.yEp1 (m.1 + 1) ∧ 0 ≤ P.yDel1 (m.1 + 1)) ∧
    0 ≤ P.yCosup

/-- Definitional expansion of `IsDualSOCPFeasibleScaled`. -/
theorem isDualSOCPFeasibleScaled_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    IsDualSOCPFeasibleScaled N T R P ↔
      0 ≤ dualSOCPYeObndScaled N T R P ∧
        (∀ j : Fin N, 0 ≤ dualSOCPYeWbnd2Scaled N T R P j) ∧
        (∀ j : Fin N, 0 ≤ dualSOCPYeVbnd2Scaled N T R P j) ∧
        (∀ k : Fin T, 0 ≤ dualSOCPYeCkbnd2Scaled N T R P k) ∧
        (∀ k : Fin T, 0 ≤ dualSOCPYeDkbnd2Scaled N T R P k) ∧
        (∀ m : Fin R, 0 ≤ dualSOCPYeEp2Scaled N T R P m) ∧
        (∀ m : Fin R, 0 ≤ dualSOCPYeDel2Scaled N T R P m) ∧
        (∀ m : Fin (2 * R), 0 ≤ P.yCoscone (m.1 + 1) ∧
          ∑ i : Fin 3, (P.zCoscone (m.1 + 1) i) ^ 2 ≤ (P.yCoscone (m.1 + 1)) ^ 2) ∧
        (0 ≤ P.yPar ∧ ∑ k : Fin (2 * T), (P.zPar (k.1 + 1)) ^ 2 ≤ P.yPar ^ 2) ∧
        (∀ j : Fin N, 0 ≤ P.yWbnd1 (j.1 + 1) ∧ 0 ≤ P.yVbnd1 (j.1 + 1)) ∧
        (∀ i : Fin 2, 0 ≤ P.ySum i) ∧ 0 ≤ P.yMean ∧ 0 ≤ P.yMome ∧
        (∀ m : Fin (2 * R), 0 ≤ P.ySinLower (m.1 + 1) ∧ 0 ≤ P.ySinUpper (m.1 + 1)) ∧
        (∀ k : Fin T, 0 ≤ P.yCkbnd1 (k.1 + 1) ∧ 0 ≤ P.yDkbnd1 (k.1 + 1)) ∧
        (∀ i : Fin 2, 0 ≤ P.yC1bnd i ∧ 0 ≤ P.yD1bnd i) ∧
        (∀ m : Fin R, 0 ≤ P.yEp1 (m.1 + 1) ∧ 0 ≤ P.yDel1 (m.1 + 1)) ∧
        0 ≤ P.yCosup := by rfl

/-- Optimal value of the Table 5 `N`-scaled dual SOCP. -/
noncomputable def dualSOCPOptScaled (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ P : DualSOCPPoint N T R,
    IsDualSOCPFeasibleScaled N T R P ∧ dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P = v}

/-- Definitional expansion of `dualSOCPOptScaled`. -/
theorem dualSOCPOptScaled_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    dualSOCPOptScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ =
      sSup {v : ℝ | ∃ P : DualSOCPPoint N T R,
        IsDualSOCPFeasibleScaled N T R P ∧ dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P = v} :=
  by rfl

private lemma dualSOCPCyCosup_scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyCosup N T R (scaleCosupDual N T R P) j = dualSOCPCyCosupScaled N T R P j := by
  rw [dualSOCPCyCosup_def, dualSOCPCyCosupScaled_def, scaleCosupDual_def]; ring

private lemma dualSOCPSubtotalScaled_eq_unscaled_of (N T R : ℕ) (P : DualSOCPPoint N T R)
    {j : Fin (paperPrimalDim N T R)} (hj : j.1 = 0 ∨ 2 * N < j.1) :
    dualSOCPSubtotalScaled N T R P j = dualSOCPSubtotal N T R P j := by
  have hcos : paperC N T R (paperRemIdx N T R .cosup) j = 0 := by
    rw [paperC_paperRemIdx_cosup]
    rcases hj with h0 | hgt
    · simp [h0]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [dualSOCPSubtotalScaled_def, dualSOCPSubtotal_def, dualSOCPCyCosupScaled_def,
    dualSOCPCyCosup_def, hcos]
  ring

/-- `dualSOCPSubtotalScaled P` equals `dualSOCPSubtotal (scaleCosupDual P)` everywhere. -/
theorem dualSOCPSubtotalScaled_eq (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPSubtotalScaled N T R P j = dualSOCPSubtotal N T R (scaleCosupDual N T R P) j := by
  rw [dualSOCPSubtotalScaled_def, dualSOCPSubtotal_def,
    dualSOCPATzCoscone_def, dualSOCPATzCoscone_def, dualSOCPCyCoscone_def, dualSOCPCyCoscone_def,
    dualSOCPATzPar_def, dualSOCPATzPar_def, dualSOCPCyWbnd1_def, dualSOCPCyWbnd1_def,
    dualSOCPCyVbnd1_def, dualSOCPCyVbnd1_def, dualSOCPCySum_def, dualSOCPCySum_def,
    dualSOCPCyMean_def, dualSOCPCyMean_def, dualSOCPCyMome_def, dualSOCPCyMome_def,
    dualSOCPCySine_def, dualSOCPCySine_def, dualSOCPCyCd_def, dualSOCPCyCd_def,
    dualSOCPCyEpdel_def, dualSOCPCyEpdel_def, dualSOCPCyCosup_scaleCosupDual]
  rfl

private lemma dualSOCPYeObnd_scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPYeObnd N T R (scaleCosupDual N T R P) = dualSOCPYeObndScaled N T R P := by
  rw [dualSOCPYeObnd_def, dualSOCPYeObndScaled_def, dualSOCPSubtotalScaled_eq]

private lemma dualSOCPYeCkbnd2_scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R)
    (k : Fin T) :
    dualSOCPYeCkbnd2 N T R (scaleCosupDual N T R P) k = dualSOCPYeCkbnd2 N T R P k := by
  rw [dualSOCPYeCkbnd2_def, dualSOCPYeCkbnd2_def, ← dualSOCPSubtotalScaled_eq,
    dualSOCPSubtotalScaled_eq_unscaled_of N T R P (Or.inr (by dsimp; omega))]

private lemma dualSOCPYeDkbnd2_scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R)
    (k : Fin T) :
    dualSOCPYeDkbnd2 N T R (scaleCosupDual N T R P) k = dualSOCPYeDkbnd2 N T R P k := by
  rw [dualSOCPYeDkbnd2_def, dualSOCPYeDkbnd2_def, ← dualSOCPSubtotalScaled_eq,
    dualSOCPSubtotalScaled_eq_unscaled_of N T R P (Or.inr (by dsimp; omega))]

private lemma dualSOCPYeEp2_scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) :
    dualSOCPYeEp2 N T R (scaleCosupDual N T R P) m = dualSOCPYeEp2 N T R P m := by
  rw [dualSOCPYeEp2_def, dualSOCPYeEp2_def, ← dualSOCPSubtotalScaled_eq,
    dualSOCPSubtotalScaled_eq_unscaled_of N T R P (Or.inr (by dsimp; omega))]

private lemma dualSOCPYeDel2_scaleCosupDual (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) :
    dualSOCPYeDel2 N T R (scaleCosupDual N T R P) m = dualSOCPYeDel2 N T R P m := by
  rw [dualSOCPYeDel2_def, dualSOCPYeDel2_def, ← dualSOCPSubtotalScaled_eq,
    dualSOCPSubtotalScaled_eq_unscaled_of N T R P (Or.inr (by dsimp; omega))]

/-- Exact objective equivalence between `dualSOCPObjScaled P` and
`dualSOCPObj (scaleCosupDual P)`. -/
theorem dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (P : DualSOCPPoint N T R) :
    dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P =
      dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ (scaleCosupDual N T R P) := by
  rw [dualSOCPObjScaled_def, dualSOCPObj_def,
    dualSOCPBTzCoscone_def, dualSOCPBTzCoscone_def,
    dualSOCPDyCoscone_def, dualSOCPDyCoscone_def,
    dualSOCPDyPar_def, dualSOCPDyPar_def,
    dualSOCPDyObnd_def, dualSOCPYeObnd_scaleCosupDual,
    dualSOCPDySum_def, dualSOCPDySum_def,
    dualSOCPDyMean_def, dualSOCPDyMean_def,
    dualSOCPDyMome_def, dualSOCPDyMome_def,
    dualSOCPDyCd_def, dualSOCPDyCd_def,
    dualSOCPDyEpdel_def, dualSOCPDyEpdel_def,
    dualSOCPDyCosupScaled_def, dualSOCPDyCosup_def]
  simp_rw [dualSOCPYeCkbnd2_scaleCosupDual, dualSOCPYeDkbnd2_scaleCosupDual,
    dualSOCPYeEp2_scaleCosupDual, dualSOCPYeDel2_scaleCosupDual]
  rw [scaleCosupDual_def]
  dsimp only
  ring

/-- Exact feasibility equivalence `IsDualSOCPFeasibleScaled P ↔`
`IsDualSOCPFeasible (scaleCosupDual P)` for all `0 < N`. -/
theorem isDualSOCPFeasibleScaled_iff {N T R : ℕ} (hN : 0 < N) (P : DualSOCPPoint N T R) :
    IsDualSOCPFeasibleScaled N T R P ↔ IsDualSOCPFeasible N T R (scaleCosupDual N T R P) := by
  rw [isDualSOCPFeasibleScaled_def, isDualSOCPFeasible_def]
  simp only [dualSOCPYeObnd_def, dualSOCPYeObndScaled_def,
    dualSOCPYeWbnd2_def, dualSOCPYeWbnd2Scaled_def,
    dualSOCPYeVbnd2_def, dualSOCPYeVbnd2Scaled_def,
    dualSOCPYeCkbnd2_def, dualSOCPYeCkbnd2Scaled_def,
    dualSOCPYeDkbnd2_def, dualSOCPYeDkbnd2Scaled_def,
    dualSOCPYeEp2_def, dualSOCPYeEp2Scaled_def,
    dualSOCPYeDel2_def, dualSOCPYeDel2Scaled_def,
    dualSOCPSubtotalScaled_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [scaleCosupDual_def]
  dsimp only
  simp only [mul_nonneg_iff_of_pos_left hNpos]

/-- Exact optimal-value equality `dualSOCPOptScaled = dualSOCPOpt` for all `0 < N`. -/
theorem dualSOCPOptScaled_eq_dualSOCPOpt {N T R : ℕ} (hN : 0 < N) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    dualSOCPOptScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ = dualSOCPOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ := by
  rw [dualSOCPOptScaled_def, dualSOCPOpt_def]
  refine congrArg sSup (Set.ext fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨P, hP, rfl⟩
    exact ⟨scaleCosupDual N T R P, (isDualSOCPFeasibleScaled_iff hN P).mp hP,
      (dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual N T R h₁ h₂ p₁ p₂ q₁ q₂ P).symm⟩
  · rintro ⟨Q, hQ, rfl⟩
    let P : DualSOCPPoint N T R := { Q with yCosup := Q.yCosup / (N : ℝ) }
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hPQ : scaleCosupDual N T R P = Q := by
      ext <;> simp [scaleCosupDual_def, P, mul_div_cancel₀ Q.yCosup hNne]
    exact ⟨P, (isDualSOCPFeasibleScaled_iff hN P).mpr (hPQ.symm ▸ hQ),
      (dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual N T R h₁ h₂ p₁ p₂ q₁ q₂ P).trans
        (by rw [hPQ])⟩

/-- Weak duality for the `N`-scaled dual SOCP against primal feasible points `p`. -/
theorem dualSOCPObjScaled_le_omega_of_feasible {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R)
    (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ} {p : FullConvexPoint N T R}
    (hp : IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasibleScaled N T R P) :
    dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P ≤ p.omega := by
  rw [dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual]
  exact dualSOCPObj_le_omega_of_feasible hN hR hRT hp ((isDualSOCPFeasibleScaled_iff hN P).mp hP)

/-- Any `N`-scaled dual-feasible point `P` bounds `overlapSupNorm f` from below for any admissible
`f` in the box `[h₁, h₂] × [p₁, p₂] × [q₁, q₂]` with `0 ≤ h₁` and `0 ≤ p₁`. -/
theorem dualSOCPObjScaled_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hh₁0 : 0 ≤ h₁) (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) (hp₁0 : 0 ≤ p₁)
    (hp₁ : p₁ ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂) (hq₁ : q₁ ≤ sinCoeff1 f 1)
    (hq₂ : sinCoeff1 f 1 ≤ q₂) {P : DualSOCPPoint N T R}
    (hP : IsDualSOCPFeasibleScaled N T R P) :
    dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P ≤ overlapSupNorm f := by
  rw [dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual]
  exact dualSOCPObj_le_overlapSupNorm hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂
    ((isDualSOCPFeasibleScaled_iff hN P).mp hP)

/-- Optimal `N`-scaled dual bound on `overlapSupNorm f` for any admissible `f` in the box. -/
theorem dualSOCPOptScaled_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hh₁0 : 0 ≤ h₁) (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) (hp₁0 : 0 ≤ p₁)
    (hp₁ : p₁ ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂) (hq₁ : q₁ ≤ sinCoeff1 f 1)
    (hq₂ : sinCoeff1 f 1 ≤ q₂)
    (hneD : ∃ P : DualSOCPPoint N T R, IsDualSOCPFeasibleScaled N T R P) :
    dualSOCPOptScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ overlapSupNorm f := by
  rw [dualSOCPOptScaled_eq_dualSOCPOpt hN]
  obtain ⟨P, hP⟩ := hneD
  exact dualSOCPOpt_le_overlapSupNorm hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂
    ⟨scaleCosupDual N T R P, (isDualSOCPFeasibleScaled_iff hN P).mp hP⟩

/-! ### Appendix II.3 Solution Reuse Lemma ( / `\eqref{changeinobj}`) -/

/-- Exact unscaled shift formula for `dualSOCPObj` when `(h₁, h₂, p₁, p₂)` changes to
`(h₁', h₂', p₁', p₂')` with fixed `(q₁, q₂)` and dual point `P`. -/
theorem dualSOCPObj_sub_eq (N T R : ℕ) (h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ : ℝ)
    (P : DualSOCPPoint N T R) :
    dualSOCPObj N T R h₁' h₂' p₁' p₂' q₁ q₂ P - dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P =
      ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome) +
        (1 / 2 : ℝ) * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup +
        (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 := by
  simp only [dualSOCPObj_def, dualSOCPDyMean_def, dualSOCPDyMome_def, dualSOCPDyCd_def,
    dualSOCPDyCosup_def, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  ring

/-- Repaired Lemma 10 for unscaled `DualSOCPTable8`: reusing any dual-feasible
`P` bounds `dualSOCPOpt` at `(h₁', h₂', p₁', p₂')` from below when the target primal is feasible. -/
theorem dualSOCP_reuse_lower_bound {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    (h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ : ℝ)
    (hne' : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁' h₂' p₁' p₂' q₁ q₂ p)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasible N T R P) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P +
        ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome) +
        (1 / 2 : ℝ) * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup +
        (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 ≤
      dualSOCPOpt N T R h₁' h₂' p₁' p₂' q₁ q₂ := by
  have heq : dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P +
      ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome) +
      (1 / 2 : ℝ) * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup +
      (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 =
      dualSOCPObj N T R h₁' h₂' p₁' p₂' q₁ q₂ P := by
    linarith [dualSOCPObj_sub_eq N T R h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ P]
  rw [heq]
  exact dualSOCPObj_le_dualSOCPOpt_of_primalFeasible hN hR hRT hne' hP

/-- Exact verbatim `\eqref{changeinobj}` shift identity for the `N`-scaled Table 5 dual objective
`dualSOCPObjScaled`. -/
theorem dualSOCPObjScaled_sub_eq (N T R : ℕ) (h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ : ℝ)
    (P : DualSOCPPoint N T R) :
    dualSOCPObjScaled N T R h₁' h₂' p₁' p₂' q₁ q₂ P -
        dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P =
      ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome +
          2 * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup) +
        (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 := by
  rw [dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual,
    dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual, dualSOCPObj_sub_eq, scaleCosupDual_def]
  dsimp only
  ring

/-- Lemma 10 (, `minimum_overlap_7.tex:1193-1201`) for the `N`-scaled Table 5
dual formulation: reusing any feasible `P` bounds `dualSOCPOptScaled` at `(h₁', h₂', p₁', p₂')`
from below whenever the target primal convex program is feasible. -/
theorem dualSOCPScaled_reuse_lower_bound {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    (h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ : ℝ)
    (hne' : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁' h₂' p₁' p₂' q₁ q₂ p)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasibleScaled N T R P) :
    dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P +
        ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome +
          2 * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup) +
        (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 ≤
      dualSOCPOptScaled N T R h₁' h₂' p₁' p₂' q₁ q₂ := by
  have heq : dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P +
      ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome +
        2 * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup) +
      (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 =
      dualSOCPObjScaled N T R h₁' h₂' p₁' p₂' q₁ q₂ P := by
    linarith [dualSOCPObjScaled_sub_eq N T R h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ P]
  rw [heq, dualSOCPOptScaled_eq_dualSOCPOpt hN, dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual]
  exact dualSOCPObj_le_dualSOCPOpt_of_primalFeasible hN hR hRT hne'
    ((isDualSOCPFeasibleScaled_iff hN P).mp hP)

/-- General parametric density lower bound via unscaled dual reuse (`DualSOCPTable8`). -/
theorem overlapSupNorm_ge_of_dualReuse {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    (h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ : ℝ)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasible N T R P)
    {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hh₁0 : 0 ≤ h₁') (hh₁ : h₁' ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂')
    (hp₁0 : 0 ≤ p₁') (hp₁ : p₁' ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂')
    (hq₁ : q₁ ≤ sinCoeff1 f 1) (hq₂ : sinCoeff1 f 1 ≤ q₂) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P +
        ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome) +
        (1 / 2 : ℝ) * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup +
        (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 ≤
      overlapSupNorm f := by
  have hp' := isFullConvexFeasible_of_admissible hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂
  exact (dualSOCP_reuse_lower_bound hN hR hRT h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ ⟨_, hp'⟩ hP).trans
    (dualSOCPOpt_le_overlapSupNorm hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂ ⟨P, hP⟩)

/-- General parametric density lower bound via `N`-scaled Table 5 dual reuse. -/
theorem overlapSupNorm_ge_of_dualReuseScaled {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    (h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂ : ℝ)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasibleScaled N T R P)
    {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hh₁0 : 0 ≤ h₁') (hh₁ : h₁' ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂')
    (hp₁0 : 0 ≤ p₁') (hp₁ : p₁' ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂')
    (hq₁ : q₁ ≤ sinCoeff1 f 1) (hq₂ : sinCoeff1 f 1 ≤ q₂) :
    dualSOCPObjScaled N T R h₁ h₂ p₁ p₂ q₁ q₂ P +
        ((N : ℝ) / 4) * (2 * (h₁' - h₁) * P.yMean + (h₂ ^ 2 - h₂' ^ 2) * P.yMome +
          2 * (p₂ ^ 2 - p₂' ^ 2) * P.yCosup) +
        (p₁' - p₁) * P.yC1bnd 0 + (p₂ - p₂') * P.yC1bnd 1 ≤
      overlapSupNorm f := by
  have hp' := isFullConvexFeasible_of_admissible hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂
  exact (dualSOCPScaled_reuse_lower_bound hN hR hRT h₁ h₂ p₁ p₂ h₁' h₂' p₁' p₂' q₁ q₂
      ⟨_, hp'⟩ hP).trans
    (dualSOCPOptScaled_le_overlapSupNorm hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂ ⟨P, hP⟩)

private lemma meanOverlap_constHalfDensity :
    meanOverlap (overlapFunction constHalfDensity) = 0 :=
  meanOverlap_eq_zero_of_even fun x ↦ by
    rw [overlapFunction_constHalfDensity, overlapFunction_constHalfDensity, abs_neg]

private lemma cosCoeff1_constHalfDensity_one : cosCoeff1 constHalfDensity 1 = 0 := by
  rw [cosCoeff1_of_pos _ (by decide)]
  have hcongr : ∫ x in (-1 : ℝ)..1, Real.cos ((1 : ℕ) * Real.pi * x) * constHalfDensity x =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [constHalfDensity_def, Set.indicator_of_mem hx]
    simp only [Nat.cast_one, one_mul]; ring
  rw [hcongr, intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero, integral_cos]
  simp [Real.sin_neg]

private lemma sinCoeff1_constHalfDensity_one : sinCoeff1 constHalfDensity 1 = 0 := by
  rw [sinCoeff1_apply]
  have hcongr : ∫ x in (-1 : ℝ)..1, Real.sin ((1 : ℕ) * Real.pi * x) * constHalfDensity x =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [constHalfDensity_def, Set.indicator_of_mem hx]
    simp only [Nat.cast_one, one_mul]; ring
  rw [hcongr, intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero, integral_sin]
  simp

/-- Unconditional joint non-vacuity witness for `overlapSupNorm_ge_of_dualReuseScaled` at
`(N, T, R) = (4, 1, 1)`, `P = dualWitnessQuarter 4 1 1`, and `f = constHalfDensity`. -/
theorem dualReuseScaled_nonvacuity_constHalfDensity :
    IsDualSOCPFeasibleScaled 4 1 1 (dualWitnessQuarter 4 1 1) ∧
      IsAdmissibleDensity constHalfDensity ∧
      dualSOCPObjScaled 4 1 1 0 1 0 1 0 0 (dualWitnessQuarter 4 1 1) +
          ((4 : ℝ) / 4) * (2 * (0 - 0) * (dualWitnessQuarter 4 1 1).yMean +
            (1 ^ 2 - 0 ^ 2) * (dualWitnessQuarter 4 1 1).yMome +
            2 * (1 ^ 2 - 0 ^ 2) * (dualWitnessQuarter 4 1 1).yCosup) +
          (0 - 0) * (dualWitnessQuarter 4 1 1).yC1bnd 0 +
          (1 - 0) * (dualWitnessQuarter 4 1 1).yC1bnd 1 = 1 / 4 ∧
      (1 / 4 : ℝ) ≤ overlapSupNorm constHalfDensity := by
  have hP : IsDualSOCPFeasibleScaled 4 1 1 (dualWitnessQuarter 4 1 1) := by
    rw [isDualSOCPFeasibleScaled_iff (by decide)]
    have hsc : scaleCosupDual 4 1 1 (dualWitnessQuarter 4 1 1) = dualWitnessQuarter 4 1 1 := by
      ext <;> simp [scaleCosupDual_def, dualWitnessQuarter_def]
    rw [hsc]
    exact isDualSOCPFeasible_dualWitnessQuarter (by decide)
  have hbound := overlapSupNorm_ge_of_dualReuseScaled (N := 4) (T := 1) (R := 1)
    (by decide) (by decide) (by decide) 0 1 0 1 0 0 0 0 0 0 hP
    isAdmissibleDensity_constHalfDensity le_rfl meanOverlap_constHalfDensity.symm.le
    meanOverlap_constHalfDensity.le le_rfl cosCoeff1_constHalfDensity_one.symm.le
    cosCoeff1_constHalfDensity_one.le sinCoeff1_constHalfDensity_one.symm.le
    sinCoeff1_constHalfDensity_one.le
  have hobj : dualSOCPObjScaled 4 1 1 0 1 0 1 0 0 (dualWitnessQuarter 4 1 1) = 1 / 4 := by
    rw [dualSOCPObjScaled_eq_dualSOCPObj_scaleCosupDual]
    have hsc : scaleCosupDual 4 1 1 (dualWitnessQuarter 4 1 1) = dualWitnessQuarter 4 1 1 := by
      ext <;> simp [scaleCosupDual_def, dualWitnessQuarter_def]
    rw [hsc]
    exact dualSOCPObj_dualWitnessQuarter (by decide) 0 1 0 1 0 0
  have hval : dualSOCPObjScaled 4 1 1 0 1 0 1 0 0 (dualWitnessQuarter 4 1 1) +
      ((4 : ℝ) / 4) * (2 * (0 - 0) * (dualWitnessQuarter 4 1 1).yMean +
        (1 ^ 2 - 0 ^ 2) * (dualWitnessQuarter 4 1 1).yMome +
        2 * (1 ^ 2 - 0 ^ 2) * (dualWitnessQuarter 4 1 1).yCosup) +
      (0 - 0) * (dualWitnessQuarter 4 1 1).yC1bnd 0 +
      (1 - 0) * (dualWitnessQuarter 4 1 1).yC1bnd 1 = 1 / 4 := by
    rw [hobj, dualWitnessQuarter_def]
    dsimp only
    norm_num
  exact ⟨hP, isAdmissibleDensity_constHalfDensity, hval, hval ▸ hbound⟩

/-! ### Appendix II.3 Figure 2 ( / `\eqref{geineq}`) and `(25000, 7000, 10)` -/

/-- Repaired ellipse inequality `\eqref{geineq}` (`minimum_overlap_7.tex:1215-1217`, Figure 2
) centered at `(0.015, 0.385)` with `+(p - 0.385) * 0.35962`. -/
def oneEllipseCondition (h p : ℝ) : Prop :=
  (25000 / 4 : ℝ) * (2 * (h - 0.015) * 0.0000014902 + (0.015 ^ 2 - h ^ 2) * 0.00010235 +
      2 * (0.385 ^ 2 - p ^ 2) * 0.000038011) +
    (p - 0.385) * 0.35962 ≥ (0.379005 : ℝ) - 0.37905

/-- Definitional expansion of `oneEllipseCondition`. -/
theorem oneEllipseCondition_def (h p : ℝ) :
    oneEllipseCondition h p ↔
      (25000 / 4 : ℝ) * (2 * (h - 0.015) * 0.0000014902 + (0.015 ^ 2 - h ^ 2) * 0.00010235 +
          2 * (0.385 ^ 2 - p ^ 2) * 0.000038011) +
        (p - 0.385) * 0.35962 ≥ (0.379005 : ℝ) - 0.37905 := by rfl

/-- Any `(h, p)` inside `oneEllipseCondition` automatically satisfies `0 < h` and `0 < p`
(matching `Figure 2 ` inside `[0.006, 0.023] × [0.3685, 0.3885]`). -/
theorem oneEllipseCondition_pos {h p : ℝ} (hel : oneEllipseCondition h p) : 0 < h ∧ 0 < p := by
  rw [oneEllipseCondition_def] at hel
  have hp_quad : (25000 / 4 : ℝ) * (2 * (0.385 ^ 2 - p ^ 2) * 0.000038011) +
      (p - 0.385) * 0.35962 ≤ 0.000021 := by
    have hsq : 0 ≤ (p - (0.35962 / (2 * 0.4751375) : ℝ)) ^ 2 := sq_nonneg _
    linarith
  have hh_quad : (25000 / 4 : ℝ) * (2 * (h - 0.015) * 0.0000014902 +
      (0.015 ^ 2 - h ^ 2) * 0.00010235) ≤ 0.000001 := by
    have hsq : 0 ≤ (h - (0.0186275 / (2 * 0.6396875) : ℝ)) ^ 2 := sq_nonneg _
    linarith
  constructor
  · by_contra! hh0
    have hh_le : (25000 / 4 : ℝ) * (2 * (h - 0.015) * 0.0000014902 +
        (0.015 ^ 2 - h ^ 2) * 0.00010235) ≤ -0.00013 := by nlinarith
    linarith
  · by_contra! hp0
    have hp_le : (25000 / 4 : ℝ) * (2 * (0.385 ^ 2 - p ^ 2) * 0.000038011) +
        (p - 0.385) * 0.35962 ≤ -0.06 := by nlinarith
    linarith

/-- Explicit admissible density witness `1 / 2 + (77 / 200) cos(π t) - (9 / 800) t` on `[-1, 1]`
satisfying `meanOverlap = 0.015`, `cosCoeff1 · 1 = 0.385`, `sinCoeff1 · 1 ∈ [-0.02, 0.02]`, and
`oneEllipseCondition`. -/
noncomputable def oneEllipseDensity : ℝ → ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1)
    (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t)

/-- Definitional expansion of `oneEllipseDensity`. -/
theorem oneEllipseDensity_def :
    oneEllipseDensity = Set.indicator (Set.Icc (-1 : ℝ) 1)
      (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) := by rfl

private lemma integral_odd_Icc {φ : ℝ → ℝ} (hodd : ∀ x : ℝ, φ (-x) = -φ x) :
    ∫ x in (-1 : ℝ)..1, φ x = 0 := by
  have h := intervalIntegral.integral_comp_neg φ (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
  linarith

private lemma integral_cos_pi_mul_Icc : ∫ t in (-1 : ℝ)..1, Real.cos (Real.pi * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero, integral_cos]
  simp [Real.sin_neg]

private lemma integral_cos_pi_mul_sq_Icc :
    ∫ t in (-1 : ℝ)..1, Real.cos (Real.pi * t) ^ 2 = 1 := by
  have hcongr : ∫ t in (-1 : ℝ)..1, Real.cos (Real.pi * t) ^ 2 =
      ∫ t in (-1 : ℝ)..1, ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 * Real.pi) * t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (2 * Real.pi) * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]; ring
  have hc2 :
      IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Real.cos ((2 * Real.pi) * t)) volume (-1) 1 :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hc20 : ∫ t in (-1 : ℝ)..1, Real.cos ((2 * Real.pi) * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      integral_cos]
    simp [Real.sin_neg, Real.sin_two_pi]
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hc2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hc20]
  norm_num

private lemma integral_id_mul_sin_pi_mul_Icc :
    ∫ t in (-1 : ℝ)..1, t * Real.sin (Real.pi * t) = 2 / Real.pi := by
  let F : ℝ → ℝ := fun t ↦ -t * Real.cos (Real.pi * t) / Real.pi +
    Real.sin (Real.pi * t) / Real.pi ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (t * Real.sin (Real.pi * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
        (-Real.sin (Real.pi * t) * (Real.pi * 1)) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
    have h12 : HasDerivAt (fun x : ℝ ↦ -x * Real.cos (Real.pi * x) / Real.pi)
        (((-1) * Real.cos (Real.pi * t) +
          (-t) * (-Real.sin (Real.pi * t) * (Real.pi * 1))) / Real.pi) t :=
      (h1.mul h2).div_const Real.pi
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x) / Real.pi ^ 2)
        (Real.cos (Real.pi * t) * (Real.pi * 1) / Real.pi ^ 2) t :=
      ((Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)).div_const
        (Real.pi ^ 2)
    refine (h12.add h3).congr_deriv ?_
    field_simp [Real.pi_ne_zero]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.sin (Real.pi * t)) volume (-1) 1 :=
    (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.sin_neg, Real.cos_neg]
  field_simp [Real.pi_ne_zero]
  ring

/-- `oneEllipseDensity` is an admissible density on `[-1, 1]`. -/
theorem isAdmissibleDensity_oneEllipseDensity : IsAdmissibleDensity oneEllipseDensity := by
  rw [isAdmissibleDensity_iff, oneEllipseDensity_def]
  have hcont : Continuous
      (fun t : ℝ ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) := by
    fun_prop
  refine ⟨hcont.measurable.indicator measurableSet_Icc, fun t ht ↦ ?_, ?_⟩
  · rw [Set.indicator_of_mem ht]
    have h1 := Real.neg_one_le_cos (Real.pi * t)
    have h2 := Real.cos_le_one (Real.pi * t)
    exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  · have hcongr : ∫ t in (-1 : ℝ)..1, Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) t =
        ∫ t in (-1 : ℝ)..1,
          (1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) :=
      intervalIntegral.integral_congr fun t ht ↦
        Set.indicator_of_mem (by rwa [Set.uIcc_of_le (by norm_num)] at ht) _
    have hcos_int : IntervalIntegrable
        (fun t : ℝ ↦ (77 / 200 : ℝ) * Real.cos (Real.pi * t)) volume (-1) 1 :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hid_int : IntervalIntegrable (fun t : ℝ ↦ (9 / 800 : ℝ) * t) volume (-1) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub (intervalIntegrable_const.add hcos_int) hid_int,
      intervalIntegral.integral_add intervalIntegrable_const hcos_int,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_pi_mul_Icc, integral_id]
    norm_num

/-- `meanOverlap (overlapFunction oneEllipseDensity) = 0.015`. -/
theorem meanOverlap_oneEllipseDensity :
    meanOverlap (overlapFunction oneEllipseDensity) = 0.015 := by
  rw [meanOverlap_eq_neg_two_mul_meanDensity isAdmissibleDensity_oneEllipseDensity,
    meanDensity_def, oneEllipseDensity_def]
  have hcongr : ∫ t in (-1 : ℝ)..1, t * Set.indicator (Set.Icc (-1 : ℝ) 1)
      (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) t =
      ∫ t in (-1 : ℝ)..1,
        ((1 / 2 : ℝ) * t + (77 / 200 : ℝ) * (t * Real.cos (Real.pi * t)) -
          (9 / 800 : ℝ) * t ^ 2) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [Set.indicator_of_mem ht]; ring
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * t) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (77 / 200 : ℝ) * (t * Real.cos (Real.pi * t)))
      volume (-1) 1 :=
    (continuous_const.mul (continuous_id.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (9 / 800 : ℝ) * t ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hodd : ∫ t in (-1 : ℝ)..1, t * Real.cos (Real.pi * t) = 0 :=
    integral_odd_Icc fun t ↦ by rw [mul_neg, Real.cos_neg]; ring
  rw [hcongr, intervalIntegral.integral_sub (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, hodd, integral_pow]
  norm_num

/-- `cosCoeff1 oneEllipseDensity 1 = 0.385`. -/
theorem cosCoeff1_oneEllipseDensity_one : cosCoeff1 oneEllipseDensity 1 = 0.385 := by
  rw [cosCoeff1_of_pos _ (by decide), oneEllipseDensity_def]
  have hcongr : ∫ t in (-1 : ℝ)..1, Real.cos ((1 : ℕ) * Real.pi * t) *
      Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) t =
      ∫ t in (-1 : ℝ)..1,
        ((1 / 2 : ℝ) * Real.cos (Real.pi * t) + (77 / 200 : ℝ) * Real.cos (Real.pi * t) ^ 2 -
          (9 / 800 : ℝ) * (t * Real.cos (Real.pi * t))) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [Set.indicator_of_mem ht]
      simp only [Nat.cast_one, one_mul]; ring
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (Real.pi * t)) volume (-1) 1 :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (77 / 200 : ℝ) * Real.cos (Real.pi * t) ^ 2)
      volume (-1) 1 :=
    (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (9 / 800 : ℝ) * (t * Real.cos (Real.pi * t)))
      volume (-1) 1 :=
    (continuous_const.mul (continuous_id.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hodd : ∫ t in (-1 : ℝ)..1, t * Real.cos (Real.pi * t) = 0 :=
    integral_odd_Icc fun t ↦ by rw [mul_neg, Real.cos_neg]; ring
  rw [hcongr, intervalIntegral.integral_sub (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_pi_mul_Icc,
    integral_cos_pi_mul_sq_Icc, hodd]
  norm_num

/-- `sinCoeff1 oneEllipseDensity 1 = -9 / (400 * Real.pi)` and lies in `[-0.02, 0.02]`. -/
theorem sinCoeff1_oneEllipseDensity_one :
    sinCoeff1 oneEllipseDensity 1 = -9 / (400 * Real.pi) ∧
      (-0.02 : ℝ) ≤ sinCoeff1 oneEllipseDensity 1 ∧ sinCoeff1 oneEllipseDensity 1 ≤ 0.02 := by
  rw [sinCoeff1_apply, oneEllipseDensity_def]
  have hcongr : ∫ t in (-1 : ℝ)..1, Real.sin ((1 : ℕ) * Real.pi * t) *
      Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) t =
      ∫ t in (-1 : ℝ)..1,
        ((1 / 2 : ℝ) * Real.sin (Real.pi * t) +
          (77 / 200 : ℝ) * (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)) -
          (9 / 800 : ℝ) * (t * Real.sin (Real.pi * t))) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [Set.indicator_of_mem ht]
      simp only [Nat.cast_one, one_mul]; ring
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (Real.pi * t)) volume (-1) 1 :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ (77 / 200 : ℝ) * (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)))
      volume (-1) 1 :=
    (continuous_const.mul ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (9 / 800 : ℝ) * (t * Real.sin (Real.pi * t)))
      volume (-1) 1 :=
    (continuous_const.mul (continuous_id.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hodd1 : ∫ t in (-1 : ℝ)..1, Real.sin (Real.pi * t) = 0 :=
    integral_odd_Icc fun t ↦ by rw [mul_neg, Real.sin_neg]
  have hodd2 : ∫ t in (-1 : ℝ)..1, Real.sin (Real.pi * t) * Real.cos (Real.pi * t) = 0 :=
    integral_odd_Icc fun t ↦ by rw [mul_neg, Real.sin_neg, Real.cos_neg]; ring
  have hval : ∫ t in (-1 : ℝ)..1, Real.sin ((1 : ℕ) * Real.pi * t) *
      Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun t ↦ 1 / 2 + (77 / 200 : ℝ) * Real.cos (Real.pi * t) - (9 / 800 : ℝ) * t) t =
      -9 / (400 * Real.pi) := by
    rw [hcongr, intervalIntegral.integral_sub (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hodd1, hodd2, integral_id_mul_sin_pi_mul_Icc]
    ring
  rw [hval]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < 400 * Real.pi := by positivity
  have hle : 9 / (400 * Real.pi) ≤ 0.02 := by
    rw [div_le_iff₀ hpi_pos]; linarith
  have hneg : (-0.02 : ℝ) ≤ -9 / (400 * Real.pi) := by
    rw [show (-9 : ℝ) / (400 * Real.pi) = -(9 / (400 * Real.pi)) by ring]
    linarith
  have hpos : -9 / (400 * Real.pi) ≤ (0.02 : ℝ) := by
    rw [show (-9 : ℝ) / (400 * Real.pi) = -(9 / (400 * Real.pi)) by ring]
    have : 0 ≤ 9 / (400 * Real.pi) := div_nonneg (by norm_num) hpi_pos.le
    linarith
  exact ⟨rfl, hneg, hpos⟩

/-- Non-vacuity witness showing the `oneEllipseCondition` density hypotheses are jointly inhabited
by an admissible density `oneEllipseDensity`. -/
theorem exists_admissible_oneEllipseCondition :
    ∃ f : ℝ → ℝ, IsAdmissibleDensity f ∧ (-0.02 : ℝ) ≤ sinCoeff1 f 1 ∧
      sinCoeff1 f 1 ≤ (0.02 : ℝ) ∧
      oneEllipseCondition (meanOverlap (overlapFunction f)) (cosCoeff1 f 1) := by
  refine ⟨oneEllipseDensity, isAdmissibleDensity_oneEllipseDensity,
    sinCoeff1_oneEllipseDensity_one.2.1, sinCoeff1_oneEllipseDensity_one.2.2, ?_⟩
  rw [meanOverlap_oneEllipseDensity, cosCoeff1_oneEllipseDensity_one, oneEllipseCondition_def]
  norm_num

/-- Conditional density lower bound from Appendix II.3 (`minimum_overlap_7.tex:1229-1231`) for an
`N`-scaled Table 5 dual-feasible point at `(25000, 7000, 10)` with objective `≥ 0.37905` and the
repaired Figure 2 ellipse `oneEllipseCondition`. -/
theorem overlapSupNorm_ge_of_oneEllipse {P : DualSOCPPoint 25000 7000 10}
    (hP : IsDualSOCPFeasibleScaled 25000 7000 10 P) (hyMean : P.yMean = 0.0000014902)
    (hyMome : P.yMome = 0.00010235) (hyCosup : P.yCosup = 0.000038011)
    (hyC10 : P.yC1bnd 0 = 0.35962) (hyC11 : P.yC1bnd 1 = 0)
    (hobj : (0.37905 : ℝ) ≤
      dualSOCPObjScaled 25000 7000 10 0.015 0.015 0.385 0.385 (-0.02) 0.02 P)
    {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hq1 : (-0.02 : ℝ) ≤ sinCoeff1 f 1) (hq2 : sinCoeff1 f 1 ≤ (0.02 : ℝ))
    (hel : oneEllipseCondition (meanOverlap (overlapFunction f)) (cosCoeff1 f 1)) :
    (0.379005 : ℝ) ≤ overlapSupNorm f := by
  set h := meanOverlap (overlapFunction f)
  set p := cosCoeff1 f 1
  obtain ⟨hhpos, hppos⟩ := oneEllipseCondition_pos hel
  have hreuse := overlapSupNorm_ge_of_dualReuseScaled (N := 25000) (T := 7000) (R := 10)
    (by decide) (by decide) (by decide) 0.015 0.015 0.385 0.385 h h p p (-0.02) 0.02
    hP hf hhpos.le le_rfl le_rfl hppos.le le_rfl le_rfl hq1 hq2
  rw [hyMean, hyMome, hyCosup, hyC10, hyC11] at hreuse
  rw [oneEllipseCondition_def] at hel
  linarith

/-- Equivalent conditional density lower bound using an unscaled `DualSOCPTable8` dual-feasible
point at `(25000, 7000, 10)` with `P.yCosup = 25000 * 0.000038011 = 0.950275`. -/
theorem overlapSupNorm_ge_of_oneEllipse_unscaled {P : DualSOCPPoint 25000 7000 10}
    (hP : IsDualSOCPFeasible 25000 7000 10 P) (hyMean : P.yMean = 0.0000014902)
    (hyMome : P.yMome = 0.00010235) (hyCosup : P.yCosup = 0.950275)
    (hyC10 : P.yC1bnd 0 = 0.35962) (hyC11 : P.yC1bnd 1 = 0)
    (hobj : (0.37905 : ℝ) ≤
      dualSOCPObj 25000 7000 10 0.015 0.015 0.385 0.385 (-0.02) 0.02 P)
    {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hq1 : (-0.02 : ℝ) ≤ sinCoeff1 f 1) (hq2 : sinCoeff1 f 1 ≤ (0.02 : ℝ))
    (hel : oneEllipseCondition (meanOverlap (overlapFunction f)) (cosCoeff1 f 1)) :
    (0.379005 : ℝ) ≤ overlapSupNorm f := by
  set h := meanOverlap (overlapFunction f)
  set p := cosCoeff1 f 1
  obtain ⟨hhpos, hppos⟩ := oneEllipseCondition_pos hel
  have hreuse := overlapSupNorm_ge_of_dualReuse (N := 25000) (T := 7000) (R := 10)
    (by decide) (by decide) (by decide) 0.015 0.015 0.385 0.385 h h p p (-0.02) 0.02
    hP hf hhpos.le le_rfl le_rfl hppos.le le_rfl le_rfl hq1 hq2
  rw [hyMean, hyMome, hyCosup, hyC10, hyC11] at hreuse
  rw [oneEllipseCondition_def] at hel
  linarith

/-! ### Compiling Disproofs of Literal Table 8, `\eqref{changeinobj}`, and `\eqref{geineq}` -/

/-- Counterexample refuting literal Table 8 L1109 (`ye_obnd = 1 - subtotal[0]`): on the genuinely
feasible interior point `dualWitnessStrict N T R` (`0 < N`), `1 - subtotal[0] = 1 - 2 N < 0`. -/
theorem not_literal_table8_yeObnd {N T R : ℕ} (hN : 0 < N) :
    IsDualSOCPFeasible N T R (dualWitnessStrict N T R) ∧
      1 - dualSOCPSubtotal N T R (dualWitnessStrict N T R)
        ⟨0, by rw [paperPrimalDim_def]; omega⟩ < 0 := by
  refine ⟨isDualSOCPFeasible_dualWitnessStrict hN, ?_⟩
  rw [dualWitnessStrict_subtotal]
  simp only [↓reduceIte]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Counterexample refuting literal Table 8 L1117–1123 (`ye_ckbnd_2`, `ye_dkbnd_2`, `ye_ep_2`,
`ye_del_2` written as `-subtotal[...]`): on the feasible point `dualWitnessStrict N T R` (`0 < N`),
every one of those four negated expressions equals `-1 < 0`. -/
theorem not_literal_table8_yeCkbnd2_dkbnd2_ep2_del2 {N T R : ℕ} (hN : 0 < N) :
    IsDualSOCPFeasible N T R (dualWitnessStrict N T R) ∧
      (∀ k : Fin T, -dualSOCPSubtotal N T R (dualWitnessStrict N T R)
        ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = -1) ∧
      (∀ k : Fin T, -dualSOCPSubtotal N T R (dualWitnessStrict N T R)
        ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = -1) ∧
      (∀ m : Fin R, -dualSOCPSubtotal N T R (dualWitnessStrict N T R)
        ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = -1) ∧
      (∀ m : Fin R, -dualSOCPSubtotal N T R (dualWitnessStrict N T R)
        ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = -1) := by
  refine ⟨isDualSOCPFeasible_dualWitnessStrict hN, fun k ↦ ?_, fun k ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · have h := dualWitnessStrict_elim_values (N := N) (T := T) (R := R)
    have hk := h.2.1 k
    rw [dualSOCPYeCkbnd2_def] at hk; linarith
  · have h := dualWitnessStrict_elim_values (N := N) (T := T) (R := R)
    have hk := h.2.2.1 k
    rw [dualSOCPYeDkbnd2_def] at hk; linarith
  · have h := dualWitnessStrict_elim_values (N := N) (T := T) (R := R)
    have hm := h.2.2.2.1 m
    rw [dualSOCPYeEp2_def] at hm; linarith
  · have h := dualWitnessStrict_elim_values (N := N) (T := T) (R := R)
    have hm := h.2.2.2.2 m
    rw [dualSOCPYeDel2_def] at hm; linarith

private noncomputable def dualWitnessCosup : DualSOCPPoint 4 1 1 where
  zCoscone := fun _ _ ↦ 0
  yCoscone := fun _ ↦ 0
  zPar := fun _ ↦ 0
  yPar := 0
  yWbnd1 := fun _ ↦ 1 / 8
  yVbnd1 := fun _ ↦ 1 / 8
  ySum := fun i ↦ if i.1 = 0 then 1 / 8 else 1 / 2
  yMean := 0
  yMome := 0
  ySinLower := fun _ ↦ 0
  ySinUpper := fun _ ↦ 0
  yCkbnd1 := fun _ ↦ 0
  yDkbnd1 := fun _ ↦ 0
  yC1bnd := fun _ ↦ 0
  yD1bnd := fun _ ↦ 0
  yEp1 := fun _ ↦ 0
  yDel1 := fun _ ↦ 0
  yCosup := 1

private lemma dualWitnessCosup_subtotal (j : Fin (paperPrimalDim 4 1 1)) :
    dualSOCPSubtotal 4 1 1 dualWitnessCosup j =
      if j.1 = 0 then 1
      else if 1 ≤ j.1 ∧ j.1 ≤ 4 then (1 / 4 : ℝ) * lipschitzCosUpper 4 j.1 2 - 1 / 2
      else if 5 ≤ j.1 ∧ j.1 ≤ 8 then (1 / 4 : ℝ) * lipschitzCosUpper 4 (j.1 - 4) 2 - 1 / 2
      else 0 := by
  rw [dualSOCPSubtotal_of_sparse (P := dualWitnessCosup) rfl rfl rfl rfl rfl rfl rfl rfl rfl]
  simp only [dualWitnessCosup, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  rw [sum_paperC_wbnd1_const, sum_paperC_vbnd1_const, Fin.sum_univ_two,
    paperC_paperRemIdx_cosup]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, paperC_paperRemIdx_sum,
    show (4 + 1 : ℕ) = 5 by norm_num, show 2 * 4 = 8 by norm_num]
  have hL4 : stepLen 4 / 2 = 1 / 4 := by rw [stepLen_apply]; norm_num
  rw [hL4]
  by_cases hj0 : j.1 = 0
  · simp [hj0]; norm_num
  · simp only [ite_eq_right hj0]
    by_cases hj4 : j.1 ≤ 4
    · simp only [ite_eq_left (⟨Nat.pos_of_ne_zero hj0, hj4⟩ : 1 ≤ j.1 ∧ j.1 ≤ 4),
        ite_eq_right (by omega : ¬(5 ≤ j.1 ∧ j.1 ≤ 8)),
        ite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ 8)]; ring
    · by_cases hj8 : j.1 ≤ 8
      · simp only [ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ 4)),
          ite_eq_left (⟨by omega, hj8⟩ : 5 ≤ j.1 ∧ j.1 ≤ 8),
          ite_eq_left (by omega : 1 ≤ j.1 ∧ j.1 ≤ 8)]; ring
      · simp only [ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ 4)),
          ite_eq_right (by omega : ¬(5 ≤ j.1 ∧ j.1 ≤ 8)),
          ite_eq_right (by omega : ¬(1 ≤ j.1 ∧ j.1 ≤ 8))]; ring

/-- Counterexample refuting the literal `\eqref{changeinobj}` `(N / 2)` coefficient on
`(p₂^2 - p₂'^2) * yCosup` for unscaled `dualSOCPObj`: at `(N, T, R) = (4, 1, 1)`,
`dualWitnessCosup` is dual-feasible with `yCosup = 1`, the true objective shift between `p₂ = 1`
and `p₂' = 0` is `1 / 2 ≠ 1`, and the literal Lemma 10 lower bound `obj(1) + 1 ≤ opt(0)` fails
(`1 / 2 < 3 / 4`). -/
theorem not_literal_changeinobj :
    ∃ P : DualSOCPPoint 4 1 1,
      IsDualSOCPFeasible 4 1 1 P ∧ P.yCosup = 1 ∧
      IsFullConvexFeasible 4 1 1 0 0 0 1 0 0 (admissibleToFullConvexPoint constHalfDensity 4 1 1) ∧
      IsFullConvexFeasible 4 1 1 0 0 0 0 0 0 (admissibleToFullConvexPoint constHalfDensity 4 1 1) ∧
      dualSOCPObj 4 1 1 0 0 0 0 0 0 P - dualSOCPObj 4 1 1 0 0 0 1 0 0 P ≠
        ((4 : ℝ) / 4) * (2 * (0 - 0) * P.yMean + (0 ^ 2 - 0 ^ 2) * P.yMome +
          2 * (1 ^ 2 - 0 ^ 2) * P.yCosup) + (0 - 0) * P.yC1bnd 0 + (1 - 0) * P.yC1bnd 1 ∧
      dualSOCPOpt 4 1 1 0 0 0 0 0 0 <
        dualSOCPObj 4 1 1 0 0 0 1 0 0 P +
          ((4 : ℝ) / 4) * (2 * (0 - 0) * P.yMean + (0 ^ 2 - 0 ^ 2) * P.yMome +
            2 * (1 ^ 2 - 0 ^ 2) * P.yCosup) + (0 - 0) * P.yC1bnd 0 + (1 - 0) * P.yC1bnd 1 := by
  have hcosU (k : ℕ) : (1 / 4 : ℝ) * lipschitzCosUpper 4 k 2 - 1 / 2 ≤ 0 := by
    rw [lipschitzCosUpper_apply, show stepLen 4 = 1 / 2 by rw [stepLen_apply]; norm_num]
    have hcos1 := Real.cos_le_one (Real.pi * 2 * (1 / 2 : ℝ) * ((k : ℝ) - 1 / 2) / 2)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  have hfeas : IsDualSOCPFeasible 4 1 1 dualWitnessCosup := by
    rw [isDualSOCPFeasible_def]
    simp only [dualSOCPYeObnd_def, dualSOCPYeWbnd2_def, dualSOCPYeVbnd2_def, dualSOCPYeCkbnd2_def,
      dualSOCPYeDkbnd2_def, dualSOCPYeEp2_def, dualSOCPYeDel2_def, dualWitnessCosup_subtotal]
    refine ⟨by norm_num, fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun m ↦ ?_, fun m ↦ ?_, fun _ ↦ ⟨le_rfl, by simp [dualWitnessCosup]⟩,
      ⟨le_rfl, by simp [dualWitnessCosup]⟩,
      fun _ ↦ ⟨by simp [dualWitnessCosup], by simp [dualWitnessCosup]⟩,
      fun i ↦ ?_, le_rfl, le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨le_rfl, le_rfl⟩, by simp [dualWitnessCosup]⟩
    · have ha : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ 4 := by omega
      rw [ite_eq_right (by omega : j.1 + 1 ≠ 0), ite_eq_left ha]
      linarith [hcosU (j.1 + 1)]
    · have ha : ¬(1 ≤ 4 + (j.1 + 1) ∧ 4 + (j.1 + 1) ≤ 4) := by omega
      have hb : 5 ≤ 4 + (j.1 + 1) ∧ 4 + (j.1 + 1) ≤ 8 := by omega
      rw [ite_eq_right (by omega : 4 + (j.1 + 1) ≠ 0), ite_eq_right ha, ite_eq_left hb,
        show 4 + (j.1 + 1) - 4 = j.1 + 1 by omega]
      linarith [hcosU (j.1 + 1)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · fin_cases i <;> simp [dualWitnessCosup]
  have hc_0 := isFullConvexFeasible_constHalfDensity (N := 4) (T := 1) (R := 1)
    (by decide) (by decide) (by decide)
  have hc_1 : IsFullConvexFeasible 4 1 1 0 0 0 1 0 0
      (admissibleToFullConvexPoint constHalfDensity 4 1 1) := by
    have hp0 := hc_0
    rw [isFullConvexFeasible_iff] at hp0 ⊢
    rcases hp0 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      ⟨hc10, hc11, hd10, hd11⟩, a14⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      ⟨hc10, hc11.trans (by norm_num), hd10, hd11⟩, ?_⟩
    exact (by norm_num : -(1 / 2 : ℝ) * ((1 : ℝ) ^ 2 + max (0 ^ 2) (0 ^ 2)) ≤
      -(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + max (0 ^ 2) (0 ^ 2))).trans a14
  have hobj1 : dualSOCPObj 4 1 1 0 0 0 1 0 0 dualWitnessCosup = -5 / 4 := by
    have hye0 : dualSOCPYeObnd 4 1 1 dualWitnessCosup = 0 := by
      rw [dualSOCPYeObnd_def, dualWitnessCosup_subtotal]; norm_num
    have hyec : ∀ k : Fin 1, dualSOCPYeCkbnd2 4 1 1 dualWitnessCosup k = 0 := fun k ↦ by
      rw [dualSOCPYeCkbnd2_def, dualWitnessCosup_subtotal]; simp [Fin.eq_zero k]
    have hyed : ∀ k : Fin 1, dualSOCPYeDkbnd2 4 1 1 dualWitnessCosup k = 0 := fun k ↦ by
      rw [dualSOCPYeDkbnd2_def, dualWitnessCosup_subtotal]; simp [Fin.eq_zero k]
    have hyee : ∀ m : Fin 1, dualSOCPYeEp2 4 1 1 dualWitnessCosup m = 0 := fun m ↦ by
      rw [dualSOCPYeEp2_def, dualWitnessCosup_subtotal]; simp [Fin.eq_zero m]
    have hyed2 : ∀ m : Fin 1, dualSOCPYeDel2 4 1 1 dualWitnessCosup m = 0 := fun m ↦ by
      rw [dualSOCPYeDel2_def, dualWitnessCosup_subtotal]; simp [Fin.eq_zero m]
    rw [dualSOCPObj_def, dualSOCPBTzCoscone_def, dualSOCPDyCoscone_def, dualSOCPDyPar_def,
      dualSOCPDyObnd_def, dualSOCPDySum_def, dualSOCPDyMean_def, dualSOCPDyMome_def,
      dualSOCPDyCd_def, dualSOCPDyEpdel_def, dualSOCPDyCosup_def, hye0]
    simp only [hyec, hyed, hyee, hyed2, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [dualWitnessCosup, Fin.sum_univ_two, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    norm_num
  have hopt_le : dualSOCPOpt 4 1 1 0 0 0 0 0 0 ≤ 1 / 2 :=
    (dualSOCPOpt_le_fullConvexOpt (by decide) (by decide) (by decide) ⟨_, hc_0⟩
      ⟨_, hfeas⟩).trans
      ((fullConvexOpt_le_omega_of_isFullConvexFeasible (by decide) hc_0).trans_eq
        (overlapSupNorm_constHalfDensity ▸
          admissibleToFullConvexPoint_omega constHalfDensity 4 1 1))
  refine ⟨dualWitnessCosup, hfeas, rfl, hc_1, hc_0, ?_, ?_⟩
  · rw [dualSOCPObj_sub_eq]
    simp only [dualWitnessCosup]
    norm_num
  · rw [hobj1]
    simp only [dualWitnessCosup]
    linarith

/-- Counterexample refuting the literal `\eqref{geineq}` sign reversal (`+(0.385 - p) * 0.35962`):
at `(0.015, 0.388)` (inside Figure 2 `oneellipse.png`), repaired `oneEllipseCondition` holds whereas
literal `\eqref{geineq}` fails; conversely at `(0.015, 0.36)` (outside `oneellipse.png`), literal
`\eqref{geineq}` holds whereas repaired `oneEllipseCondition` fails. -/
theorem not_literal_geineq :
    oneEllipseCondition 0.015 0.388 ∧
      ¬ ((25000 / 4 : ℝ) * (2 * (0.015 - 0.015) * 0.0000014902 +
          (0.015 ^ 2 - 0.015 ^ 2) * 0.00010235 + 2 * (0.385 ^ 2 - 0.388 ^ 2) * 0.000038011) +
          (0.385 - 0.388) * 0.35962 ≥ (0.379005 : ℝ) - 0.37905) ∧
      ((25000 / 4 : ℝ) * (2 * (0.015 - 0.015) * 0.0000014902 +
          (0.015 ^ 2 - 0.015 ^ 2) * 0.00010235 + 2 * (0.385 ^ 2 - 0.36 ^ 2) * 0.000038011) +
          (0.385 - 0.36) * 0.35962 ≥ (0.379005 : ℝ) - 0.37905) ∧
      ¬ oneEllipseCondition 0.015 0.36 := by
  rw [oneEllipseCondition_def, oneEllipseCondition_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2201_05704
