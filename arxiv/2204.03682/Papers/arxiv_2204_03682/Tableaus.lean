module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

/-!
# Explicit and IMEX Runge–Kutta Butcher Tableaus (Appendices A and C)

Verification of the explicit Runge–Kutta tableaus from Appendix A (`SSP RK3`, `RK4`) and all
seven implicit–explicit Runge–Kutta `IMEX(s, σ, p)` tableaus from Appendix C (`IMEX(1,1,1)`,
`IMEX(1,2,2)`, `IMEX(2,2,2)`, `IMEX(2,3,3)`, `IMEX(2,3,2)`, `IMEX(3,4,3)`, and `IMEX(4,4,3)`),
using canonical `ButcherTableau` and `IMEXButcherTableau` carriers under standard Lean axioms.

## Main declarations

- Appendix A: `Papers.«arxiv-2204.03682».sspRK3_tableau_entries`,
  `Papers.«arxiv-2204.03682».sspRK3_tableau_properties`,
  `Papers.«arxiv-2204.03682».sspRK3_tableau_exact_order`,
  `Papers.«arxiv-2204.03682».rk4_tableau_entries`,
  `Papers.«arxiv-2204.03682».rk4_tableau_properties`.
- Appendix C canonical upstream tableaus:
  `Papers.«arxiv-2204.03682».imex111_tableau_properties`,
  `dirk2Nu_eq_two_sub_sqrt_two_div_two`,
  `Papers.«arxiv-2204.03682».imex222_tableau_properties`,
  `Papers.«arxiv-2204.03682».imex443_tableau_properties`.
- `IMEX(1,2,2)`: `Papers.«arxiv-2204.03682».ars122Tableau`,
  `Papers.«arxiv-2204.03682».ars122Tableau_isIMEXOrderTwo`,
  `Papers.«arxiv-2204.03682».not_ars122Tableau_isIMEXOrderThree`,
  `Papers.«arxiv-2204.03682».imex122_tableau_properties`.
- `IMEX(2,3,3)`: `Papers.«arxiv-2204.03682».ars233Gamma`,
  `Papers.«arxiv-2204.03682».ars233Tableau`,
  `Papers.«arxiv-2204.03682».ars233Tableau_isIMEXOrderThree`,
  `Papers.«arxiv-2204.03682».imex233_tableau_properties`.
- `IMEX(2,3,2)`: `Papers.«arxiv-2204.03682».ars232Delta`,
  `Papers.«arxiv-2204.03682».ars232Tableau`,
  `Papers.«arxiv-2204.03682».ars232_coupled_order_three_identity`,
  `Papers.«arxiv-2204.03682».ars232Tableau_isIMEXOrderTwo`,
  `Papers.«arxiv-2204.03682».not_ars232Tableau_isIMEXOrderThree`,
  `Papers.«arxiv-2204.03682».imex232_tableau_properties`.
- `IMEX(3,4,3)`: `Papers.«arxiv-2204.03682».ars343ApproxTableau`,
  `Papers.«arxiv-2204.03682».ars343ApproxTableau_residuals`,
  `Papers.«arxiv-2204.03682».ars343Family`,
  `Papers.«arxiv-2204.03682».ars343Family_isIMEXOrderThree`,
  `Papers.«arxiv-2204.03682».ars343ExactTableau`,
  `Papers.«arxiv-2204.03682».ars343ExactTableau_isIMEXOrderThree`,
  `Papers.«arxiv-2204.03682».ars343ExactTableau_approx_dist_lt`.

## Source correspondence

- `ELRKFV_paper.tex:1625-1652` (Appendix A): `SSP RK3` (`shuOsherRK3Tableau`) and `RK4`
  (`classicRK4Tableau`).
- `ELRKFV_paper.tex:1670-1862` (Appendix C): `IMEX(1,1,1)` (`ars111Tableau`), `IMEX(1,2,2)`
  (`ars122Tableau`), `IMEX(2,2,2)` (`ars222Tableau`), `IMEX(2,3,3)` (`ars233Tableau`),
  `IMEX(2,3,2)` (`ars232Tableau`), `IMEX(3,4,3)` (`ars343ApproxTableau`, `ars343Family`,
  `ars343ExactTableau`), and `IMEX(4,4,3)` (`ars443Tableau`).

## Formalization notes

None. Note that for `IMEX(3,4,3)` (`ELRKFV_paper.tex:1803-1831`), the paper prints 6-digit rounded
decimal entries (`ars343ApproxTableau`) whose consistency and order-3 residuals are strictly below
`10⁻⁵`, while the exact algebraic family `ars343Family` (`ars343ExactTableau`) satisfies exact
order-3 IMEX conditions and matches every printed decimal within `2 × 10⁻⁶` (note also that only
the implicit DIRK part of `IMEX(3,4,3)` is stiffly accurate, not the explicit part).
-/

public section

namespace Papers.arxiv_2204_03682

section AppendixA

/-- Entry verification for the 3-stage SSP RK3 tableau against canonical `shuOsherRK3Tableau`. -/
theorem sspRK3_tableau_entries :
    shuOsherRK3Tableau.nodes = ![0, 1, 1 / 2] ∧
      shuOsherRK3Tableau.weights = ![1 / 6, 1 / 6, 2 / 3] ∧
      shuOsherRK3Tableau.matrix 1 0 = 1 ∧
      shuOsherRK3Tableau.matrix 2 0 = 1 / 4 ∧
      shuOsherRK3Tableau.matrix 2 1 = 1 / 4 ∧
      (∀ i j : Fin 3, i ≤ j → shuOsherRK3Tableau.matrix i j = 0) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, fun i j hij ↦ shuOsherRK3Tableau_matrix_of_le hij⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

/-- Summary properties of the 3-stage `SSP RK3` tableau (`shuOsherRK3Tableau`). -/
theorem sspRK3_tableau_properties :
    shuOsherRK3Tableau.IsNodeConsistent ∧ shuOsherRK3Tableau.IsExplicit ∧
      shuOsherRK3Tableau.IsOrderThree :=
  ⟨shuOsherRK3Tableau_isNodeConsistent, shuOsherRK3Tableau_isExplicit,
    shuOsherRK3Tableau_isOrderThree⟩

/-- Exact Butcher-tree order of `shuOsherRK3Tableau`: order `3` and not order `4`. -/
theorem sspRK3_tableau_exact_order :
    shuOsherRK3Tableau.IsOrder 3 ∧ ¬ shuOsherRK3Tableau.IsOrder 4 :=
  ⟨shuOsherRK3Tableau_isOrder_three, not_shuOsherRK3Tableau_isOrder_four⟩

/-- Entry verification for the classical 4-stage RK4 tableau against canonical
`classicRK4Tableau`. -/
theorem rk4_tableau_entries :
    classicRK4Tableau.nodes = ![0, 1 / 2, 1 / 2, 1] ∧
      classicRK4Tableau.weights = ![1 / 6, 1 / 3, 1 / 3, 1 / 6] ∧
      classicRK4Tableau.matrix 1 0 = 1 / 2 ∧
      classicRK4Tableau.matrix 2 0 = 0 ∧
      classicRK4Tableau.matrix 2 1 = 1 / 2 ∧
      classicRK4Tableau.matrix 3 0 = 0 ∧
      classicRK4Tableau.matrix 3 1 = 0 ∧
      classicRK4Tableau.matrix 3 2 = 1 ∧
      (∀ i j : Fin 4, i ≤ j → classicRK4Tableau.matrix i j = 0) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    fun i j hij ↦ classicRK4Tableau_isExplicit i j hij⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl

/-- Summary properties of the classical 4-stage `RK4` tableau (`classicRK4Tableau`). -/
theorem rk4_tableau_properties :
    classicRK4Tableau.IsNodeConsistent ∧ classicRK4Tableau.IsExplicit ∧
      classicRK4Tableau.IsOrder 4 ∧ ¬ classicRK4Tableau.IsOrder 5 :=
  ⟨classicRK4Tableau_isNodeConsistent, classicRK4Tableau_isExplicit,
    classicRK4Tableau_isOrder_four, not_classicRK4Tableau_isOrder_five⟩

end AppendixA

section AppendixCCanonical

/-- Entry verification for `IMEX(1,1,1)` against `ars111Tableau`. -/
theorem imex111_tableau_entries :
    ars111Tableau.implicit.nodes = ![0, 1] ∧
      ars111Tableau.implicit.weights = ![0, 1] ∧
      ars111Tableau.explicit.nodes = ![0, 1] ∧
      ars111Tableau.explicit.weights = ![1, 0] ∧
      ars111Tableau.implicit.matrix 1 1 = 1 ∧
      ars111Tableau.explicit.matrix 1 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> · ext i; fin_cases i <;> rfl

/-- Summary properties of `IMEX(1,1,1)` (`ars111Tableau`). -/
theorem imex111_tableau_properties :
    ars111Tableau.HasSharedNodes ∧ ars111Tableau.IsNodeConsistent ∧
      ars111Tableau.IsDIRKExplicit ∧ ars111Tableau.IsStifflyAccurate ∧
      ars111Tableau.IsIMEXOrderOne ∧ ¬ ars111Tableau.IsIMEXOrderTwo :=
  ⟨ars111Tableau_isNodeConsistent.2.2, ars111Tableau_isNodeConsistent,
    ars111Tableau_isDIRKExplicit, ars111Tableau_isStifflyAccurate,
    ars111Tableau_isIMEXOrderOne, not_ars111Tableau_isIMEXOrderTwo⟩

/-- Equivalence between `dirk2Nu = 1 - √2 / 2` and `(2 - √2) / 2`. -/
theorem dirk2Nu_eq_two_sub_sqrt_two_div_two : dirk2Nu = (2 - Real.sqrt 2) / 2 := by
  rw [dirk2Nu_def]; ring

/-- Entry verification for `IMEX(2,2,2)` against `ars222Tableau`. -/
theorem imex222_tableau_entries :
    ars222Tableau.implicit.nodes = ![0, dirk2Nu, 1] ∧
      ars222Tableau.implicit.weights = ![0, 1 - dirk2Nu, dirk2Nu] ∧
      ars222Tableau.explicit.nodes = ![0, dirk2Nu, 1] ∧
      ars222Tableau.explicit.weights = ![ars222Delta, 1 - ars222Delta, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;> rfl

/-- Summary properties of `IMEX(2,2,2)` (`ars222Tableau`). -/
theorem imex222_tableau_properties :
    ars222Tableau.HasSharedNodes ∧ ars222Tableau.IsNodeConsistent ∧
      ars222Tableau.IsDIRKExplicit ∧ ars222Tableau.IsStifflyAccurate ∧
      ars222Tableau.IsIMEXOrderTwo ∧ ¬ ars222Tableau.IsIMEXOrderThree :=
  ⟨ars222Tableau_hasSharedNodes, ars222Tableau_isNodeConsistent,
    ars222Tableau_isDIRKExplicit, ars222Tableau_isStifflyAccurate,
    ars222Tableau_isIMEXOrderTwo, not_ars222Tableau_isIMEXOrderThree⟩

/-- Entry verification for `IMEX(4,4,3)` against `ars443Tableau`. -/
theorem imex443_tableau_entries :
    ars443Tableau.implicit.nodes = ![0, 1 / 2, 2 / 3, 1 / 2, 1] ∧
      ars443Tableau.implicit.weights = ![0, 3 / 2, -3 / 2, 1 / 2, 1 / 2] ∧
      ars443Tableau.explicit.nodes = ![0, 1 / 2, 2 / 3, 1 / 2, 1] ∧
      ars443Tableau.explicit.weights = ![1 / 4, 7 / 4, 3 / 4, -7 / 4, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;> rfl

/-- Summary properties of `IMEX(4,4,3)` (`ars443Tableau`). -/
theorem imex443_tableau_properties :
    ars443Tableau.HasSharedNodes ∧ ars443Tableau.IsNodeConsistent ∧
      ars443Tableau.IsDIRKExplicit ∧ ars443Tableau.IsStifflyAccurate ∧
      ars443Tableau.IsIMEXOrderThree :=
  ⟨ars443Tableau_hasSharedNodes, ars443Tableau_isNodeConsistent,
    ars443Tableau_isDIRKExplicit, ars443Tableau_isStifflyAccurate,
    ars443Tableau_isIMEXOrderThree⟩

end AppendixCCanonical

section ARS122

/-- The 2-stage (1-implicit, 2-explicit, order-2) Ascher–Ruuth–Spiteri IMEX-RK tableau
`IMEX(1,2,2)`: implicit `(A, b, c)` with `A = [[0, 0], [0, 1/2]]`, `b = [0, 1]`, `c = [0, 1/2]`,
and explicit `(Â, b̂, ĉ)` with `Â = [[0, 0], [1/2, 0]]`, `b̂ = [0, 1]`, `ĉ = [0, 1/2]`. -/
noncomputable def ars122Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 1 => 1 / 2 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2 }

/-- Definitional unfolding of `ars122Tableau`. -/
lemma ars122Tableau_def :
    ars122Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 1 => 1 / 2 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2⟩,
       ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1,
        fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2⟩⟩ := by rfl

@[simp, grind =] lemma ars122Tableau_implicit_matrix_apply (i j : Fin 2) :
    ars122Tableau.implicit.matrix i j =
      match i.1, j.1 with | 1, 1 => 1 / 2 | _, _ => 0 := by rfl

@[simp, grind =] lemma ars122Tableau_implicit_weights_apply (i : Fin 2) :
    ars122Tableau.implicit.weights i = match i.1 with | 0 => 0 | _ => 1 := by rfl

@[simp, grind =] lemma ars122Tableau_implicit_nodes_apply (i : Fin 2) :
    ars122Tableau.implicit.nodes i = match i.1 with | 0 => 0 | _ => 1 / 2 := by rfl

@[simp, grind =] lemma ars122Tableau_explicit_matrix_apply (i j : Fin 2) :
    ars122Tableau.explicit.matrix i j =
      match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0 := by rfl

@[simp, grind =] lemma ars122Tableau_explicit_weights_apply (i : Fin 2) :
    ars122Tableau.explicit.weights i = match i.1 with | 0 => 0 | _ => 1 := by rfl

@[simp, grind =] lemma ars122Tableau_explicit_nodes_apply (i : Fin 2) :
    ars122Tableau.explicit.nodes i = match i.1 with | 0 => 0 | _ => 1 / 2 := by rfl

/-- `ars122Tableau` has shared stage nodes `c = ĉ`. -/
theorem ars122Tableau_hasSharedNodes : ars122Tableau.HasSharedNodes := by rfl

/-- `ars122Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem ars122Tableau_isNodeConsistent : ars122Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ars122Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_two]

/-- `ars122Tableau` is DIRK–explicit. -/
theorem ars122Tableau_isDIRKExplicit : ars122Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The implicit part of `ars122Tableau` is not stiffly accurate (`a_{11} = 1/2 ≠ 1 = b_1`). -/
theorem not_ars122Tableau_implicit_isStifflyAccurate :
    ¬ ars122Tableau.implicit.IsStifflyAccurate := by
  intro h
  have h1 : ars122Tableau.implicit.matrix 1 1 = ars122Tableau.implicit.weights 1 := h 1
  simp only [ars122Tableau_implicit_matrix_apply, ars122Tableau_implicit_weights_apply] at h1
  norm_num at h1

/-- The explicit part of `ars122Tableau` is not stiffly accurate (`â_{10} = 1/2 ≠ 0 = b̂_0`). -/
theorem not_ars122Tableau_explicit_isStifflyAccurate :
    ¬ ars122Tableau.explicit.IsStifflyAccurate := by
  intro h
  have h0 : ars122Tableau.explicit.matrix 1 0 = ars122Tableau.explicit.weights 0 := h 0
  simp only [ars122Tableau_explicit_matrix_apply, ars122Tableau_explicit_weights_apply] at h0
  norm_num at h0

/-- `ars122Tableau` is not stiffly accurate. -/
theorem not_ars122Tableau_isStifflyAccurate : ¬ ars122Tableau.IsStifflyAccurate :=
  fun h ↦ not_ars122Tableau_implicit_isStifflyAccurate h.1

/-- `ars122Tableau` satisfies the order-2 IMEX Butcher conditions. -/
theorem ars122Tableau_isIMEXOrderTwo : ars122Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes ars122Tableau_hasSharedNodes,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp [Fin.sum_univ_two]

/-- `ars122Tableau` does not satisfy the order-3 IMEX Butcher conditions. -/
theorem not_ars122Tableau_isIMEXOrderThree : ¬ ars122Tableau.IsIMEXOrderThree := by
  intro h
  have h3 := (ButcherTableau.isOrderThree_iff.mp
    ((IMEXButcherTableau.isIMEXOrderThree_iff.mp h).2.1)).2.1
  simp [Fin.sum_univ_two] at h3
  norm_num at h3

/-- Summary properties of `IMEX(1,2,2)` (`ars122Tableau`). -/
theorem imex122_tableau_properties :
    ars122Tableau.HasSharedNodes ∧ ars122Tableau.IsNodeConsistent ∧
      ars122Tableau.IsDIRKExplicit ∧ ¬ ars122Tableau.IsStifflyAccurate ∧
      ars122Tableau.IsIMEXOrderTwo ∧ ¬ ars122Tableau.IsIMEXOrderThree :=
  ⟨ars122Tableau_hasSharedNodes, ars122Tableau_isNodeConsistent, ars122Tableau_isDIRKExplicit,
    not_ars122Tableau_isStifflyAccurate, ars122Tableau_isIMEXOrderTwo,
    not_ars122Tableau_isIMEXOrderThree⟩

end ARS122

section ARS233

/-- Diagonal parameter `γ = (3 + √3) / 6` of `ars233Tableau`. -/
noncomputable def ars233Gamma : ℝ := (3 + Real.sqrt 3) / 6

/-- Definitional unfolding of `ars233Gamma`. -/
lemma ars233Gamma_def : ars233Gamma = (3 + Real.sqrt 3) / 6 := by rfl

/-- Defining quadratic identity `6 * γ^2 - 6 * γ + 1 = 0` satisfied by `ars233Gamma`. -/
theorem ars233Gamma_sq : 6 * ars233Gamma ^ 2 - 6 * ars233Gamma + 1 = 0 := by
  rw [ars233Gamma_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 6 : ℝ) * hsq

/-- Positivity `0 < ars233Gamma`. -/
theorem ars233Gamma_pos : 0 < ars233Gamma := by
  rw [ars233Gamma_def]
  have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  linarith

/-- Strict bound `1 / 2 < ars233Gamma`. -/
theorem ars233Gamma_gt_half : 1 / 2 < ars233Gamma := by
  rw [ars233Gamma_def]
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Upper bound `ars233Gamma < 1`. -/
theorem ars233Gamma_lt_one : ars233Gamma < 1 := by
  rw [ars233Gamma_def]
  have : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- The 3-stage (2-implicit, 3-explicit, order-3) Ascher–Ruuth–Spiteri IMEX-RK tableau
`IMEX(2,3,3)` with parameter `γ = ars233Gamma`. -/
noncomputable def ars233Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 1 => ars233Gamma
        | 2, 1 => 1 - 2 * ars233Gamma
        | 2, 2 => ars233Gamma
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => ars233Gamma | _ => 1 - ars233Gamma }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => ars233Gamma
        | 2, 0 => ars233Gamma - 1
        | 2, 1 => 2 * (1 - ars233Gamma)
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => ars233Gamma | _ => 1 - ars233Gamma }

/-- Definitional unfolding of `ars233Tableau`. -/
lemma ars233Tableau_def :
    ars233Tableau =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => ars233Gamma | 2, 1 => 1 - 2 * ars233Gamma | 2, 2 => ars233Gamma
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2,
          fun i ↦ match i.1 with | 0 => 0 | 1 => ars233Gamma | _ => 1 - ars233Gamma⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => ars233Gamma | 2, 0 => ars233Gamma - 1 | 2, 1 => 2 * (1 - ars233Gamma)
            | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2,
          fun i ↦ match i.1 with | 0 => 0 | 1 => ars233Gamma | _ => 1 - ars233Gamma⟩⟩ := by rfl

@[simp, grind =] lemma ars233Tableau_implicit_matrix_apply (i j : Fin 3) :
    ars233Tableau.implicit.matrix i j =
      match i.1, j.1 with
      | 1, 1 => ars233Gamma | 2, 1 => 1 - 2 * ars233Gamma | 2, 2 => ars233Gamma
      | _, _ => 0 := by rfl

@[simp, grind =] lemma ars233Tableau_implicit_weights_apply (i : Fin 3) :
    ars233Tableau.implicit.weights i = match i.1 with | 0 => 0 | _ => 1 / 2 := by rfl

@[simp, grind =] lemma ars233Tableau_implicit_nodes_apply (i : Fin 3) :
    ars233Tableau.implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => ars233Gamma | _ => 1 - ars233Gamma := by rfl

@[simp, grind =] lemma ars233Tableau_explicit_matrix_apply (i j : Fin 3) :
    ars233Tableau.explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => ars233Gamma | 2, 0 => ars233Gamma - 1 | 2, 1 => 2 * (1 - ars233Gamma)
      | _, _ => 0 := by rfl

@[simp, grind =] lemma ars233Tableau_explicit_weights_apply (i : Fin 3) :
    ars233Tableau.explicit.weights i = match i.1 with | 0 => 0 | _ => 1 / 2 := by rfl

@[simp, grind =] lemma ars233Tableau_explicit_nodes_apply (i : Fin 3) :
    ars233Tableau.explicit.nodes i =
      match i.1 with | 0 => 0 | 1 => ars233Gamma | _ => 1 - ars233Gamma := by rfl

/-- `ars233Tableau` has shared stage nodes `c = ĉ`. -/
theorem ars233Tableau_hasSharedNodes : ars233Tableau.HasSharedNodes := by rfl

/-- `ars233Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem ars233Tableau_isNodeConsistent : ars233Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ars233Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- `ars233Tableau` is DIRK–explicit. -/
theorem ars233Tableau_isDIRKExplicit : ars233Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The implicit part of `ars233Tableau` is not stiffly accurate (`a_{22} = γ ≠ 1 / 2 = b_2`). -/
theorem not_ars233Tableau_implicit_isStifflyAccurate :
    ¬ ars233Tableau.implicit.IsStifflyAccurate := by
  intro h
  have h2 : ars233Tableau.implicit.matrix 2 2 = ars233Tableau.implicit.weights 2 := h 2
  simp only [ars233Tableau_implicit_matrix_apply, ars233Tableau_implicit_weights_apply] at h2
  change ars233Gamma = 1 / 2 at h2
  linarith [ars233Gamma_gt_half]

/-- The explicit part of `ars233Tableau` is not stiffly accurate (`â_{22} = 0 ≠ 1 / 2 = b̂_2`). -/
theorem not_ars233Tableau_explicit_isStifflyAccurate :
    ¬ ars233Tableau.explicit.IsStifflyAccurate := by
  intro h
  have h2 : ars233Tableau.explicit.matrix 2 2 = ars233Tableau.explicit.weights 2 := h 2
  simp only [ars233Tableau_explicit_matrix_apply, ars233Tableau_explicit_weights_apply] at h2
  norm_num at h2

/-- `ars233Tableau` is not stiffly accurate. -/
theorem not_ars233Tableau_isStifflyAccurate : ¬ ars233Tableau.IsStifflyAccurate :=
  fun h ↦ not_ars233Tableau_implicit_isStifflyAccurate h.1

/-- `ars233Tableau` satisfies all classical and coupled order-3 IMEX Butcher conditions. -/
theorem ars233Tableau_isIMEXOrderThree : ars233Tableau.IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes ars233Tableau_hasSharedNodes,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have hw : ars233Tableau.implicit.weights 0 = 0 ∧ ars233Tableau.implicit.weights 1 = 1 / 2 ∧
      ars233Tableau.implicit.weights 2 = 1 / 2 ∧
      ars233Tableau.explicit.weights 0 = 0 ∧ ars233Tableau.explicit.weights 1 = 1 / 2 ∧
      ars233Tableau.explicit.weights 2 = 1 / 2 := ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  have hn : ars233Tableau.implicit.nodes 0 = 0 ∧
      ars233Tableau.implicit.nodes 1 = ars233Gamma ∧
      ars233Tableau.implicit.nodes 2 = 1 - ars233Gamma ∧
      ars233Tableau.explicit.nodes 0 = 0 ∧ ars233Tableau.explicit.nodes 1 = ars233Gamma ∧
      ars233Tableau.explicit.nodes 2 = 1 - ars233Gamma :=
    ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  have hm : ars233Tableau.implicit.matrix 1 0 = 0 ∧
      ars233Tableau.implicit.matrix 1 1 = ars233Gamma ∧
      ars233Tableau.implicit.matrix 1 2 = 0 ∧ ars233Tableau.implicit.matrix 2 0 = 0 ∧
      ars233Tableau.implicit.matrix 2 1 = 1 - 2 * ars233Gamma ∧
      ars233Tableau.implicit.matrix 2 2 = ars233Gamma ∧
      ars233Tableau.explicit.matrix 1 0 = ars233Gamma ∧
      ars233Tableau.explicit.matrix 1 1 = 0 ∧ ars233Tableau.explicit.matrix 1 2 = 0 ∧
      ars233Tableau.explicit.matrix 2 0 = ars233Gamma - 1 ∧
      ars233Tableau.explicit.matrix 2 1 = 2 * (1 - ars233Gamma) ∧
      ars233Tableau.explicit.matrix 2 2 = 0 := by
    refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl,
      by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  simp only [Fin.sum_univ_three, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2,
    hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, hm.1, hm.2.1, hm.2.2.1,
    hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2]
  have hsq := ars233Gamma_sq
  refine ⟨⟨⟨by ring, by ring⟩, ?_, ?_⟩, ⟨⟨by ring, by ring⟩, ?_, ?_⟩, ?_, ?_⟩
  · linear_combination (1 / 6 : ℝ) * hsq
  · linear_combination -(1 / 6 : ℝ) * hsq
  · linear_combination (1 / 6 : ℝ) * hsq
  · linear_combination -(1 / 6 : ℝ) * hsq
  · linear_combination -(1 / 6 : ℝ) * hsq
  · linear_combination -(1 / 6 : ℝ) * hsq

/-- Summary properties of `IMEX(2,3,3)` (`ars233Tableau`). -/
theorem imex233_tableau_properties :
    ars233Tableau.HasSharedNodes ∧ ars233Tableau.IsNodeConsistent ∧
      ars233Tableau.IsDIRKExplicit ∧ ¬ ars233Tableau.IsStifflyAccurate ∧
      ars233Tableau.IsIMEXOrderThree :=
  ⟨ars233Tableau_hasSharedNodes, ars233Tableau_isNodeConsistent, ars233Tableau_isDIRKExplicit,
    not_ars233Tableau_isStifflyAccurate, ars233Tableau_isIMEXOrderThree⟩

end ARS233

section ARS232

/-- Explicit coupling parameter `δ = -2 * √2 / 3` of `ars232Tableau`. -/
noncomputable def ars232Delta : ℝ := -2 * Real.sqrt 2 / 3

/-- Definitional unfolding of `ars232Delta`. -/
lemma ars232Delta_def : ars232Delta = -2 * Real.sqrt 2 / 3 := by rfl

/-- Key algebraic identity `(1 - δ) * ν^2 = 1 / 6` for `ars232Delta` and `dirk2Nu`. -/
theorem ars232_coupled_order_three_identity : (1 - ars232Delta) * dirk2Nu ^ 2 = 1 / 6 := by
  rw [ars232Delta_def, dirk2Nu_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 2 / 6 - 5 / 12) * hsq

/-- The 3-stage (2-implicit, 3-explicit, order-2) Ascher–Ruuth–Spiteri IMEX-RK tableau
`IMEX(2,3,2)` with parameter `γ = dirk2Nu` and `δ = ars232Delta`. -/
noncomputable def ars232Tableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 1 => dirk2Nu | 2, 1 => 1 - dirk2Nu | 2, 2 => dirk2Nu | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => dirk2Nu | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => dirk2Nu | 2, 0 => ars232Delta | 2, 1 => 1 - ars232Delta | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu
      nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => dirk2Nu | _ => 1 }

/-- Definitional unfolding of `ars232Tableau`. -/
lemma ars232Tableau_def :
    ars232Tableau =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => dirk2Nu | 2, 1 => 1 - dirk2Nu | 2, 2 => dirk2Nu | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk2Nu | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => dirk2Nu | 2, 0 => ars232Delta | 2, 1 => 1 - ars232Delta | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk2Nu | _ => 1⟩⟩ := by rfl

@[simp, grind =] lemma ars232Tableau_implicit_matrix_apply (i j : Fin 3) :
    ars232Tableau.implicit.matrix i j =
      match i.1, j.1 with
      | 1, 1 => dirk2Nu | 2, 1 => 1 - dirk2Nu | 2, 2 => dirk2Nu | _, _ => 0 := by rfl

@[simp, grind =] lemma ars232Tableau_implicit_weights_apply (i : Fin 3) :
    ars232Tableau.implicit.weights i =
      match i.1 with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu := by rfl

@[simp, grind =] lemma ars232Tableau_implicit_nodes_apply (i : Fin 3) :
    ars232Tableau.implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk2Nu | _ => 1 := by rfl

@[simp, grind =] lemma ars232Tableau_explicit_matrix_apply (i j : Fin 3) :
    ars232Tableau.explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => dirk2Nu | 2, 0 => ars232Delta | 2, 1 => 1 - ars232Delta | _, _ => 0 := by rfl

@[simp, grind =] lemma ars232Tableau_explicit_weights_apply (i : Fin 3) :
    ars232Tableau.explicit.weights i =
      match i.1 with | 0 => 0 | 1 => 1 - dirk2Nu | _ => dirk2Nu := by rfl

@[simp, grind =] lemma ars232Tableau_explicit_nodes_apply (i : Fin 3) :
    ars232Tableau.explicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk2Nu | _ => 1 := by rfl

/-- `ars232Tableau` has shared stage nodes `c = ĉ`. -/
theorem ars232Tableau_hasSharedNodes : ars232Tableau.HasSharedNodes := by rfl

/-- `ars232Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem ars232Tableau_isNodeConsistent : ars232Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ars232Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_three]

/-- `ars232Tableau` is DIRK–explicit. -/
theorem ars232Tableau_isDIRKExplicit : ars232Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The implicit part of `ars232Tableau` is stiffly accurate. -/
theorem ars232Tableau_implicit_isStifflyAccurate : ars232Tableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j; fin_cases j <;> rfl

/-- The explicit part of `ars232Tableau` is not stiffly accurate (`â_{22} = 0 ≠ ν = b̂_2`). -/
theorem not_ars232Tableau_explicit_isStifflyAccurate :
    ¬ ars232Tableau.explicit.IsStifflyAccurate := by
  intro h
  have h2 : ars232Tableau.explicit.matrix 2 2 = ars232Tableau.explicit.weights 2 := h 2
  simp only [ars232Tableau_explicit_matrix_apply, ars232Tableau_explicit_weights_apply] at h2
  exact dirk2Nu_ne_zero h2.symm

/-- `ars232Tableau` is not stiffly accurate (its explicit part fails stiff accuracy). -/
theorem not_ars232Tableau_isStifflyAccurate : ¬ ars232Tableau.IsStifflyAccurate :=
  fun h ↦ not_ars232Tableau_explicit_isStifflyAccurate h.2

/-- `ars232Tableau` satisfies the classical and coupled order-2 IMEX Butcher conditions. -/
theorem ars232Tableau_isIMEXOrderTwo : ars232Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes ars232Tableau_hasSharedNodes,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have hw : ars232Tableau.implicit.weights 0 = 0 ∧
      ars232Tableau.implicit.weights 1 = 1 - dirk2Nu ∧
      ars232Tableau.implicit.weights 2 = dirk2Nu ∧
      ars232Tableau.explicit.weights 0 = 0 ∧
      ars232Tableau.explicit.weights 1 = 1 - dirk2Nu ∧
      ars232Tableau.explicit.weights 2 = dirk2Nu := by
    refine ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  have hn : ars232Tableau.implicit.nodes 0 = 0 ∧
      ars232Tableau.implicit.nodes 1 = dirk2Nu ∧ ars232Tableau.implicit.nodes 2 = 1 ∧
      ars232Tableau.explicit.nodes 0 = 0 ∧
      ars232Tableau.explicit.nodes 1 = dirk2Nu ∧ ars232Tableau.explicit.nodes 2 = 1 :=
    ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  simp only [Fin.sum_univ_three, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2,
    hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2]
  refine ⟨⟨by ring, ?_⟩, ⟨by ring, ?_⟩⟩ <;> linear_combination -dirk2Nu_sq

/-- `ars232Tableau` does not satisfy the order-3 IMEX Butcher conditions. -/
theorem not_ars232Tableau_isIMEXOrderThree : ¬ ars232Tableau.IsIMEXOrderThree := by
  intro h
  have h3 := (ButcherTableau.isOrderThree_iff.mp
    ((IMEXButcherTableau.isIMEXOrderThree_iff.mp h).2.1)).2.1
  have hw : ars232Tableau.implicit.weights 0 = 0 ∧
      ars232Tableau.implicit.weights 1 = 1 - dirk2Nu ∧
      ars232Tableau.implicit.weights 2 = dirk2Nu := ⟨by rfl, by rfl, by rfl⟩
  have hn : ars232Tableau.implicit.nodes 0 = 0 ∧
      ars232Tableau.implicit.nodes 1 = dirk2Nu ∧ ars232Tableau.implicit.nodes 2 = 1 :=
    ⟨by rfl, by rfl, by rfl⟩
  simp only [Fin.sum_univ_three, hw.1, hw.2.1, hw.2.2, hn.1, hn.2.1, hn.2.2] at h3
  have hnu : dirk2Nu = 1 / 3 := by
    linear_combination -2 * h3 + (-2 * dirk2Nu - 2) * dirk2Nu_sq
  linarith [dirk2Nu_lt_one_third]

/-- Summary properties of `IMEX(2,3,2)` (`ars232Tableau`). -/
theorem imex232_tableau_properties :
    ars232Tableau.HasSharedNodes ∧ ars232Tableau.IsNodeConsistent ∧
      ars232Tableau.IsDIRKExplicit ∧ ars232Tableau.implicit.IsStifflyAccurate ∧
      ¬ ars232Tableau.IsStifflyAccurate ∧ ars232Tableau.IsIMEXOrderTwo ∧
      ¬ ars232Tableau.IsIMEXOrderThree :=
  ⟨ars232Tableau_hasSharedNodes, ars232Tableau_isNodeConsistent, ars232Tableau_isDIRKExplicit,
    ars232Tableau_implicit_isStifflyAccurate, not_ars232Tableau_isStifflyAccurate,
    ars232Tableau_isIMEXOrderTwo, not_ars232Tableau_isIMEXOrderThree⟩

end ARS232

section ARS343

/-- The 6-digit rounded `IMEX(3,4,3)` tableau with parameter `γ = 0.435867`. -/
noncomputable def ars343ApproxTableau : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 1 => 0.435867 | 2, 1 => 0.282067 | 2, 2 => 0.435867
        | 3, 1 => 1.208497 | 3, 2 => -0.644363 | 3, 3 => 0.435867 | _, _ => 0
      weights := fun i ↦
        match i.1 with | 0 => 0 | 1 => 1.208497 | 2 => -0.644363 | _ => 0.435867
      nodes := fun i ↦
        match i.1 with | 0 => 0 | 1 => 0.435867 | 2 => 0.717933 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => 0.435867 | 2, 0 => 0.321279 | 2, 1 => 0.396654
        | 3, 0 => -0.105858 | 3, 1 => 0.552929 | 3, 2 => 0.552929 | _, _ => 0
      weights := fun i ↦
        match i.1 with | 0 => 0 | 1 => 1.208497 | 2 => -0.644363 | _ => 0.435867
      nodes := fun i ↦
        match i.1 with | 0 => 0 | 1 => 0.435867 | 2 => 0.717933 | _ => 1 }

/-- Definitional unfolding of `ars343ApproxTableau`. -/
lemma ars343ApproxTableau_def :
    ars343ApproxTableau =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => 0.435867 | 2, 1 => 0.282067 | 2, 2 => 0.435867
            | 3, 1 => 1.208497 | 3, 2 => -0.644363 | 3, 3 => 0.435867 | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1.208497 | 2 => -0.644363 | _ => 0.435867,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 0.435867 | 2 => 0.717933 | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => 0.435867 | 2, 0 => 0.321279 | 2, 1 => 0.396654
            | 3, 0 => -0.105858 | 3, 1 => 0.552929 | 3, 2 => 0.552929 | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 1.208497 | 2 => -0.644363 | _ => 0.435867,
          fun i ↦ match i.1 with | 0 => 0 | 1 => 0.435867 | 2 => 0.717933 | _ => 1⟩⟩ := by rfl

@[simp, grind =] lemma ars343ApproxTableau_implicit_matrix_apply (i j : Fin 4) :
    ars343ApproxTableau.implicit.matrix i j =
      match i.1, j.1 with
      | 1, 1 => 0.435867 | 2, 1 => 0.282067 | 2, 2 => 0.435867
      | 3, 1 => 1.208497 | 3, 2 => -0.644363 | 3, 3 => 0.435867 | _, _ => 0 := by rfl

@[simp, grind =] lemma ars343ApproxTableau_implicit_weights_apply (i : Fin 4) :
    ars343ApproxTableau.implicit.weights i =
      match i.1 with | 0 => 0 | 1 => 1.208497 | 2 => -0.644363 | _ => 0.435867 := by rfl

@[simp, grind =] lemma ars343ApproxTableau_implicit_nodes_apply (i : Fin 4) :
    ars343ApproxTableau.implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => 0.435867 | 2 => 0.717933 | _ => 1 := by rfl

@[simp, grind =] lemma ars343ApproxTableau_explicit_matrix_apply (i j : Fin 4) :
    ars343ApproxTableau.explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => 0.435867 | 2, 0 => 0.321279 | 2, 1 => 0.396654
      | 3, 0 => -0.105858 | 3, 1 => 0.552929 | 3, 2 => 0.552929 | _, _ => 0 := by rfl

@[simp, grind =] lemma ars343ApproxTableau_explicit_weights_apply (i : Fin 4) :
    ars343ApproxTableau.explicit.weights i =
      match i.1 with | 0 => 0 | 1 => 1.208497 | 2 => -0.644363 | _ => 0.435867 := by rfl

@[simp, grind =] lemma ars343ApproxTableau_explicit_nodes_apply (i : Fin 4) :
    ars343ApproxTableau.explicit.nodes i =
      match i.1 with | 0 => 0 | 1 => 0.435867 | 2 => 0.717933 | _ => 1 := by rfl

/-- `ars343ApproxTableau` has shared stage nodes `c = ĉ`. -/
theorem ars343ApproxTableau_hasSharedNodes : ars343ApproxTableau.HasSharedNodes := by rfl

/-- `ars343ApproxTableau` is DIRK–explicit. -/
theorem ars343ApproxTableau_isDIRKExplicit : ars343ApproxTableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The implicit DIRK part of `ars343ApproxTableau` is stiffly accurate. -/
theorem ars343ApproxTableau_implicit_isStifflyAccurate :
    ars343ApproxTableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j; fin_cases j <;> rfl

/-- The explicit part of `ars343ApproxTableau` is not stiffly accurate (`â_{33} = 0 ≠ b̂_3`). -/
theorem not_ars343ApproxTableau_explicit_isStifflyAccurate :
    ¬ ars343ApproxTableau.explicit.IsStifflyAccurate := by
  intro h
  have h3 : ars343ApproxTableau.explicit.matrix 3 3 =
      ars343ApproxTableau.explicit.weights 3 := h 3
  simp only [ars343ApproxTableau_explicit_matrix_apply,
    ars343ApproxTableau_explicit_weights_apply] at h3
  norm_num at h3

/-- `ars343ApproxTableau` is not globally stiffly accurate (only its implicit part is). -/
theorem not_ars343ApproxTableau_isStifflyAccurate : ¬ ars343ApproxTableau.IsStifflyAccurate :=
  fun h ↦ not_ars343ApproxTableau_explicit_isStifflyAccurate h.2

/-- The explicit part of `ars343ApproxTableau` is exactly node-consistent. -/
theorem ars343ApproxTableau_explicit_isNodeConsistent :
    ars343ApproxTableau.explicit.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num

/-- All node-consistency and classical/coupled order-3 Butcher residuals of the rounded 6-digit
table `ars343ApproxTableau` are strictly below `10⁻⁵`. -/
theorem ars343ApproxTableau_residuals :
    (∀ i : Fin 4,
      |ars343ApproxTableau.implicit.nodes i -
          ∑ j : Fin 4, ars343ApproxTableau.implicit.matrix i j| < (10 : ℝ) ^ (-5 : ℤ)) ∧
      |(∑ i : Fin 4, ars343ApproxTableau.implicit.weights i) - 1| < (10 : ℝ) ^ (-5 : ℤ) ∧
      |(∑ i : Fin 4, ars343ApproxTableau.implicit.weights i *
          ars343ApproxTableau.implicit.nodes i) - 1 / 2| < (10 : ℝ) ^ (-5 : ℤ) ∧
      |(∑ i : Fin 4, ars343ApproxTableau.implicit.weights i *
          ars343ApproxTableau.implicit.nodes i ^ 2) - 1 / 3| < (10 : ℝ) ^ (-5 : ℤ) ∧
      |(∑ i : Fin 4, ∑ j : Fin 4, ars343ApproxTableau.implicit.weights i *
          ars343ApproxTableau.implicit.matrix i j *
          ars343ApproxTableau.implicit.nodes j) - 1 / 6| < (10 : ℝ) ^ (-5 : ℤ) ∧
      |(∑ i : Fin 4, ∑ j : Fin 4, ars343ApproxTableau.explicit.weights i *
          ars343ApproxTableau.explicit.matrix i j *
          ars343ApproxTableau.explicit.nodes j) - 1 / 6| < (10 : ℝ) ^ (-5 : ℤ) := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]; norm_num
  · rw [Fin.sum_univ_four]; norm_num
  · rw [Fin.sum_univ_four]; norm_num
  · simp only [Fin.sum_univ_four, ars343ApproxTableau_implicit_weights_apply,
      ars343ApproxTableau_implicit_matrix_apply, ars343ApproxTableau_implicit_nodes_apply]
    norm_num
  · simp only [Fin.sum_univ_four, ars343ApproxTableau_explicit_weights_apply,
      ars343ApproxTableau_explicit_matrix_apply, ars343ApproxTableau_explicit_nodes_apply]
    norm_num

/-- Explicit coupling coefficient `â_{21}(a_{31})` ensuring exact 3rd-order accuracy of the
1-parameter `ARS(3,4,3)` family for any `a_{31} : ℝ`. -/
noncomputable def ars343ExpA21 (a31 : ℝ) : ℝ :=
  (1 / 6 - dirk3Nu * a31 * (dirk3Nu + (1 + dirk3Nu) / 2)) / (dirk3Beta2 * dirk3Nu)

/-- Definitional unfolding of `ars343ExpA21`. -/
lemma ars343ExpA21_def (a31 : ℝ) :
    ars343ExpA21 a31 =
      (1 / 6 - dirk3Nu * a31 * (dirk3Nu + (1 + dirk3Nu) / 2)) / (dirk3Beta2 * dirk3Nu) := by
  rfl

private lemma dirk3Nu_sq_bounds :
    (0.43586652150845 : ℝ) ^ 2 < dirk3Nu ^ 2 ∧ dirk3Nu ^ 2 < (0.43586652150846 : ℝ) ^ 2 := by
  have hlo := dirk3Nu_gt
  have hhi := dirk3Nu_lt
  constructor <;> nlinarith

/-- Numerical bounds on `dirk3Beta1`. -/
theorem dirk3Beta1_bounds : (1.2084966 : ℝ) < dirk3Beta1 ∧ dirk3Beta1 < (1.2084967 : ℝ) := by
  rw [dirk3Beta1_def]
  have ⟨hsq_lo, hsq_hi⟩ := dirk3Nu_sq_bounds
  have hlo := dirk3Nu_gt
  have hhi := dirk3Nu_lt
  constructor <;> linarith

/-- Numerical bounds on `dirk3Beta2`. -/
theorem dirk3Beta2_bounds : (-0.6443632 : ℝ) < dirk3Beta2 ∧ dirk3Beta2 < (-0.6443631 : ℝ) := by
  rw [dirk3Beta2_def]
  have ⟨hsq_lo, hsq_hi⟩ := dirk3Nu_sq_bounds
  have hlo := dirk3Nu_gt
  have hhi := dirk3Nu_lt
  constructor <;> linarith

/-- Nonvanishing `dirk3Beta2 ≠ 0`. -/
theorem dirk3Beta2_ne_zero : dirk3Beta2 ≠ 0 := by
  have hlt := dirk3Beta2_bounds.2
  linarith

/-- The 1-parameter exact 3rd-order `ARS(3,4,3)` IMEX-RK family parameterized by `a_{31} : ℝ`,
obtained by padding `dirk3Tableau` with stage `0` on the implicit side and enforcing coupled
order-3 conditions on the explicit side. -/
noncomputable def ars343Family (a31 : ℝ) : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 1 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => dirk3Nu
        | 3, 1 => dirk3Beta1 | 3, 2 => dirk3Beta2 | 3, 3 => dirk3Nu | _, _ => 0
      weights := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu
      nodes := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦
        match i.1, j.1 with
        | 1, 0 => dirk3Nu
        | 2, 0 => (1 + dirk3Nu) / 2 - ars343ExpA21 a31 | 2, 1 => ars343ExpA21 a31
        | 3, 0 => 1 - 2 * a31 | 3, 1 => a31 | 3, 2 => a31 | _, _ => 0
      weights := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu
      nodes := fun i ↦
        match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 }

/-- Definitional unfolding of `ars343Family`. -/
lemma ars343Family_def (a31 : ℝ) :
    ars343Family a31 =
      ⟨⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 1 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => dirk3Nu
            | 3, 1 => dirk3Beta1 | 3, 2 => dirk3Beta2 | 3, 3 => dirk3Nu | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1⟩,
        ⟨Matrix.of fun i j ↦
            match i.1, j.1 with
            | 1, 0 => dirk3Nu
            | 2, 0 => (1 + dirk3Nu) / 2 - ars343ExpA21 a31 | 2, 1 => ars343ExpA21 a31
            | 3, 0 => 1 - 2 * a31 | 3, 1 => a31 | 3, 2 => a31 | _, _ => 0,
          fun i ↦ match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu,
          fun i ↦
            match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1⟩⟩ := by
  rfl

@[simp, grind =] lemma ars343Family_implicit_matrix_apply (a31 : ℝ) (i j : Fin 4) :
    (ars343Family a31).implicit.matrix i j =
      match i.1, j.1 with
      | 1, 1 => dirk3Nu | 2, 1 => (1 - dirk3Nu) / 2 | 2, 2 => dirk3Nu
      | 3, 1 => dirk3Beta1 | 3, 2 => dirk3Beta2 | 3, 3 => dirk3Nu | _, _ => 0 := by rfl

@[simp, grind =] lemma ars343Family_implicit_weights_apply (a31 : ℝ) (i : Fin 4) :
    (ars343Family a31).implicit.weights i =
      match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu := by rfl

@[simp, grind =] lemma ars343Family_implicit_nodes_apply (a31 : ℝ) (i : Fin 4) :
    (ars343Family a31).implicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 := by rfl

@[simp, grind =] lemma ars343Family_explicit_matrix_apply (a31 : ℝ) (i j : Fin 4) :
    (ars343Family a31).explicit.matrix i j =
      match i.1, j.1 with
      | 1, 0 => dirk3Nu
      | 2, 0 => (1 + dirk3Nu) / 2 - ars343ExpA21 a31 | 2, 1 => ars343ExpA21 a31
      | 3, 0 => 1 - 2 * a31 | 3, 1 => a31 | 3, 2 => a31 | _, _ => 0 := by rfl

@[simp, grind =] lemma ars343Family_explicit_weights_apply (a31 : ℝ) (i : Fin 4) :
    (ars343Family a31).explicit.weights i =
      match i.1 with | 0 => 0 | 1 => dirk3Beta1 | 2 => dirk3Beta2 | _ => dirk3Nu := by rfl

@[simp, grind =] lemma ars343Family_explicit_nodes_apply (a31 : ℝ) (i : Fin 4) :
    (ars343Family a31).explicit.nodes i =
      match i.1 with | 0 => 0 | 1 => dirk3Nu | 2 => (1 + dirk3Nu) / 2 | _ => 1 := by rfl

/-- `ars343Family a31` has shared stage nodes `c = ĉ` for every `a31 : ℝ`. -/
theorem ars343Family_hasSharedNodes (a31 : ℝ) : (ars343Family a31).HasSharedNodes := by rfl

/-- `ars343Family a31` is unconditionally node-consistent for every `a31 : ℝ`. -/
theorem ars343Family_isNodeConsistent (a31 : ℝ) : (ars343Family a31).IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ars343Family_hasSharedNodes a31⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_four, dirk3Beta1_def, dirk3Beta2_def] <;> ring

/-- `ars343Family a31` is unconditionally DIRK–explicit for every `a31 : ℝ`. -/
theorem ars343Family_isDIRKExplicit (a31 : ℝ) : (ars343Family a31).IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The implicit DIRK part of `ars343Family a31` is stiffly accurate for every `a31 : ℝ`. -/
theorem ars343Family_implicit_isStifflyAccurate (a31 : ℝ) :
    (ars343Family a31).implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j; fin_cases j <;> rfl

/-- The explicit part of `ars343Family a31` is not stiffly accurate (`â_{33} = 0 ≠ ν = b̂_3`). -/
theorem not_ars343Family_explicit_isStifflyAccurate (a31 : ℝ) :
    ¬ (ars343Family a31).explicit.IsStifflyAccurate := by
  intro h
  have h3 : (ars343Family a31).explicit.matrix 3 3 = (ars343Family a31).explicit.weights 3 := h 3
  change (0 : ℝ) = dirk3Nu at h3
  exact dirk3Nu_ne_zero h3.symm

/-- `ars343Family a31` is not globally stiffly accurate (only its implicit part is). -/
theorem not_ars343Family_isStifflyAccurate (a31 : ℝ) :
    ¬ (ars343Family a31).IsStifflyAccurate :=
  fun h ↦ not_ars343Family_explicit_isStifflyAccurate a31 h.2

/-- `ars343Family a31` satisfies all classical and coupled order-3 IMEX Butcher conditions for
every `a31 : ℝ`. -/
theorem ars343Family_isIMEXOrderThree (a31 : ℝ) : (ars343Family a31).IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes (ars343Family_hasSharedNodes a31),
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  have hpoly := dirk3Nu_poly
  have hval3 : (3 : Fin 4).1 = 3 := by rfl
  have himp :
      (((∑ i : Fin 4, (ars343Family a31).implicit.weights i) = 1 ∧
        (∑ i : Fin 4, (ars343Family a31).implicit.weights i *
          (ars343Family a31).implicit.nodes i) = 1 / 2) ∧
        (∑ i : Fin 4, (ars343Family a31).implicit.weights i *
          (ars343Family a31).implicit.nodes i ^ 2) = 1 / 3 ∧
        (∑ i : Fin 4, ∑ j : Fin 4, (ars343Family a31).implicit.weights i *
          (ars343Family a31).implicit.matrix i j *
          (ars343Family a31).implicit.nodes j) = 1 / 6) := by
    simp only [Fin.sum_univ_four, ars343Family_implicit_weights_apply,
      ars343Family_implicit_nodes_apply, ars343Family_implicit_matrix_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hval3, dirk3Beta1_def, dirk3Beta2_def]
    refine ⟨⟨by ring, ?_⟩, ?_, ?_⟩
    · linear_combination -(1 / 8 : ℝ) * hpoly
    · linear_combination (-(3 / 16 : ℝ) * dirk3Nu + 1 / 48) * hpoly
    · linear_combination (-(3 / 8 : ℝ) * dirk3Nu + 1 / 6) * hpoly
  have hexp_tree :
      (∑ i : Fin 4, ∑ j : Fin 4, (ars343Family a31).explicit.weights i *
        (ars343Family a31).explicit.matrix i j *
        (ars343Family a31).explicit.nodes j) = 1 / 6 := by
    simp only [Fin.sum_univ_four, ars343Family_explicit_weights_apply,
      ars343Family_explicit_matrix_apply, ars343Family_explicit_nodes_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, hval3, ars343ExpA21_def]
    have hb2 : dirk3Beta2 ≠ 0 := dirk3Beta2_ne_zero
    have hnu : dirk3Nu ≠ 0 := dirk3Nu_ne_zero
    field_simp
    ring
  refine ⟨himp, ⟨⟨himp.1.1, himp.1.2⟩, himp.2.1, hexp_tree⟩, hexp_tree, himp.2.2⟩

/-- The exact 3rd-order `ARS(3,4,3)` IMEX-RK tableau with `a_{31} = 552929 / 1000000`. -/
noncomputable def ars343ExactTableau : IMEXButcherTableau 4 :=
  ars343Family (552929 / 1000000)

/-- Definitional unfolding of `ars343ExactTableau`. -/
lemma ars343ExactTableau_def : ars343ExactTableau = ars343Family (552929 / 1000000) := by rfl

@[simp, grind =] lemma ars343ExactTableau_implicit_matrix_apply (i j : Fin 4) :
    ars343ExactTableau.implicit.matrix i j =
      (ars343Family (552929 / 1000000)).implicit.matrix i j := by rfl

@[simp, grind =] lemma ars343ExactTableau_implicit_weights_apply (i : Fin 4) :
    ars343ExactTableau.implicit.weights i =
      (ars343Family (552929 / 1000000)).implicit.weights i := by rfl

@[simp, grind =] lemma ars343ExactTableau_implicit_nodes_apply (i : Fin 4) :
    ars343ExactTableau.implicit.nodes i =
      (ars343Family (552929 / 1000000)).implicit.nodes i := by rfl

@[simp, grind =] lemma ars343ExactTableau_explicit_matrix_apply (i j : Fin 4) :
    ars343ExactTableau.explicit.matrix i j =
      (ars343Family (552929 / 1000000)).explicit.matrix i j := by rfl

@[simp, grind =] lemma ars343ExactTableau_explicit_weights_apply (i : Fin 4) :
    ars343ExactTableau.explicit.weights i =
      (ars343Family (552929 / 1000000)).explicit.weights i := by rfl

@[simp, grind =] lemma ars343ExactTableau_explicit_nodes_apply (i : Fin 4) :
    ars343ExactTableau.explicit.nodes i =
      (ars343Family (552929 / 1000000)).explicit.nodes i := by rfl

/-- `ars343ExactTableau` satisfies all classical and coupled order-3 IMEX Butcher conditions. -/
theorem ars343ExactTableau_isIMEXOrderThree : ars343ExactTableau.IsIMEXOrderThree :=
  ars343Family_isIMEXOrderThree (552929 / 1000000)

/-- Summary properties of `ars343ExactTableau`. -/
theorem ars343ExactTableau_properties :
    ars343ExactTableau.HasSharedNodes ∧ ars343ExactTableau.IsNodeConsistent ∧
      ars343ExactTableau.IsDIRKExplicit ∧ ars343ExactTableau.implicit.IsStifflyAccurate ∧
      ¬ ars343ExactTableau.IsStifflyAccurate ∧ ars343ExactTableau.IsIMEXOrderThree :=
  ⟨ars343Family_hasSharedNodes _, ars343Family_isNodeConsistent _,
    ars343Family_isDIRKExplicit _, ars343Family_implicit_isStifflyAccurate _,
    not_ars343Family_isStifflyAccurate _, ars343ExactTableau_isIMEXOrderThree⟩

private lemma ars343ExpA21_approx_bounds :
    (0.3966535 : ℝ) < ars343ExpA21 (552929 / 1000000) ∧
      ars343ExpA21 (552929 / 1000000) < (0.396655 : ℝ) := by
  rw [ars343ExpA21_def]
  have hnu_lo := dirk3Nu_gt
  have hnu_hi := dirk3Nu_lt
  have ⟨hsq_lo, hsq_hi⟩ := dirk3Nu_sq_bounds
  have ⟨hb2_lo, hb2_hi⟩ := dirk3Beta2_bounds
  have hden_lo : (-0.2808565 : ℝ) < dirk3Beta2 * dirk3Nu := by nlinarith
  have hden_hi : dirk3Beta2 * dirk3Nu < (-0.2808562 : ℝ) := by nlinarith
  have hden_neg : dirk3Beta2 * dirk3Nu < 0 := by linarith
  have hnum_lo : (-0.1114029 : ℝ) <
      1 / 6 - dirk3Nu * (552929 / 1000000) * (dirk3Nu + (1 + dirk3Nu) / 2) := by nlinarith
  have hnum_hi :
      1 / 6 - dirk3Nu * (552929 / 1000000) * (dirk3Nu + (1 + dirk3Nu) / 2) <
        (-0.1114028 : ℝ) := by nlinarith
  have hm1 : (-0.11140275 : ℝ) < (0.3966535 : ℝ) * (dirk3Beta2 * dirk3Nu) :=
    (by norm_num : (-0.11140275 : ℝ) < 0.3966535 * -0.2808565).trans
      (mul_lt_mul_of_pos_left hden_lo (by norm_num))
  have hm2 : (0.396655 : ℝ) * (dirk3Beta2 * dirk3Nu) < (-0.11140295 : ℝ) :=
    (mul_lt_mul_of_pos_left hden_hi (by norm_num)).trans
      (by norm_num : (0.396655 : ℝ) * -0.2808562 < -0.11140295)
  constructor
  · rw [lt_div_iff_of_neg hden_neg]; linarith
  · rw [div_lt_iff_of_neg hden_neg]; linarith

/-- Every entry of the exact 3rd-order tableau `ars343ExactTableau` agrees with the 6-digit
rounded tableau `ars343ApproxTableau` within `2 × 10⁻⁶`. -/
theorem ars343ExactTableau_approx_dist_lt :
    (∀ i j : Fin 4,
      |ars343ExactTableau.implicit.matrix i j - ars343ApproxTableau.implicit.matrix i j| <
        2 * (10 : ℝ) ^ (-6 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.implicit.weights i - ars343ApproxTableau.implicit.weights i| <
          2 * (10 : ℝ) ^ (-6 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.implicit.nodes i - ars343ApproxTableau.implicit.nodes i| <
          2 * (10 : ℝ) ^ (-6 : ℤ)) ∧
      (∀ i j : Fin 4,
        |ars343ExactTableau.explicit.matrix i j - ars343ApproxTableau.explicit.matrix i j| <
          2 * (10 : ℝ) ^ (-6 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.explicit.weights i - ars343ApproxTableau.explicit.weights i| <
          2 * (10 : ℝ) ^ (-6 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.explicit.nodes i - ars343ApproxTableau.explicit.nodes i| <
          2 * (10 : ℝ) ^ (-6 : ℤ)) := by
  have hnu_lo := dirk3Nu_gt
  have hnu_hi := dirk3Nu_lt
  have ⟨hb1_lo, hb1_hi⟩ := dirk3Beta1_bounds
  have ⟨hb2_lo, hb2_hi⟩ := dirk3Beta2_bounds
  have ⟨ha21_lo, ha21_hi⟩ := ars343ExpA21_approx_bounds
  have d_nu : |dirk3Nu - 0.435867| < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  have d_a21_imp : |(1 - dirk3Nu) / 2 - 0.282067| < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  have d_c2 : |(1 + dirk3Nu) / 2 - 0.717933| < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  have d_b1 : |dirk3Beta1 - 1.208497| < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  have d_b2 : |dirk3Beta2 - (-0.644363)| < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  have d_a21 :
      |ars343ExpA21 (552929 / 1000000) - 0.396654| < 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  have d_a20 :
      |(1 + dirk3Nu) / 2 - ars343ExpA21 (552929 / 1000000) - 0.321279| <
        2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [abs_lt]; constructor <;> norm_num <;> linarith
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [ars343ExactTableau_implicit_matrix_apply, ars343Family_implicit_matrix_apply,
      ars343ApproxTableau_implicit_matrix_apply]
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | (norm_num; done) | exact d_nu | exact d_a21_imp | exact d_b1 | exact d_b2
  · rw [ars343ExactTableau_implicit_weights_apply, ars343Family_implicit_weights_apply,
      ars343ApproxTableau_implicit_weights_apply]
    fin_cases i <;> dsimp only <;>
      first | (norm_num; done) | exact d_b1 | exact d_b2 | exact d_nu
  · rw [ars343ExactTableau_implicit_nodes_apply, ars343Family_implicit_nodes_apply,
      ars343ApproxTableau_implicit_nodes_apply]
    fin_cases i <;> dsimp only <;> first | (norm_num; done) | exact d_nu | exact d_c2
  · rw [ars343ExactTableau_explicit_matrix_apply, ars343Family_explicit_matrix_apply,
      ars343ApproxTableau_explicit_matrix_apply]
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | (norm_num; done) | exact d_nu | exact d_a20 | exact d_a21
  · rw [ars343ExactTableau_explicit_weights_apply, ars343Family_explicit_weights_apply,
      ars343ApproxTableau_explicit_weights_apply]
    fin_cases i <;> dsimp only <;>
      first | (norm_num; done) | exact d_b1 | exact d_b2 | exact d_nu
  · rw [ars343ExactTableau_explicit_nodes_apply, ars343Family_explicit_nodes_apply,
      ars343ApproxTableau_explicit_nodes_apply]
    fin_cases i <;> dsimp only <;> first | (norm_num; done) | exact d_nu | exact d_c2

/-- Every entry of `ars343ExactTableau` agrees with `ars343ApproxTableau` within `10⁻⁵`. -/
theorem ars343ExactTableau_approx_dist_lt_1e5 :
    (∀ i j : Fin 4,
      |ars343ExactTableau.implicit.matrix i j - ars343ApproxTableau.implicit.matrix i j| <
        (10 : ℝ) ^ (-5 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.implicit.weights i - ars343ApproxTableau.implicit.weights i| <
          (10 : ℝ) ^ (-5 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.implicit.nodes i - ars343ApproxTableau.implicit.nodes i| <
          (10 : ℝ) ^ (-5 : ℤ)) ∧
      (∀ i j : Fin 4,
        |ars343ExactTableau.explicit.matrix i j - ars343ApproxTableau.explicit.matrix i j| <
          (10 : ℝ) ^ (-5 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.explicit.weights i - ars343ApproxTableau.explicit.weights i| <
          (10 : ℝ) ^ (-5 : ℤ)) ∧
      (∀ i : Fin 4,
        |ars343ExactTableau.explicit.nodes i - ars343ApproxTableau.explicit.nodes i| <
          (10 : ℝ) ^ (-5 : ℤ)) := by
  have h := ars343ExactTableau_approx_dist_lt
  have hlt : (2 * (10 : ℝ) ^ (-6 : ℤ)) < (10 : ℝ) ^ (-5 : ℤ) := by norm_num
  exact ⟨fun i j ↦ (h.1 i j).trans hlt, fun i ↦ (h.2.1 i).trans hlt,
    fun i ↦ (h.2.2.1 i).trans hlt, fun i j ↦ (h.2.2.2.1 i j).trans hlt,
    fun i ↦ (h.2.2.2.2.1 i).trans hlt, fun i ↦ (h.2.2.2.2.2 i).trans hlt⟩

end ARS343

end Papers.arxiv_2204_03682
