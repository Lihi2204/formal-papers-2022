module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Thorsten Koch, Felipe Serrano,
   Michael Winkler, "Adaptive Cut Selection in Mixed-Integer Linear Programming",
   arXiv:2202.10962v3, https://arxiv.org/abs/2202.10962. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.CutSelection

import Mathlib.Tactic.Linter.Lint

/-!
# Parametric MILP Family, Candidate Cuts, Score Identities, and Parameter Region

Definitions and foundational identities for Section 3 (`Motivating Adaptive Cut Selection`),
Appendix A (`Proof of Theorem 3.1`), and Appendix B (`Functions of Appendix A`) of Mark Turner,
Thorsten Koch, Felipe Serrano, and Michael Winkler, *Adaptive Cut Selection in Mixed-Integer Linear
Programming* (`main.tex`, `arXiv:2202.10962v3`).

## Main declarations

- **Parametric MILP `P(a, d)`**: `mipObj`, `mipMatrix`, `mipRhs`, `mipLower`, `mipUpper`,
  `mipIntVars`, `mipInstance`, `mipInstance_inj_iff`, `mem_mipInstance_lpFeasibleSet_iff`,
  `mem_mipInstance_intFeasibleSet_iff`, `mipInstance_lpFeasibleSet_indep`,
  `mipInstance_intFeasibleSet_indep`.
- **Vertices, cuts & truncated vertex sets**: `v000`, `v100`, `v110`, `vFrac`, `lpVertices`,
  `lpVerticesFinset`, `intVertices`, `goodCut`, `intSupCut`, `objParalCut`, `deepObjParalCut`,
  `IsValidEpsSeq`, `eps_lt_one_tenth_of_isValidEpsSeq`, `exists_isValidEpsSeq`, `gcFracVertex`,
  `goodCutVertices`, `iscVertex1`–`iscVertex3`, `intSupCutVertices`, `opcVertex1`–`opcVertex3`,
  `objParalCutVertices`.
- **Score identities & parameter region**: `integerSupport_goodCut`, `integerSupport_intSupCut`,
  `integerSupport_objParalCut`, `objectiveParallelism_goodCut`, `objectiveParallelism_intSupCut`,
  `objectiveParallelism_objParalCut`, `goodCutRegion`, `goodCutLambdaSet`, `maxA`,
  `lambdaLb1`–`lambdaLb7`, `lambdaLb`, `lambdaUb1`–`lambdaUb4`, `lambdaUb`, `shiftedMaxA`,
  `reverseShiftedMaxA`, `lambdaInterval`.

## Source correspondence

- `main.tex` (`arXiv:2202.10962v3`): Appendix A (`lines 682–818`, Equations (19)–(24), (27),
  and (28)–(36)) and Appendix B (`lines 1001–1030`; on `line 1016`, the auxiliary polynomial
  referenced as `λ_{lb}(a, d)_6` in the denominator of `λ_{lb}(a, d)` on `line 1020` is typeset
  with the macro `λ_{ub}(a, d)_6` and is named `lambdaLb6` here).
-/

public section

namespace Papers.arxiv_2202_10962

open Optimization

/-! ### 1. Parametric MILP P(a, d) -/

section ParametricMILP

/-- Objective vector `c = (1, -(10 + d), -a)` of the parametric MILP `P(a, d)`. -/
@[nolint defsWithUnderscore]
def mipObj (a d : ℝ) : Fin 3 → ℝ := ![1, -(10 + d), -a]
lemma mipObj_def (a d : ℝ) : mipObj a d = ![1, -(10 + d), -a] := by rfl
@[simp, grind =] lemma mipObj_zero (a d : ℝ) : mipObj a d 0 = 1 := by rfl
@[simp, grind =] lemma mipObj_one (a d : ℝ) : mipObj a d 1 = -(10 + d) := by rfl
@[simp, grind =] lemma mipObj_two (a d : ℝ) : mipObj a d 2 = -a := by rfl

/-- Constraint matrix `A : Matrix (Fin 4) (Fin 3) ℝ` of the parametric MILP `P(a, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def mipMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i ↦ match i with
    | 0 => ![0, -(1 / 2), 3] | 1 => ![0, 0, -1]
    | 2 => ![-(1 / 2), 1 / 2, -(7 / 2)] | 3 => ![1 / 2, 0, 3 / 2]
lemma mipMatrix_def : mipMatrix = Matrix.of fun i ↦ match i with
    | 0 => ![0, -(1 / 2), 3] | 1 => ![0, 0, -1]
    | 2 => ![-(1 / 2), 1 / 2, -(7 / 2)] | 3 => ![1 / 2, 0, 3 / 2] := by rfl
@[simp, grind =] lemma mipMatrix_row_zero : mipMatrix 0 = ![0, -(1 / 2), 3] := by rfl
@[simp, grind =] lemma mipMatrix_row_one : mipMatrix 1 = ![0, 0, -1] := by rfl
@[simp, grind =] lemma mipMatrix_row_two : mipMatrix 2 = ![-(1 / 2), 1 / 2, -(7 / 2)] := by rfl
@[simp, grind =] lemma mipMatrix_row_three : mipMatrix 3 = ![1 / 2, 0, 3 / 2] := by rfl

/-- Right-hand side vector `b = (0, 0, 0, 1 / 2)` of the linear constraints of `P(a, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def mipRhs : Fin 4 → ℝ := ![0, 0, 0, 1 / 2]
lemma mipRhs_def : mipRhs = ![0, 0, 0, 1 / 2] := by rfl
@[simp, grind =] lemma mipRhs_zero : mipRhs 0 = 0 := by rfl
@[simp, grind =] lemma mipRhs_one : mipRhs 1 = 0 := by rfl
@[simp, grind =] lemma mipRhs_two : mipRhs 2 = 0 := by rfl
@[simp, grind =] lemma mipRhs_three : mipRhs 3 = 1 / 2 := by rfl

/-- Extended-real lower bounds `(⊥, ⊥, 0)` for `x₁, x₂ ∈ ℝ`, `x₃ ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def mipLower : Fin 3 → EReal := ![⊥, ⊥, 0]
lemma mipLower_def : mipLower = ![⊥, ⊥, 0] := by rfl
@[simp, grind =] lemma mipLower_zero : mipLower 0 = ⊥ := by rfl
@[simp, grind =] lemma mipLower_one : mipLower 1 = ⊥ := by rfl
@[simp, grind =] lemma mipLower_two : mipLower 2 = 0 := by rfl

/-- Extended-real upper bounds `(⊤, ⊤, 1)` for `x₁, x₂ ∈ ℝ`, `x₃ ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def mipUpper : Fin 3 → EReal := ![⊤, ⊤, 1]
lemma mipUpper_def : mipUpper = ![⊤, ⊤, 1] := by rfl
@[simp, grind =] lemma mipUpper_zero : mipUpper 0 = ⊤ := by rfl
@[simp, grind =] lemma mipUpper_one : mipUpper 1 = ⊤ := by rfl
@[simp, grind =] lemma mipUpper_two : mipUpper 2 = 1 := by rfl

/-- Integer-constrained coordinate indices `{0, 2}` (`x₁ ∈ ℤ`, `x₃ ∈ {0, 1}`). -/
@[nolint defsWithUnderscore]
def mipIntVars : Set (Fin 3) := {0, 2}
lemma mipIntVars_def : mipIntVars = {0, 2} := by rfl
@[simp, grind =] lemma mem_mipIntVars_iff (i : Fin 3) :
    i ∈ mipIntVars ↔ i = 0 ∨ i = 2 := by rfl

/-- The parametric mixed-integer linear program `P(a, d)` (`a ≥ 0`, `d ∈ [0, 1]`). -/
@[nolint defsWithUnderscore]
noncomputable def mipInstance (a d : ℝ) : MixedIntegerLP (Fin 4) (Fin 3) :=
  ⟨mipObj a d, mipMatrix, mipRhs, mipLower, mipUpper, mipIntVars⟩
lemma mipInstance_def (a d : ℝ) :
    mipInstance a d = ⟨mipObj a d, mipMatrix, mipRhs, mipLower, mipUpper, mipIntVars⟩ := by rfl
@[simp, grind =] lemma mipInstance_obj (a d : ℝ) : (mipInstance a d).obj = mipObj a d := by rfl
@[simp, grind =] lemma mipInstance_A (a d : ℝ) : (mipInstance a d).A = mipMatrix := by rfl
@[simp, grind =] lemma mipInstance_b (a d : ℝ) : (mipInstance a d).b = mipRhs := by rfl
@[simp, grind =] lemma mipInstance_lower (a d : ℝ) : (mipInstance a d).lower = mipLower := by rfl
@[simp, grind =] lemma mipInstance_upper (a d : ℝ) : (mipInstance a d).upper = mipUpper := by rfl
@[simp, grind =] lemma mipInstance_intVars (a d : ℝ) :
    (mipInstance a d).intVars = mipIntVars := by rfl

/-- Distinct parameter pairs `(a, d)` define distinct MILP instances `mipInstance a d`. -/
@[simp, grind =] theorem mipInstance_inj_iff {a₁ d₁ a₂ d₂ : ℝ} :
    mipInstance a₁ d₁ = mipInstance a₂ d₂ ↔ a₁ = a₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hd⟩ ↦ by rw [ha, hd]⟩
  have hobj := congrArg MixedIntegerLP.obj h
  have h1 := congrFun hobj 1
  have h2 := congrFun hobj 2
  simp only [mipInstance_obj, mipObj_one, mipObj_two] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma forall_fin_four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3⟩
private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

/-- Coordinate characterization of `(mipInstance a d).lpFeasibleSet`. -/
theorem mem_mipInstance_lpFeasibleSet_iff (a d : ℝ) (x : Fin 3 → ℝ) :
    x ∈ (mipInstance a d).lpFeasibleSet ↔
      -(1 / 2) * x 1 + 3 * x 2 ≤ 0 ∧ -x 2 ≤ 0 ∧
        -(1 / 2) * x 0 + (1 / 2) * x 1 - (7 / 2) * x 2 ≤ 0 ∧
        (1 / 2) * x 0 + (3 / 2) * x 2 ≤ 1 / 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 := by
  rw [MixedIntegerLP.mem_lpFeasibleSet_iff, Pi.le_def, forall_fin_four, forall_fin_three]
  simp only [mipInstance_A, mipInstance_b, mipInstance_lower, mipInstance_upper,
    mipMatrix_row_zero, mipMatrix_row_one, mipMatrix_row_two, mipMatrix_row_three,
    mipRhs_zero, mipRhs_one, mipRhs_two, mipRhs_three, mipLower_zero, mipLower_one, mipLower_two,
    mipUpper_zero, mipUpper_one, mipUpper_two, bot_le, le_top, true_and, ← EReal.coe_zero,
    ← EReal.coe_one, EReal.coe_le_coe_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨fun ⟨⟨h0, h1, h2, h3⟩, hl, hu⟩ ↦
      ⟨by linarith, by linarith, by linarith, by linarith, hl, hu⟩,
    fun ⟨h0, h1, h2, h3, hl, hu⟩ ↦ ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, hl, hu⟩⟩

/-- The LP relaxation feasible set of `mipInstance a d` is independent of `(a, d)`. -/
theorem mipInstance_lpFeasibleSet_indep (a d a' d' : ℝ) :
    (mipInstance a d).lpFeasibleSet = (mipInstance a' d').lpFeasibleSet := by
  ext x; simp only [mem_mipInstance_lpFeasibleSet_iff]

/-- Coordinate characterization of `(mipInstance a d).intFeasibleSet`. -/
theorem mem_mipInstance_intFeasibleSet_iff (a d : ℝ) (x : Fin 3 → ℝ) :
    x ∈ (mipInstance a d).intFeasibleSet ↔
      -(1 / 2) * x 1 + 3 * x 2 ≤ 0 ∧ -x 2 ≤ 0 ∧
        -(1 / 2) * x 0 + (1 / 2) * x 1 - (7 / 2) * x 2 ≤ 0 ∧
        (1 / 2) * x 0 + (3 / 2) * x 2 ≤ 1 / 2 ∧
        (∃ z : ℤ, (z : ℝ) = x 0) ∧ (x 2 = 0 ∨ x 2 = 1) := by
  rw [MixedIntegerLP.mem_intFeasibleSet_iff, mem_mipInstance_lpFeasibleSet_iff,
    mem_mixedIntPoints_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, hl2, hu2⟩, hint⟩
    obtain ⟨z, hz⟩ := hint 2 (by simp)
    have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ hl2)
    have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ hu2)
    have hx2 : x 2 = 0 ∨ x 2 = 1 := by
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simpa using hz.symm
    exact ⟨h0, h1, h2, h3, hint 0 (by simp), hx2⟩
  · rintro ⟨h0, h1, h2, h3, hx0, hx2⟩
    refine ⟨⟨h0, h1, h2, h3, by rcases hx2 with h | h <;> norm_num [h],
      by rcases hx2 with h | h <;> norm_num [h]⟩, fun i hi ↦ ?_⟩
    simp only [mipInstance_intVars, mem_mipIntVars_iff] at hi
    rcases hi with rfl | rfl
    · exact hx0
    · rcases hx2 with h | h <;> [exact ⟨0, by norm_num [h]⟩; exact ⟨1, by norm_num [h]⟩]

/-- The mixed-integer feasible set of `mipInstance a d` is independent of `(a, d)`. -/
theorem mipInstance_intFeasibleSet_indep (a d a' d' : ℝ) :
    (mipInstance a d).intFeasibleSet = (mipInstance a' d').intFeasibleSet := by
  ext x; simp only [mem_mipInstance_intFeasibleSet_iff]

end ParametricMILP

/-! ### 2. LP relaxation vertices and extreme integer points -/

section Vertices

/-- Origin integer vertex `(0, 0, 0)`. -/
@[nolint defsWithUnderscore]
def v000 : Fin 3 → ℝ := ![0, 0, 0]
lemma v000_def : v000 = ![0, 0, 0] := by rfl
@[simp, grind =] lemma v000_zero : v000 0 = 0 := by rfl
@[simp, grind =] lemma v000_one : v000 1 = 0 := by rfl
@[simp, grind =] lemma v000_two : v000 2 = 0 := by rfl
/-- Integer vertex `(1, 0, 0)`. -/
@[nolint defsWithUnderscore]
def v100 : Fin 3 → ℝ := ![1, 0, 0]
lemma v100_def : v100 = ![1, 0, 0] := by rfl
@[simp, grind =] lemma v100_zero : v100 0 = 1 := by rfl
@[simp, grind =] lemma v100_one : v100 1 = 0 := by rfl
@[simp, grind =] lemma v100_two : v100 2 = 0 := by rfl
/-- Integer vertex `(1, 1, 0)`. -/
@[nolint defsWithUnderscore]
def v110 : Fin 3 → ℝ := ![1, 1, 0]
lemma v110_def : v110 = ![1, 1, 0] := by rfl
@[simp, grind =] lemma v110_zero : v110 0 = 1 := by rfl
@[simp, grind =] lemma v110_one : v110 1 = 1 := by rfl
@[simp, grind =] lemma v110_two : v110 2 = 0 := by rfl
/-- Fractional LP relaxation vertex `(-1 / 2, 3, 1 / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def vFrac : Fin 3 → ℝ := ![-(1 / 2), 3, 1 / 2]
lemma vFrac_def : vFrac = ![-(1 / 2), 3, 1 / 2] := by rfl
@[simp, grind =] lemma vFrac_zero : vFrac 0 = -(1 / 2) := by rfl
@[simp, grind =] lemma vFrac_one : vFrac 1 = 3 := by rfl
@[simp, grind =] lemma vFrac_two : vFrac 2 = 1 / 2 := by rfl

/-- Finite vertex set `{v000, v100, v110, vFrac}` of the LP relaxation 3-simplex. -/
@[nolint defsWithUnderscore]
noncomputable def lpVerticesFinset : Finset (Fin 3 → ℝ) := by
  classical exact {v000, v100, v110, vFrac}
lemma lpVerticesFinset_def :
    lpVerticesFinset = by classical exact {v000, v100, v110, vFrac} := by rfl
@[simp, grind =] lemma mem_lpVerticesFinset_iff (x : Fin 3 → ℝ) :
    x ∈ lpVerticesFinset ↔ x = v000 ∨ x = v100 ∨ x = v110 ∨ x = vFrac := by
  classical simp [lpVerticesFinset]
/-- Vertex set `X = {(0,0,0), (1,0,0), (1,1,0), (-1/2, 3, 1/2)}` of the LP relaxation. -/
@[nolint defsWithUnderscore]
noncomputable def lpVertices : Set (Fin 3 → ℝ) := {v000, v100, v110, vFrac}
lemma lpVertices_def : lpVertices = {v000, v100, v110, vFrac} := by rfl
@[simp, grind =] lemma mem_lpVertices_iff (x : Fin 3 → ℝ) :
    x ∈ lpVertices ↔ x = v000 ∨ x = v100 ∨ x = v110 ∨ x = vFrac := by simp [lpVertices]
lemma coe_lpVerticesFinset : (lpVerticesFinset : Set (Fin 3 → ℝ)) = lpVertices := by ext x; simp
/-- Extreme integer vertex set `I_X = {(0,0,0), (1,0,0), (1,1,0)}`. -/
@[nolint defsWithUnderscore]
def intVertices : Set (Fin 3 → ℝ) := {v000, v100, v110}
lemma intVertices_def : intVertices = {v000, v100, v110} := by rfl
@[simp, grind =] lemma mem_intVertices_iff (x : Fin 3 → ℝ) :
    x ∈ intVertices ↔ x = v000 ∨ x = v100 ∨ x = v110 := by simp [intVertices]

end Vertices

/-! ### 3. Candidate cuts and shift sequences -/

section CandidateCuts

/-- The good cut `-10 x₁ + 10 x₂ + x₃ ≤ 0`. -/
@[nolint defsWithUnderscore]
def goodCut : LinearCut (Fin 3) := ⟨![-10, 10, 1], 0⟩
lemma goodCut_def : goodCut = ⟨![-10, 10, 1], 0⟩ := by rfl
@[simp, grind =] lemma goodCut_coeff_zero : goodCut.coeff 0 = -10 := by rfl
@[simp, grind =] lemma goodCut_coeff_one : goodCut.coeff 1 = 10 := by rfl
@[simp, grind =] lemma goodCut_coeff_two : goodCut.coeff 2 = 1 := by rfl
@[simp, grind =] lemma goodCut_rhs : goodCut.rhs = 0 := by rfl
/-- The integer-support cut `-x₁ + x₃ ≤ 1 - ε`. -/
@[nolint defsWithUnderscore]
def intSupCut (ε : ℝ) : LinearCut (Fin 3) := ⟨![-1, 0, 1], 1 - ε⟩
lemma intSupCut_def (ε : ℝ) : intSupCut ε = ⟨![-1, 0, 1], 1 - ε⟩ := by rfl
@[simp, grind =] lemma intSupCut_coeff_zero (ε : ℝ) : (intSupCut ε).coeff 0 = -1 := by rfl
@[simp, grind =] lemma intSupCut_coeff_one (ε : ℝ) : (intSupCut ε).coeff 1 = 0 := by rfl
@[simp, grind =] lemma intSupCut_coeff_two (ε : ℝ) : (intSupCut ε).coeff 2 = 1 := by rfl
@[simp, grind =] lemma intSupCut_rhs (ε : ℝ) : (intSupCut ε).rhs = 1 - ε := by rfl
/-- The objective-parallelism cut `-x₁ + 10 x₂ ≤ 61 / 2 - ε`. -/
@[nolint defsWithUnderscore]
noncomputable def objParalCut (ε : ℝ) : LinearCut (Fin 3) := ⟨![-1, 10, 0], 61 / 2 - ε⟩
lemma objParalCut_def (ε : ℝ) : objParalCut ε = ⟨![-1, 10, 0], 61 / 2 - ε⟩ := by rfl
@[simp, grind =] lemma objParalCut_coeff_zero (ε : ℝ) : (objParalCut ε).coeff 0 = -1 := by rfl
@[simp, grind =] lemma objParalCut_coeff_one (ε : ℝ) : (objParalCut ε).coeff 1 = 10 := by rfl
@[simp, grind =] lemma objParalCut_coeff_two (ε : ℝ) : (objParalCut ε).coeff 2 = 0 := by rfl
@[simp, grind =] lemma objParalCut_rhs (ε : ℝ) : (objParalCut ε).rhs = 61 / 2 - ε := by rfl
/-- The deeper objective-parallelism cut `-x₁ + 10 x₂ ≤ 61 / 2 - 31 ε`. -/
@[nolint defsWithUnderscore]
noncomputable def deepObjParalCut (ε : ℝ) : LinearCut (Fin 3) := objParalCut (31 * ε)
lemma deepObjParalCut_def (ε : ℝ) : deepObjParalCut ε = objParalCut (31 * ε) := by rfl
@[simp, grind =] lemma deepObjParalCut_coeff_zero (ε : ℝ) :
    (deepObjParalCut ε).coeff 0 = -1 := by rfl
@[simp, grind =] lemma deepObjParalCut_coeff_one (ε : ℝ) :
    (deepObjParalCut ε).coeff 1 = 10 := by rfl
@[simp, grind =] lemma deepObjParalCut_coeff_two (ε : ℝ) :
    (deepObjParalCut ε).coeff 2 = 0 := by rfl
@[simp, grind =] lemma deepObjParalCut_rhs (ε : ℝ) :
    (deepObjParalCut ε).rhs = 61 / 2 - 31 * ε := by rfl

/-- Admissibility predicate for shift sequences `ε : ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
def IsValidEpsSeq (eps : ℕ → ℝ) : Prop :=
  (∀ n, 0 < eps n) ∧ StrictMono eps ∧ Filter.Tendsto eps Filter.atTop (nhds (1 / 10))
lemma isValidEpsSeq_def (eps : ℕ → ℝ) : IsValidEpsSeq eps =
    ((∀ n, 0 < eps n) ∧ StrictMono eps ∧ Filter.Tendsto eps Filter.atTop (nhds (1 / 10))) := by rfl
@[simp, grind =] lemma isValidEpsSeq_iff (eps : ℕ → ℝ) : IsValidEpsSeq eps ↔
    (∀ n, 0 < eps n) ∧ StrictMono eps ∧ Filter.Tendsto eps Filter.atTop (nhds (1 / 10)) := by rfl

lemma IsValidEpsSeq.pos {eps : ℕ → ℝ} (h : IsValidEpsSeq eps) (n : ℕ) : 0 < eps n :=
  ((isValidEpsSeq_iff eps).mp h).1 n
lemma IsValidEpsSeq.strictMono {eps : ℕ → ℝ} (h : IsValidEpsSeq eps) : StrictMono eps :=
  ((isValidEpsSeq_iff eps).mp h).2.1
lemma IsValidEpsSeq.tendsto {eps : ℕ → ℝ} (h : IsValidEpsSeq eps) :
    Filter.Tendsto eps Filter.atTop (nhds (1 / 10)) :=
  ((isValidEpsSeq_iff eps).mp h).2.2

/-- Every term of an admissible shift sequence `ε` satisfies `ε n < 1 / 10`. -/
theorem eps_lt_one_tenth_of_isValidEpsSeq {eps : ℕ → ℝ} (h : IsValidEpsSeq eps) (n : ℕ) :
    eps n < 1 / 10 :=
  lt_of_lt_of_le (h.strictMono (Nat.lt_succ_self n))
    (ge_of_tendsto h.tendsto
      (Filter.eventually_atTop.mpr ⟨n + 1, fun _ hm ↦ h.strictMono.monotone hm⟩))

/-- Non-vacuity witness: there exists an admissible shift sequence `ε : ℕ → ℝ`. -/
theorem exists_isValidEpsSeq : ∃ eps : ℕ → ℝ, IsValidEpsSeq eps := by
  refine ⟨fun n ↦ (1 : ℝ) / 10 - 1 / (10 * ((n : ℝ) + 2)), ?_⟩
  rw [isValidEpsSeq_iff]
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_, ?_⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [one_div_lt_one_div_of_lt (by norm_num) (by linarith : (10 : ℝ) < 10 * ((n : ℝ) + 2))]
  · have hmn' : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    linarith [one_div_lt_one_div_of_lt (by positivity)
      (by linarith : 10 * ((m : ℝ) + 2) < 10 * ((n : ℝ) + 2))]
  · have h_add : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    simpa only [one_div, mul_inv_rev, Function.comp_apply, zero_mul, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp h_add).mul_const ((10 : ℝ)⁻¹))

end CandidateCuts

/-! ### 4. Truncated vertex sets -/

section TruncatedVertices

/-- Fractional vertex `(61 / 91, 60 / 91, 10 / 91)` introduced by applying `goodCut`. -/
@[nolint defsWithUnderscore]
noncomputable def gcFracVertex : Fin 3 → ℝ := ![61 / 91, 60 / 91, 10 / 91]
lemma gcFracVertex_def : gcFracVertex = ![61 / 91, 60 / 91, 10 / 91] := by rfl
@[simp, grind =] lemma gcFracVertex_zero : gcFracVertex 0 = 61 / 91 := by rfl
@[simp, grind =] lemma gcFracVertex_one : gcFracVertex 1 = 60 / 91 := by rfl
@[simp, grind =] lemma gcFracVertex_two : gcFracVertex 2 = 10 / 91 := by rfl
/-- Vertex set `GC_X = I_X ∪ {(61 / 91, 60 / 91, 10 / 91)}` after applying `goodCut`. -/
@[nolint defsWithUnderscore]
noncomputable def goodCutVertices : Set (Fin 3 → ℝ) := intVertices ∪ {gcFracVertex}
lemma goodCutVertices_def : goodCutVertices = intVertices ∪ {gcFracVertex} := by rfl
@[simp, grind =] lemma mem_goodCutVertices_iff (x : Fin 3 → ℝ) :
    x ∈ goodCutVertices ↔ x = v000 ∨ x = v100 ∨ x = v110 ∨ x = gcFracVertex := by
  simp [goodCutVertices]; tauto
/-- First new vertex of `intSupCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def iscVertex1 (ε : ℝ) : Fin 3 → ℝ :=
  ![-(1 / 2) + 3 * ε / 4, 3 - 3 * ε / 2, 1 / 2 - ε / 4]
lemma iscVertex1_def (ε : ℝ) :
    iscVertex1 ε = ![-(1 / 2) + 3 * ε / 4, 3 - 3 * ε / 2, 1 / 2 - ε / 4] := by rfl
@[simp, grind =] lemma iscVertex1_zero (ε : ℝ) : iscVertex1 ε 0 = -(1 / 2) + 3 * ε / 4 := by rfl
@[simp, grind =] lemma iscVertex1_one (ε : ℝ) : iscVertex1 ε 1 = 3 - 3 * ε / 2 := by rfl
@[simp, grind =] lemma iscVertex1_two (ε : ℝ) : iscVertex1 ε 2 = 1 / 2 - ε / 4 := by rfl
/-- Second new vertex of `intSupCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def iscVertex2 (ε : ℝ) : Fin 3 → ℝ := ![-(1 / 2) + 3 * ε / 4, 3 - ε, 1 / 2 - ε / 4]
lemma iscVertex2_def (ε : ℝ) :
    iscVertex2 ε = ![-(1 / 2) + 3 * ε / 4, 3 - ε, 1 / 2 - ε / 4] := by rfl
@[simp, grind =] lemma iscVertex2_zero (ε : ℝ) : iscVertex2 ε 0 = -(1 / 2) + 3 * ε / 4 := by rfl
@[simp, grind =] lemma iscVertex2_one (ε : ℝ) : iscVertex2 ε 1 = 3 - ε := by rfl
@[simp, grind =] lemma iscVertex2_two (ε : ℝ) : iscVertex2 ε 2 = 1 / 2 - ε / 4 := by rfl
/-- Third new vertex of `intSupCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def iscVertex3 (ε : ℝ) : Fin 3 → ℝ := ![-(1 / 2) + ε / 2, 3 - 3 * ε, 1 / 2 - ε / 2]
lemma iscVertex3_def (ε : ℝ) :
    iscVertex3 ε = ![-(1 / 2) + ε / 2, 3 - 3 * ε, 1 / 2 - ε / 2] := by rfl
@[simp, grind =] lemma iscVertex3_zero (ε : ℝ) : iscVertex3 ε 0 = -(1 / 2) + ε / 2 := by rfl
@[simp, grind =] lemma iscVertex3_one (ε : ℝ) : iscVertex3 ε 1 = 3 - 3 * ε := by rfl
@[simp, grind =] lemma iscVertex3_two (ε : ℝ) : iscVertex3 ε 2 = 1 / 2 - ε / 2 := by rfl
/-- Vertex set `ISC^ε_X` after applying `intSupCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def intSupCutVertices (ε : ℝ) : Set (Fin 3 → ℝ) :=
  intVertices ∪ {iscVertex1 ε, iscVertex2 ε, iscVertex3 ε}
lemma intSupCutVertices_def (ε : ℝ) :
    intSupCutVertices ε = intVertices ∪ {iscVertex1 ε, iscVertex2 ε, iscVertex3 ε} := by rfl
@[simp, grind =] lemma mem_intSupCutVertices_iff (ε : ℝ) (x : Fin 3 → ℝ) :
    x ∈ intSupCutVertices ε ↔ x = v000 ∨ x = v100 ∨ x = v110 ∨
      x = iscVertex1 ε ∨ x = iscVertex2 ε ∨ x = iscVertex3 ε := by
  simp [intSupCutVertices]; tauto
/-- First new vertex of `objParalCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def opcVertex1 (ε : ℝ) : Fin 3 → ℝ :=
  ![-(1 / 2) + ε / 21, 3 - 2 * ε / 21, 1 / 2 - ε / 63]
lemma opcVertex1_def (ε : ℝ) :
    opcVertex1 ε = ![-(1 / 2) + ε / 21, 3 - 2 * ε / 21, 1 / 2 - ε / 63] := by rfl
@[simp, grind =] lemma opcVertex1_zero (ε : ℝ) : opcVertex1 ε 0 = -(1 / 2) + ε / 21 := by rfl
@[simp, grind =] lemma opcVertex1_one (ε : ℝ) : opcVertex1 ε 1 = 3 - 2 * ε / 21 := by rfl
@[simp, grind =] lemma opcVertex1_two (ε : ℝ) : opcVertex1 ε 2 = 1 / 2 - ε / 63 := by rfl
/-- Second new vertex of `objParalCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def opcVertex2 (ε : ℝ) : Fin 3 → ℝ :=
  ![-(1 / 2) + 3 * ε / 43, 3 - 4 * ε / 43, 1 / 2 - ε / 43]
lemma opcVertex2_def (ε : ℝ) :
    opcVertex2 ε = ![-(1 / 2) + 3 * ε / 43, 3 - 4 * ε / 43, 1 / 2 - ε / 43] := by rfl
@[simp, grind =] lemma opcVertex2_zero (ε : ℝ) : opcVertex2 ε 0 = -(1 / 2) + 3 * ε / 43 := by rfl
@[simp, grind =] lemma opcVertex2_one (ε : ℝ) : opcVertex2 ε 1 = 3 - 4 * ε / 43 := by rfl
@[simp, grind =] lemma opcVertex2_two (ε : ℝ) : opcVertex2 ε 2 = 1 / 2 - ε / 43 := by rfl
/-- Third new vertex of `objParalCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def opcVertex3 (ε : ℝ) : Fin 3 → ℝ :=
  ![-(1 / 2) + ε / 61, 3 - 6 * ε / 61, 1 / 2 - ε / 61]
lemma opcVertex3_def (ε : ℝ) :
    opcVertex3 ε = ![-(1 / 2) + ε / 61, 3 - 6 * ε / 61, 1 / 2 - ε / 61] := by rfl
@[simp, grind =] lemma opcVertex3_zero (ε : ℝ) : opcVertex3 ε 0 = -(1 / 2) + ε / 61 := by rfl
@[simp, grind =] lemma opcVertex3_one (ε : ℝ) : opcVertex3 ε 1 = 3 - 6 * ε / 61 := by rfl
@[simp, grind =] lemma opcVertex3_two (ε : ℝ) : opcVertex3 ε 2 = 1 / 2 - ε / 61 := by rfl
/-- Vertex set `OPC^ε_X` after applying `objParalCut ε`. -/
@[nolint defsWithUnderscore]
noncomputable def objParalCutVertices (ε : ℝ) : Set (Fin 3 → ℝ) :=
  intVertices ∪ {opcVertex1 ε, opcVertex2 ε, opcVertex3 ε}
lemma objParalCutVertices_def (ε : ℝ) :
    objParalCutVertices ε = intVertices ∪ {opcVertex1 ε, opcVertex2 ε, opcVertex3 ε} := by rfl
@[simp, grind =] lemma mem_objParalCutVertices_iff (ε : ℝ) (x : Fin 3 → ℝ) :
    x ∈ objParalCutVertices ε ↔ x = v000 ∨ x = v100 ∨ x = v110 ∨
      x = opcVertex1 ε ∨ x = opcVertex2 ε ∨ x = opcVertex3 ε := by
  simp [objParalCutVertices]; tauto

end TruncatedVertices

/-! ### 5. Exact score identities -/

section ScoreIdentities

private lemma integerSupport_fin3_eq (cut : LinearCut (Fin 3)) (sJ sAll : Finset (Fin 3))
    (hJ : ∀ i : Fin 3, (i ∈ mipIntVars ∧ cut.coeff i ≠ 0) ↔ i ∈ sJ)
    (hAll : ∀ i : Fin 3, cut.coeff i ≠ 0 ↔ i ∈ sAll) :
    integerSupport mipIntVars cut = (sJ.card : ℝ) / (sAll.card : ℝ) := by
  rw [integerSupport_def]
  have h1 (d : DecidablePred fun i : Fin 3 ↦ i ∈ mipIntVars ∧ cut.coeff i ≠ 0) :
      (@Finset.filter (Fin 3) _ d Finset.univ).card = sJ.card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hJ i
  have h2 (d : DecidablePred fun i : Fin 3 ↦ cut.coeff i ≠ 0) :
      (@Finset.filter (Fin 3) _ d Finset.univ).card = sAll.card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hAll i
  rw [h1 _, h2 _]

/-- Exact integer support `integerSupport mipIntVars goodCut = 2 / 3`. -/
theorem integerSupport_goodCut : integerSupport mipIntVars goodCut = 2 / 3 := by
  rw [integerSupport_fin3_eq goodCut {0, 2} {0, 1, 2}]; · norm_num
  all_goals intro i; fin_cases i <;> simp

/-- Exact integer support `integerSupport mipIntVars (intSupCut ε) = 1`. -/
theorem integerSupport_intSupCut (ε : ℝ) : integerSupport mipIntVars (intSupCut ε) = 1 := by
  rw [integerSupport_fin3_eq (intSupCut ε) {0, 2} {0, 2}]; · norm_num
  all_goals intro i; fin_cases i <;> simp

/-- Exact integer support `integerSupport mipIntVars (objParalCut ε) = 1 / 2`. -/
theorem integerSupport_objParalCut (ε : ℝ) : integerSupport mipIntVars (objParalCut ε) = 1 / 2 := by
  rw [integerSupport_fin3_eq (objParalCut ε) {0} {0, 1}]; · norm_num
  all_goals intro i; fin_cases i <;> simp

private lemma obp_mipObj_eq (cut : LinearCut (Fin 3)) (a d val nsq : ℝ)
    (hdot : cut.coeff ⬝ᵥ mipObj a d = -val) (hval : 0 ≤ val)
    (hna : ∑ i : Fin 3, (cut.coeff i) ^ 2 = nsq) :
    objectiveParallelism cut (mipObj a d) =
      val / (Real.sqrt nsq * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2)) := by
  have hobj : ∑ i : Fin 3, (mipObj a d i) ^ 2 = 1 + a ^ 2 + (10 + d) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [mipObj_zero, mipObj_one, mipObj_two]; ring
  rw [objectiveParallelism_eq_sqrt_sum, hna, hobj, hdot, abs_neg, abs_of_nonneg hval]

/-- Exact objective parallelism of `goodCut` against `mipObj a d` for `0 ≤ a` and `d ∈ [0, 1]`. -/
theorem objectiveParallelism_goodCut {a d : ℝ} (ha : 0 ≤ a) (hd : d ∈ Set.Icc 0 1) :
    objectiveParallelism goodCut (mipObj a d) =
      (110 + a + 10 * d) / (Real.sqrt 201 * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2)) :=
  obp_mipObj_eq goodCut a d (110 + a + 10 * d) 201
    (by simp [dotProduct, Fin.sum_univ_three]; ring) (by linarith [ha, hd.1])
    (by simp [Fin.sum_univ_three]; norm_num)

/-- Exact objective parallelism of `intSupCut ε` against `mipObj a d` for `0 ≤ a`. -/
theorem objectiveParallelism_intSupCut {a d : ℝ} (ha : 0 ≤ a) (ε : ℝ) :
    objectiveParallelism (intSupCut ε) (mipObj a d) =
      (1 + a) / (Real.sqrt 2 * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2)) :=
  obp_mipObj_eq (intSupCut ε) a d (1 + a) 2
    (by simp [dotProduct, Fin.sum_univ_three]; ring) (by linarith)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- Exact objective parallelism of `objParalCut ε` against `mipObj a d` for `d ∈ [0, 1]`. -/
theorem objectiveParallelism_objParalCut {a d : ℝ} (hd : d ∈ Set.Icc 0 1) (ε : ℝ) :
    objectiveParallelism (objParalCut ε) (mipObj a d) =
      (101 + 10 * d) / (Real.sqrt 101 * Real.sqrt (1 + a ^ 2 + (10 + d) ^ 2)) :=
  obp_mipObj_eq (objParalCut ε) a d (101 + 10 * d) 101
    (by simp [dotProduct, Fin.sum_univ_three]; ring) (by linarith [hd.1])
    (by simp [Fin.sum_univ_three]; norm_num)

end ScoreIdentities

/-! ### 6. Good-cut parameter region and closed-form Appendix A functions -/

section RegionAndBounds

/-- The slice `r_GC(a, d) ⊆ [0, 1]` of weight parameters `λ` selecting `goodCut` at `(a, d)`. -/
@[nolint defsWithUnderscore]
def goodCutLambdaSet (a d : ℝ) : Set ℝ :=
  {lam ∈ Set.Icc 0 1 |
    simpleCutScore mipIntVars lam (intSupCut 0) (mipObj a d) ≤
      simpleCutScore mipIntVars lam goodCut (mipObj a d) ∧
    simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d) ≤
      simpleCutScore mipIntVars lam goodCut (mipObj a d)}
lemma goodCutLambdaSet_def (a d : ℝ) : goodCutLambdaSet a d =
    {lam ∈ Set.Icc 0 1 |
      simpleCutScore mipIntVars lam (intSupCut 0) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) ∧
      simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d)} := by rfl
@[simp, grind =] lemma mem_goodCutLambdaSet_iff (a d lam : ℝ) :
    lam ∈ goodCutLambdaSet a d ↔ lam ∈ Set.Icc 0 1 ∧
      simpleCutScore mipIntVars lam (intSupCut 0) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) ∧
      simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) := by rfl

/-- The parameter region `R_GC ⊆ ℝ≥0 × [0, 1] × [0, 1]` where `goodCut` scores highest. -/
@[nolint defsWithUnderscore]
def goodCutRegion : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ goodCutLambdaSet p.1 p.2.1}
lemma goodCutRegion_def : goodCutRegion =
    {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.2.1 ∈ Set.Icc 0 1 ∧ p.2.2 ∈ goodCutLambdaSet p.1 p.2.1} := by rfl
@[simp, grind =] lemma mem_goodCutRegion_iff (a d lam : ℝ) :
    (a, d, lam) ∈ goodCutRegion ↔ 0 ≤ a ∧ d ∈ Set.Icc 0 1 ∧ lam ∈ Set.Icc 0 1 ∧
      simpleCutScore mipIntVars lam (intSupCut 0) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) ∧
      simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d) ≤
        simpleCutScore mipIntVars lam goodCut (mipObj a d) := by
  simp [goodCutRegion]
lemma mem_goodCutRegion_iff_mem_goodCutLambdaSet (a d lam : ℝ) :
    (a, d, lam) ∈ goodCutRegion ↔ 0 ≤ a ∧ d ∈ Set.Icc 0 1 ∧ lam ∈ goodCutLambdaSet a d := by
  simp [goodCutRegion]

lemma simpleCutScore_intSupCut_eq (lam a d ε : ℝ) :
    simpleCutScore mipIntVars lam (intSupCut ε) (mipObj a d) =
      simpleCutScore mipIntVars lam (intSupCut 0) (mipObj a d) :=
  simpleCutScore_rhs_indep mipIntVars lam _ (1 - ε) (1 - 0) (mipObj a d)
lemma simpleCutScore_objParalCut_eq (lam a d ε : ℝ) :
    simpleCutScore mipIntVars lam (objParalCut ε) (mipObj a d) =
      simpleCutScore mipIntVars lam (objParalCut 0) (mipObj a d) :=
  simpleCutScore_rhs_indep mipIntVars lam _ (61 / 2 - ε) (61 / 2 - 0) (mipObj a d)

/-- Closed-form maximum `a_max(d)` of `a` over the slice at `d ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def maxA (d : ℝ) : ℝ :=
  (-2680 * Real.sqrt 101 * d + 2020 * Real.sqrt 201 * d - 6767 * Real.sqrt 2 -
      27068 * Real.sqrt 101 + 22220 * Real.sqrt 201) / (6767 * Real.sqrt 2 - 202 * Real.sqrt 201)
lemma maxA_def (d : ℝ) : maxA d = (-2680 * Real.sqrt 101 * d + 2020 * Real.sqrt 201 * d -
    6767 * Real.sqrt 2 - 27068 * Real.sqrt 101 + 22220 * Real.sqrt 201) /
    (6767 * Real.sqrt 2 - 202 * Real.sqrt 201) := by rfl
/-- Radical prefactor `√20301 · √(a² + d(d + 20) + 101)` in the numerator of `lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb1 (a d : ℝ) : ℝ :=
  Real.sqrt 20301 * Real.sqrt (a ^ 2 + d * (d + 20) + 101)
lemma lambdaLb1_def (a d : ℝ) :
    lambdaLb1 a d = Real.sqrt 20301 * Real.sqrt (a ^ 2 + d * (d + 20) + 101) := by rfl
/-- `a`-dependent summand of the inner radicand `lambdaLb2 a d + lambdaLb3 d` of `lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb2 (a d : ℝ) : ℝ :=
  101 * a ^ 2 + a * (-20 * (Real.sqrt 20301 - 101) * d - 202 * (Real.sqrt 20301 - 110))
lemma lambdaLb2_def (a d : ℝ) : lambdaLb2 a d =
    101 * a ^ 2 + a * (-20 * (Real.sqrt 20301 - 101) * d - 202 * (Real.sqrt 20301 - 110)) := by rfl
/-- `d`-dependent summand of the inner radicand `lambdaLb2 a d + lambdaLb3 d` of `lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb3 (d : ℝ) : ℝ :=
  20 * d * (-10 * (Real.sqrt 20301 - 151) * d - 211 * Real.sqrt 20301 + 31411) -
    22220 * Real.sqrt 20301 + 3272501
lemma lambdaLb3_def (d : ℝ) : lambdaLb3 d = 20 * d * (-10 * (Real.sqrt 20301 - 151) * d -
    211 * Real.sqrt 20301 + 31411) - 22220 * Real.sqrt 20301 + 3272501 := by rfl
/-- `a`-dependent polynomial summand in the numerator of `lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb4 (a d : ℝ) : ℝ :=
  -606 * a ^ 2 + 12 * a * (10 * (Real.sqrt 20301 - 101) * d + 101 * (Real.sqrt 20301 - 110))
lemma lambdaLb4_def (a d : ℝ) : lambdaLb4 a d = -606 * a ^ 2 +
    12 * a * (10 * (Real.sqrt 20301 - 101) * d + 101 * (Real.sqrt 20301 - 110)) := by rfl
/-- `d`-dependent polynomial summand in the numerator of `lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb5 (d : ℝ) : ℝ :=
  120 * d * (10 * (Real.sqrt 20301 - 151) * d + 211 * Real.sqrt 20301 - 31411) +
    606 * (220 * Real.sqrt 20301 - 32401)
lemma lambdaLb5_def (d : ℝ) : lambdaLb5 d = 120 * d * (10 * (Real.sqrt 20301 - 151) * d +
    211 * Real.sqrt 20301 - 31411) + 606 * (220 * Real.sqrt 20301 - 32401) := by rfl
/-- `a`-dependent polynomial summand in the denominator `lambdaLb6 a d + lambdaLb7 d` of
`lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb6 (a d : ℝ) : ℝ :=
  5555 * a ^ 2 + 24 * a * (10 * (Real.sqrt 20301 - 101) * d + 101 * (Real.sqrt 20301 - 110))
lemma lambdaLb6_def (a d : ℝ) : lambdaLb6 a d = 5555 * a ^ 2 +
    24 * a * (10 * (Real.sqrt 20301 - 101) * d + 101 * (Real.sqrt 20301 - 110)) := by rfl
/-- `d`-dependent polynomial summand in the denominator `lambdaLb6 a d + lambdaLb7 d` of
`lambdaLb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb7 (d : ℝ) : ℝ :=
  d * ((2400 * Real.sqrt 20301 - 355633) * d + 50640 * Real.sqrt 20301 - 7403300) +
    505 * (528 * Real.sqrt 20301 - 76409)
lemma lambdaLb7_def (d : ℝ) : lambdaLb7 d = d * ((2400 * Real.sqrt 20301 - 355633) * d +
    50640 * Real.sqrt 20301 - 7403300) + 505 * (528 * Real.sqrt 20301 - 76409) := by rfl
/-- Closed-form lower threshold `λ_{lb}(a, d)` above which `goodCut` scores at least as large as
`objParalCut`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaLb (a d : ℝ) : ℝ :=
  2 * (lambdaLb1 a d * Real.sqrt (lambdaLb2 a d + lambdaLb3 d) + lambdaLb4 a d + lambdaLb5 d) /
    (lambdaLb6 a d + lambdaLb7 d)
lemma lambdaLb_def (a d : ℝ) : lambdaLb a d =
    2 * (lambdaLb1 a d * Real.sqrt (lambdaLb2 a d + lambdaLb3 d) + lambdaLb4 a d + lambdaLb5 d) /
      (lambdaLb6 a d + lambdaLb7 d) := by rfl
/-- First quadratic factor `-(a² + d(d + 20) + 101)` of the radicand of `lambdaUb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaUb1 (a d : ℝ) : ℝ := -(a ^ 2 + d * (d + 20) + 101)
lemma lambdaUb1_def (a d : ℝ) : lambdaUb1 a d = -(a ^ 2 + d * (d + 20) + 101) := by rfl
/-- Second quadratic factor of the radicand `lambdaUb1 a d * lambdaUb2 a d` of `lambdaUb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaUb2 (a d : ℝ) : ℝ :=
  (2 * Real.sqrt 402 - 203) * a ^ 2 +
    a * (20 * (Real.sqrt 402 - 2) * d + 222 * Real.sqrt 402 - 842) +
    20 * d * (-10 * d + Real.sqrt 402 - 220) + 220 * Real.sqrt 402 - 24401
lemma lambdaUb2_def (a d : ℝ) : lambdaUb2 a d = (2 * Real.sqrt 402 - 203) * a ^ 2 +
    a * (20 * (Real.sqrt 402 - 2) * d + 222 * Real.sqrt 402 - 842) +
    20 * d * (-10 * d + Real.sqrt 402 - 220) + 220 * Real.sqrt 402 - 24401 := by rfl
/-- Polynomial summand in the numerator of `lambdaUb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaUb3 (a d : ℝ) : ℝ :=
  (6 * Real.sqrt 402 - 609) * a ^ 2 +
    6 * a * (10 * (Real.sqrt 402 - 2) * d + 111 * Real.sqrt 402 - 421) +
    60 * d * (-10 * d + Real.sqrt 402 - 220) + 660 * Real.sqrt 402 - 73203
lemma lambdaUb3_def (a d : ℝ) : lambdaUb3 a d = (6 * Real.sqrt 402 - 609) * a ^ 2 +
    6 * a * (10 * (Real.sqrt 402 - 2) * d + 111 * Real.sqrt 402 - 421) +
    60 * d * (-10 * d + Real.sqrt 402 - 220) + 660 * Real.sqrt 402 - 73203 := by rfl
/-- Polynomial denominator of `lambdaUb a d`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaUb4 (a d : ℝ) : ℝ :=
  (6 * Real.sqrt 402 - 475) * a ^ 2 +
    6 * a * (10 * (Real.sqrt 402 - 2) * d + 111 * Real.sqrt 402 - 421) +
    2 * d * (-233 * d + 30 * Real.sqrt 402 - 5260) + 660 * Real.sqrt 402 - 59669
lemma lambdaUb4_def (a d : ℝ) : lambdaUb4 a d = (6 * Real.sqrt 402 - 475) * a ^ 2 +
    6 * a * (10 * (Real.sqrt 402 - 2) * d + 111 * Real.sqrt 402 - 421) +
    2 * d * (-233 * d + 30 * Real.sqrt 402 - 5260) + 660 * Real.sqrt 402 - 59669 := by rfl
/-- Closed-form upper threshold `λ_{ub}(a, d)` below which `goodCut` scores at least as large as
`intSupCut`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaUb (a d : ℝ) : ℝ :=
  (Real.sqrt 402 * Real.sqrt (lambdaUb1 a d * lambdaUb2 a d) + lambdaUb3 a d) / lambdaUb4 a d
lemma lambdaUb_def (a d : ℝ) : lambdaUb a d =
    (Real.sqrt 402 * Real.sqrt (lambdaUb1 a d * lambdaUb2 a d) + lambdaUb3 a d) /
      lambdaUb4 a d := by rfl
/-- Perturbed parameter `a' = a_max(d) - ε̂` producing a non-degenerate `λ`-interval. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedMaxA (d epsHat : ℝ) : ℝ := maxA d - epsHat
lemma shiftedMaxA_def (d epsHat : ℝ) : shiftedMaxA d epsHat = maxA d - epsHat := by rfl
/-- Upper-shifted parameter `a_max(d) + ε̃` lying outside the good-cut parameter region. -/
@[nolint defsWithUnderscore]
noncomputable def reverseShiftedMaxA (d epsTilde : ℝ) : ℝ := maxA d + epsTilde
lemma reverseShiftedMaxA_def (d epsTilde : ℝ) :
    reverseShiftedMaxA d epsTilde = maxA d + epsTilde := by rfl
/-- Closed interval `I(a, d) = [λ_{lb}(a, d), λ_{ub}(a, d)]` of good-cut weights. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaInterval (a d : ℝ) : Set ℝ := Set.Icc (lambdaLb a d) (lambdaUb a d)
lemma lambdaInterval_def (a d : ℝ) :
    lambdaInterval a d = Set.Icc (lambdaLb a d) (lambdaUb a d) := by rfl
@[simp, grind =] lemma mem_lambdaInterval_iff (a d lam : ℝ) :
    lam ∈ lambdaInterval a d ↔ lambdaLb a d ≤ lam ∧ lam ≤ lambdaUb a d := by rfl

end RegionAndBounds

end Papers.arxiv_2202_10962
