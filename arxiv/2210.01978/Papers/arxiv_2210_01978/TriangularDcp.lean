module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_01978.Defs

import Papers.arxiv_2210_01978.LocallyLipschitz

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Triangular Differential Complementarity Problems

Closed-form solution, lower-triangularity and $P$-matrix characterizations, local Lipschitz
regularity, and local equivalence with an autonomous Lipschitz ODE for $2 \times 2$
lower-triangular affine differential complementarity problems (DCPs), together with a counterexample
showing that the degenerate branch requires local nonnegativity of the $(1, 1)$ matrix entry. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01978.scalar_lcp_iff_of_pos`,
  `Papers.arxiv_2210_01978.scalar_lcp_iff_of_nonneg_of_pos`:
  closed-form unique solutions of scalar linear complementarity problems.
* `Papers.arxiv_2210_01978.lowerTriangularMatrix_isLowerTriangular`,
  `Papers.arxiv_2210_01978.isPMatrix_lowerTriangularMatrix_iff`:
  bridge from `lowerTriangularMatrix` to `Matrix.IsLowerTriangular` and proof that a $2 \times 2$
  lower-triangular real matrix is a $P$-matrix iff both diagonal entries are positive.
* `Papers.arxiv_2210_01978.lowerTriangularLcpSol`,
  `Papers.arxiv_2210_01978.isLCPSolution_lowerTriangular_iff_of_pos`,
  `Papers.arxiv_2210_01978.isLCPSolution_lowerTriangular_iff_of_nonneg_of_q0_pos`:
  closed-form LCP solution map and uniqueness characterizations in the positive-diagonal and
  degenerate-first-entry regimes.
* `Papers.arxiv_2210_01978.dcp_uniqueness_case_one`,
  `Papers.arxiv_2210_01978.dcp_uniqueness_case_two`,
  `Papers.arxiv_2210_01978.exists_unique_local_ode_solution`,
  `Papers.arxiv_2210_01978.prop_dcp_uniqueness`:
  local uniqueness, local Lipschitz regularity, trajectory-level equivalence with the reduced ODE,
  and local existence and uniqueness of initial-value DCP solutions.
* `Papers.arxiv_2210_01978.counterexample_prop3_case_two_sign_change`:
  explicit smooth counterexample showing non-uniqueness arbitrarily close to `y₀` when the
  $(1, 1)$ entry changes sign through `0`.

## Source correspondence

* `tex/DCP_intro.tex` (`arXiv:2210.01978v3`):
  - Eqs. (11)–(12): `lowerTriangularLcpSol`.
  - Proposition 3 (and its proof): `scalar_lcp_iff_of_pos`,
    `scalar_lcp_iff_of_nonneg_of_pos`, `isPMatrix_lowerTriangularMatrix_iff`,
    `isLCPSolution_lowerTriangular_iff_of_pos`,
    `isLCPSolution_lowerTriangular_iff_of_nonneg_of_q0_pos`,
    `dcp_uniqueness_case_one`, `dcp_uniqueness_case_two`, `prop_dcp_uniqueness`.

## Formalization notes

* In `arXiv:2210.01978v3` (`tex/DCP_intro.tex`, Proposition 3, Case ii), the hypothesis
  $a(\mathbf{y}_0) = 0, d(\mathbf{y}_0) > 0, q_1(\mathbf{y}_0) > 0$ omits local nonnegativity
  $a(\mathbf{y}) \ge 0$ near $\mathbf{y}_0$. Without it, any sign change $a(\mathbf{y}) < 0$ near
  $\mathbf{y}_0$ produces a second LCP solution $z_1 = -q_1(\mathbf{y}) / a(\mathbf{y}) > 0$; see
  `counterexample_prop3_case_two_sign_change` and `Papers/arxiv-2210.01978/README.md`
  (`## Formalization Notes`).
-/

public section

open Filter Metric Set Topology VariationalAnalysis
open scoped NNReal

namespace Papers.arxiv_2210_01978

/-! ### Scalar LCP Characterizations -/

section ScalarLcp

/-- A scalar linear complementarity problem `0 ≤ t ⊥ a * t + b ≥ 0` with `0 < a` has the unique
solution `t = max (-b) 0 / a`. -/
theorem scalar_lcp_iff_of_pos {a b t : ℝ} (ha : 0 < a) :
    (0 ≤ t ∧ 0 ≤ a * t + b ∧ t * (a * t + b) = 0) ↔ t = max (-b) 0 / a := by
  constructor
  · rintro ⟨ht, hlin, hcomp⟩
    rcases mul_eq_zero.mp hcomp with rfl | hzero
    · have hb : 0 ≤ b := by linarith
      have hmax : max (-b) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, zero_div]
    · have hneg : -b = a * t := by linarith
      have hnonneg : 0 ≤ -b := by
        rw [hneg]
        exact mul_nonneg ha.le ht
      rw [max_eq_left hnonneg, hneg, mul_div_cancel_left₀ t ha.ne']
  · rintro rfl
    refine ⟨div_nonneg (le_max_right _ _) ha.le, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ ha.ne']
      linarith [le_max_left (-b) 0]
    · rw [mul_div_cancel₀ _ ha.ne']
      rcases le_or_gt (-b) 0 with hle | hgt
      · rw [max_eq_right hle, zero_div, zero_mul]
      · rw [max_eq_left hgt.le]
        ring

/-- A scalar linear complementarity problem `0 ≤ t ⊥ a * t + b ≥ 0` with `0 ≤ a` and `0 < b` has
the unique solution `t = 0`. -/
theorem scalar_lcp_iff_of_nonneg_of_pos {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (0 ≤ t ∧ 0 ≤ a * t + b ∧ t * (a * t + b) = 0) ↔ t = 0 := by
  constructor
  · rintro ⟨ht, _, hcomp⟩
    have hpos : 0 < a * t + b := by nlinarith
    exact (mul_eq_zero.mp hcomp).resolve_right hpos.ne'
  · rintro rfl
    exact ⟨le_rfl, by linarith, by ring⟩

end ScalarLcp

/-! ### Lower-Triangular $2 \times 2$ P-Matrices and Closed-Form LCP Solutions -/

section LowerTriangular

/-- `lowerTriangularMatrix a c d` is lower triangular in the sense of Mathlib's
`Matrix.IsLowerTriangular`. -/
theorem lowerTriangularMatrix_isLowerTriangular (a c d : ℝ) :
    (lowerTriangularMatrix a c d).IsLowerTriangular := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A $2 \times 2$ lower-triangular real matrix `lowerTriangularMatrix a c d` is a $P$-matrix if
and only if both diagonal entries `a` and `d` are strictly positive. -/
theorem isPMatrix_lowerTriangularMatrix_iff {a c d : ℝ} :
    (lowerTriangularMatrix a c d).IsPMatrix ↔ 0 < a ∧ 0 < d := by
  constructor
  · intro hP
    exact ⟨by simpa using hP.diag_pos 0, by simpa using hP.diag_pos 1⟩
  · rintro ⟨ha, hd⟩
    rw [Matrix.isPMatrix_iff]
    intro s hs
    by_cases h0 : (0 : Fin 2) ∈ s
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have hs_eq : s = Finset.univ := by
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [hs_eq, Matrix.principalMinor_univ, Matrix.det_fin_two]
        simp only [lowerTriangularMatrix_00, lowerTriangularMatrix_01,
          lowerTriangularMatrix_10, lowerTriangularMatrix_11, zero_mul, sub_zero]
        exact mul_pos ha hd
      · have hs_eq : s = {0} := by
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [hs_eq, Matrix.principalMinor_singleton, lowerTriangularMatrix_00]
        exact ha
    · by_cases h1 : (1 : Fin 2) ∈ s
      · have hs_eq : s = {1} := by
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [hs_eq, Matrix.principalMinor_singleton, lowerTriangularMatrix_11]
        exact hd
      · exfalso
        obtain ⟨i, hi⟩ := hs
        fin_cases i
        · exact h0 hi
        · exact h1 hi

/-- Closed-form candidate solution map for the parameterized $2 \times 2$ lower-triangular LCP
with matrix `lowerTriangularMatrix (a y) (c y) (d y)` and offset `q y`. -/
noncomputable def lowerTriangularLcpSol {E : Type*} (a c d : E → ℝ) (q : E → Fin 2 → ℝ) (y : E) :
    Fin 2 → ℝ :=
  let z1 := if 0 < a y then max (-(q y 0)) 0 / a y else 0
  let z2 := max (-(c y * z1) - q y 1) 0 / d y
  ![z1, z2]

/-- Definitional unfolding of `lowerTriangularLcpSol`. -/
theorem lowerTriangularLcpSol_def {E : Type*} (a c d : E → ℝ) (q : E → Fin 2 → ℝ) (y : E) :
    lowerTriangularLcpSol a c d q y =
      let z1 := if 0 < a y then max (-(q y 0)) 0 / a y else 0
      let z2 := max (-(c y * z1) - q y 1) 0 / d y
      ![z1, z2] := by
  rw [lowerTriangularLcpSol]

/-- First component of `lowerTriangularLcpSol`. -/
@[simp]
theorem lowerTriangularLcpSol_zero {E : Type*} (a c d : E → ℝ) (q : E → Fin 2 → ℝ) (y : E) :
    lowerTriangularLcpSol a c d q y 0 =
      if 0 < a y then max (-(q y 0)) 0 / a y else 0 := by
  rw [lowerTriangularLcpSol_def]
  rfl

/-- Second component of `lowerTriangularLcpSol`. -/
@[simp]
theorem lowerTriangularLcpSol_one {E : Type*} (a c d : E → ℝ) (q : E → Fin 2 → ℝ) (y : E) :
    lowerTriangularLcpSol a c d q y 1 =
      max (-(c y * lowerTriangularLcpSol a c d q y 0) - q y 1) 0 / d y := by
  rw [lowerTriangularLcpSol_zero, lowerTriangularLcpSol_def]
  rfl

/-- When `0 < a y`, the first component of `lowerTriangularLcpSol` equals
`max (-(q y 0)) 0 / a y`. -/
theorem lowerTriangularLcpSol_zero_of_pos {E : Type*} {a c d : E → ℝ} {q : E → Fin 2 → ℝ}
    {y : E} (ha : 0 < a y) :
    lowerTriangularLcpSol a c d q y 0 = max (-(q y 0)) 0 / a y := by
  rw [lowerTriangularLcpSol_zero, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

/-- When `0 ≤ q y 0`, the first component of `lowerTriangularLcpSol` vanishes regardless of the
sign of `a y`. -/
theorem lowerTriangularLcpSol_zero_of_q0_nonneg {E : Type*} {a c d : E → ℝ} {q : E → Fin 2 → ℝ}
    {y : E} (hq0 : 0 ≤ q y 0) :
    lowerTriangularLcpSol a c d q y 0 = 0 := by
  rw [lowerTriangularLcpSol_zero]
  split_ifs
  · rw [max_eq_right (by linarith), zero_div]
  · rfl

/-- Componentwise expansion of `(lowerTriangularMatrix a c d).mulVec z + q` at index `0`. -/
private theorem lowerTriangularMatrix_mulVec_add_zero (a c d : ℝ) (q z : Fin 2 → ℝ) :
    ((lowerTriangularMatrix a c d).mulVec z + q) 0 = a * z 0 + q 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Componentwise expansion of `(lowerTriangularMatrix a c d).mulVec z + q` at index `1`. -/
private theorem lowerTriangularMatrix_mulVec_add_one (a c d : ℝ) (q z : Fin 2 → ℝ) :
    ((lowerTriangularMatrix a c d).mulVec z + q) 1 = d * z 1 + (c * z 0 + q 1) := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    lowerTriangularMatrix_10, lowerTriangularMatrix_11]
  ring

/-- Componentwise equivalence decomposing a $2 \times 2$ lower-triangular LCP into two coupled
scalar LCPs. -/
private theorem isLCPSolution_lowerTriangular_iff_components (a c d : ℝ) (q z : Fin 2 → ℝ) :
    Complementarity.IsLCPSolution (lowerTriangularMatrix a c d) q z ↔
      (0 ≤ z 0 ∧ 0 ≤ a * z 0 + q 0 ∧ z 0 * (a * z 0 + q 0) = 0) ∧
      (0 ≤ z 1 ∧ 0 ≤ d * z 1 + (c * z 0 + q 1) ∧ z 1 * (d * z 1 + (c * z 0 + q 1)) = 0) := by
  rw [Complementarity.isLCPSolution_iff, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, lowerTriangularMatrix_mulVec_add_zero,
    lowerTriangularMatrix_mulVec_add_one]
  tauto

/-- When `0 < a y` and `0 < d y`, `lowerTriangularLcpSol a c d q y` is the unique solution of the
$2 \times 2$ lower-triangular LCP at `y`. -/
theorem isLCPSolution_lowerTriangular_iff_of_pos {E : Type*} {a c d : E → ℝ}
    {q : E → Fin 2 → ℝ} {y : E} {z : Fin 2 → ℝ} (ha : 0 < a y) (hd : 0 < d y) :
    Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
      z = lowerTriangularLcpSol a c d q y := by
  rw [isLCPSolution_lowerTriangular_iff_components, scalar_lcp_iff_of_pos ha,
    scalar_lcp_iff_of_pos hd]
  constructor
  · rintro ⟨hz0, hz1⟩
    funext i
    fin_cases i
    · change z 0 = lowerTriangularLcpSol a c d q y 0
      rw [hz0, lowerTriangularLcpSol_zero_of_pos ha]
    · change z 1 = lowerTriangularLcpSol a c d q y 1
      rw [hz1, lowerTriangularLcpSol_one, lowerTriangularLcpSol_zero_of_pos ha, hz0]
      congr 2
      ring
  · rintro rfl
    refine ⟨lowerTriangularLcpSol_zero_of_pos ha, ?_⟩
    rw [lowerTriangularLcpSol_one]
    congr 2
    ring

/-- When `0 ≤ a y`, `0 < d y`, and `0 < q y 0`, `lowerTriangularLcpSol a c d q y` is the unique
solution of the $2 \times 2$ lower-triangular LCP at `y` (with vanishing first component). -/
theorem isLCPSolution_lowerTriangular_iff_of_nonneg_of_q0_pos {E : Type*} {a c d : E → ℝ}
    {q : E → Fin 2 → ℝ} {y : E} {z : Fin 2 → ℝ}
    (ha : 0 ≤ a y) (hd : 0 < d y) (hq0 : 0 < q y 0) :
    Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
      z = lowerTriangularLcpSol a c d q y := by
  rw [isLCPSolution_lowerTriangular_iff_components,
    scalar_lcp_iff_of_nonneg_of_pos ha hq0, scalar_lcp_iff_of_pos hd]
  have hsol0 : lowerTriangularLcpSol a c d q y 0 = 0 :=
    lowerTriangularLcpSol_zero_of_q0_nonneg hq0.le
  constructor
  · rintro ⟨hz0, hz1⟩
    funext i
    fin_cases i
    · change z 0 = lowerTriangularLcpSol a c d q y 0
      rw [hz0, hsol0]
    · change z 1 = lowerTriangularLcpSol a c d q y 1
      rw [hz1, lowerTriangularLcpSol_one, hsol0, hz0]
      congr 2
      ring
  · rintro rfl
    refine ⟨hsol0, ?_⟩
    rw [lowerTriangularLcpSol_one]
    congr 2
    ring

end LowerTriangular

/-! ### Local Regularity and Equivalence with an Autonomous Lipschitz ODE -/

section TriangularDcpRegularity

/-- Helper restricting `LocallyLipschitzOn` along a subset of open sets. -/
private theorem locallyLipschitzOn_mono_open {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {f : α → β} {U V : Set α} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (hf : LocallyLipschitzOn U f) :
    LocallyLipschitzOn V f :=
  (locallyLipschitzOn_open_iff hV).mpr fun _ hx ↦
    locallyLipschitzAt_of_locallyLipschitzOn_open hU hf (hVU hx)

/-- Positive-diagonal case of triangular DCP uniqueness and local Lipschitz regularity:
if `a, c, d, q` are locally Lipschitz at `y₀`, `F` is locally Lipschitz at
`(y₀, lowerTriangularLcpSol a c d q y₀)`, and `0 < a y₀`, `0 < d y₀`, then on an open neighborhood
`V` of `y₀` the LCP matrix is a $P$-matrix, `lowerTriangularLcpSol a c d q` is the unique LCP
solution and is locally Lipschitz on `V`, and the reduced ODE vector field
`y ↦ F (y, lowerTriangularLcpSol a c d q y)` is locally Lipschitz on `V`. -/
theorem dcp_uniqueness_case_one {E : Type*} [PseudoMetricSpace E]
    {a c d : E → ℝ} {q : E → Fin 2 → ℝ} {F : E × (Fin 2 → ℝ) → E} {y₀ : E}
    (ha : LocallyLipschitzAt a y₀) (hc : LocallyLipschitzAt c y₀)
    (hd : LocallyLipschitzAt d y₀) (hq : LocallyLipschitzAt q y₀)
    (hF : LocallyLipschitzAt F (y₀, lowerTriangularLcpSol a c d q y₀))
    (ha₀ : 0 < a y₀) (hd₀ : 0 < d y₀) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧
      (∀ y ∈ V, (lowerTriangularMatrix (a y) (c y) (d y)).IsPMatrix) ∧
      (∀ y ∈ V, ∀ z,
        Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
          z = lowerTriangularLcpSol a c d q y) ∧
      LocallyLipschitzOn V (lowerTriangularLcpSol a c d q) ∧
      LocallyLipschitzOn V (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) := by
  have ⟨hq0, hq1⟩ := locallyLipschitzAt_fin_two_iff.mp hq
  have ha_pos : ∀ᶠ y in 𝓝 y₀, 0 < a y := ha.continuousAt.eventually (Ioi_mem_nhds ha₀)
  have hd_pos : ∀ᶠ y in 𝓝 y₀, 0 < d y := hd.continuousAt.eventually (Ioi_mem_nhds hd₀)
  have hz0_expr : LocallyLipschitzAt (fun y ↦ max (-(q y 0)) 0 / a y) y₀ :=
    locallyLipschitzAt_div_real (locallyLipschitzAt_max_zero hq0.neg) ha ha₀.ne'
  have hz0_eq : (fun y ↦ max (-(q y 0)) 0 / a y) =ᶠ[𝓝 y₀]
      (fun y ↦ lowerTriangularLcpSol a c d q y 0) :=
    ha_pos.mono fun y hy ↦ (lowerTriangularLcpSol_zero_of_pos hy).symm
  have hz0 : LocallyLipschitzAt (fun y ↦ lowerTriangularLcpSol a c d q y 0) y₀ :=
    hz0_expr.congr hz0_eq
  have hz1 : LocallyLipschitzAt (fun y ↦ lowerTriangularLcpSol a c d q y 1) y₀ := by
    have hnum : LocallyLipschitzAt
        (fun y ↦ -(c y * lowerTriangularLcpSol a c d q y 0) - q y 1) y₀ :=
      locallyLipschitzAt_sub (locallyLipschitzAt_mul hc hz0).neg hq1
    have hdiv : LocallyLipschitzAt
        (fun y ↦ max (-(c y * lowerTriangularLcpSol a c d q y 0) - q y 1) 0 / d y) y₀ :=
      locallyLipschitzAt_div_real (locallyLipschitzAt_max_zero hnum) hd hd₀.ne'
    exact hdiv.congr (Filter.Eventually.of_forall fun y ↦
      (lowerTriangularLcpSol_one a c d q y).symm)
  have hz : LocallyLipschitzAt (lowerTriangularLcpSol a c d q) y₀ :=
    locallyLipschitzAt_fin_two_iff.mpr ⟨hz0, hz1⟩
  have hFz : LocallyLipschitzAt (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) y₀ :=
    hF.comp (F' := fun y ↦ (y, lowerTriangularLcpSol a c d q y))
      (locallyLipschitzAt_prodMk (LipschitzWith.id.locallyLipschitzAt y₀) hz)
  obtain ⟨V₁, hV₁_open, hy₁, hV₁_lip⟩ := locallyLipschitzAt_exists_open_nhds hz
  obtain ⟨V₂, hV₂_open, hy₂, hV₂_lip⟩ := locallyLipschitzAt_exists_open_nhds hFz
  obtain ⟨V₃, hV₃_sub, hV₃_open, hy₃⟩ := _root_.mem_nhds_iff.mp (ha_pos.and hd_pos)
  refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁_open.inter hV₂_open).inter hV₃_open, ⟨⟨hy₁, hy₂⟩, hy₃⟩,
    ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact isPMatrix_lowerTriangularMatrix_iff.mpr (hV₃_sub hy.2)
  · intro y hy z
    have ⟨hay, hdy⟩ := hV₃_sub hy.2
    exact isLCPSolution_lowerTriangular_iff_of_pos hay hdy
  · exact locallyLipschitzOn_mono_open hV₁_open ((hV₁_open.inter hV₂_open).inter hV₃_open)
      (fun _ hy ↦ hy.1.1) hV₁_lip
  · exact locallyLipschitzOn_mono_open hV₂_open ((hV₁_open.inter hV₂_open).inter hV₃_open)
      (fun _ hy ↦ hy.1.2) hV₂_lip

/-- Degenerate-first-entry case of triangular DCP uniqueness and local Lipschitz regularity
(with local nonnegativity `∀ᶠ y in 𝓝 y₀, 0 ≤ a y`): if `d, q` are locally Lipschitz at `y₀`,
`F` is locally Lipschitz at `(y₀, lowerTriangularLcpSol a c d q y₀)`, `0 < d y₀`, `0 < q y₀ 0`,
and `0 ≤ a y` near `y₀`, then on an open neighborhood `V` of `y₀` the map
`lowerTriangularLcpSol a c d q` is the unique LCP solution, has vanishing first component, is
locally Lipschitz on `V`, and makes `y ↦ F (y, lowerTriangularLcpSol a c d q y)` locally
Lipschitz on `V`. -/
theorem dcp_uniqueness_case_two {E : Type*} [PseudoMetricSpace E]
    {a c d : E → ℝ} {q : E → Fin 2 → ℝ} {F : E × (Fin 2 → ℝ) → E} {y₀ : E}
    (hd : LocallyLipschitzAt d y₀) (hq : LocallyLipschitzAt q y₀)
    (hF : LocallyLipschitzAt F (y₀, lowerTriangularLcpSol a c d q y₀))
    (hd₀ : 0 < d y₀) (hq₀ : 0 < q y₀ 0) (ha_nonneg : ∀ᶠ y in 𝓝 y₀, 0 ≤ a y) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧
      (∀ y ∈ V, ∀ z,
        Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
          z = lowerTriangularLcpSol a c d q y) ∧
      (∀ y ∈ V, lowerTriangularLcpSol a c d q y 0 = 0) ∧
      LocallyLipschitzOn V (lowerTriangularLcpSol a c d q) ∧
      LocallyLipschitzOn V (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) := by
  have ⟨hq0, hq1⟩ := locallyLipschitzAt_fin_two_iff.mp hq
  have hq0_pos : ∀ᶠ y in 𝓝 y₀, 0 < q y 0 := hq0.continuousAt.eventually (Ioi_mem_nhds hq₀)
  have hd_pos : ∀ᶠ y in 𝓝 y₀, 0 < d y := hd.continuousAt.eventually (Ioi_mem_nhds hd₀)
  have hz0_eq : (fun _ : E ↦ (0 : ℝ)) =ᶠ[𝓝 y₀] (fun y ↦ lowerTriangularLcpSol a c d q y 0) :=
    hq0_pos.mono fun y hy ↦ (lowerTriangularLcpSol_zero_of_q0_nonneg hy.le).symm
  have hz0 : LocallyLipschitzAt (fun y ↦ lowerTriangularLcpSol a c d q y 0) y₀ :=
    ((LipschitzWith.const (0 : ℝ)).locallyLipschitzAt y₀).congr hz0_eq
  have hz1_expr : LocallyLipschitzAt (fun y ↦ max (-(q y 1)) 0 / d y) y₀ :=
    locallyLipschitzAt_div_real (locallyLipschitzAt_max_zero hq1.neg) hd hd₀.ne'
  have hz1_eq : (fun y ↦ max (-(q y 1)) 0 / d y) =ᶠ[𝓝 y₀]
      (fun y ↦ lowerTriangularLcpSol a c d q y 1) :=
    hq0_pos.mono fun y hy ↦ by
      dsimp only
      rw [lowerTriangularLcpSol_one, lowerTriangularLcpSol_zero_of_q0_nonneg hy.le,
        mul_zero, neg_zero, zero_sub]
  have hz1 : LocallyLipschitzAt (fun y ↦ lowerTriangularLcpSol a c d q y 1) y₀ :=
    hz1_expr.congr hz1_eq
  have hz : LocallyLipschitzAt (lowerTriangularLcpSol a c d q) y₀ :=
    locallyLipschitzAt_fin_two_iff.mpr ⟨hz0, hz1⟩
  have hFz : LocallyLipschitzAt (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) y₀ :=
    hF.comp (F' := fun y ↦ (y, lowerTriangularLcpSol a c d q y))
      (locallyLipschitzAt_prodMk (LipschitzWith.id.locallyLipschitzAt y₀) hz)
  obtain ⟨V₁, hV₁_open, hy₁, hV₁_lip⟩ := locallyLipschitzAt_exists_open_nhds hz
  obtain ⟨V₂, hV₂_open, hy₂, hV₂_lip⟩ := locallyLipschitzAt_exists_open_nhds hFz
  obtain ⟨V₃, hV₃_sub, hV₃_open, hy₃⟩ :=
    _root_.mem_nhds_iff.mp (ha_nonneg.and (hd_pos.and hq0_pos))
  refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁_open.inter hV₂_open).inter hV₃_open, ⟨⟨hy₁, hy₂⟩, hy₃⟩,
    ?_, ?_, ?_, ?_⟩
  · intro y hy z
    have ⟨hay, hdy, hqy⟩ := hV₃_sub hy.2
    exact isLCPSolution_lowerTriangular_iff_of_nonneg_of_q0_pos hay hdy hqy
  · intro y hy
    have ⟨_, _, hqy⟩ := hV₃_sub hy.2
    exact lowerTriangularLcpSol_zero_of_q0_nonneg hqy.le
  · exact locallyLipschitzOn_mono_open hV₁_open ((hV₁_open.inter hV₂_open).inter hV₃_open)
      (fun _ hy ↦ hy.1.1) hV₁_lip
  · exact locallyLipschitzOn_mono_open hV₂_open ((hV₁_open.inter hV₂_open).inter hV₃_open)
      (fun _ hy ↦ hy.1.2) hV₂_lip

/-- Local existence and uniqueness of a solution staying inside an open neighborhood `V` of `y₀`
for an autonomous ODE whose vector field `g` is Lipschitz on `V`. -/
theorem exists_unique_local_ode_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : E → E} {V : Set E} {y₀ : E}
    (hV : IsOpen V) (hy₀ : y₀ ∈ V) {K : ℝ≥0} (hg : LipschitzOnWith K g V) :
    ∃ T > 0, ∃ y : ℝ → E,
      y 0 = y₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, y t ∈ V) ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (g (y t)) (Icc (0 : ℝ) T) t) ∧
      ∀ y' : ℝ → E, y' 0 = y₀ → (∀ t ∈ Icc (0 : ℝ) T, y' t ∈ V) →
        (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y' (g (y' t)) (Icc (0 : ℝ) T) t) →
        EqOn y' y (Icc (0 : ℝ) T) := by
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hy₀)
  let rBall : ℝ≥0 := ⟨ρ / 2, by positivity⟩
  have hrBall_pos : (0 : ℝ) < rBall := by
    change 0 < ρ / 2
    linarith
  have hclosed_sub : closedBall y₀ (rBall : ℝ) ⊆ V :=
    (closedBall_subset_ball (by change ρ / 2 < ρ; linarith)).trans hball_sub
  let L : ℝ≥0 := ⟨(K : ℝ) * rBall + ‖g y₀‖ + 1, by positivity⟩
  have hL_pos : (0 : ℝ) < L := by
    change 0 < (K : ℝ) * rBall + ‖g y₀‖ + 1
    positivity
  have hbound : ∀ x ∈ closedBall y₀ (rBall : ℝ), ‖g x‖ ≤ L := by
    intro x hx
    have hx_dist : dist x y₀ ≤ rBall := mem_closedBall.mp hx
    have hlip : dist (g x) (g y₀) ≤ K * dist x y₀ :=
      lipschitzOnWith_iff_dist_le_mul.mp (hg.mono hclosed_sub) x hx y₀
        (mem_closedBall_self hrBall_pos.le)
    calc
      ‖g x‖ ≤ ‖g x - g y₀‖ + ‖g y₀‖ := norm_le_norm_sub_add _ _
      _ = dist (g x) (g y₀) + ‖g y₀‖ := by rw [dist_eq_norm]
      _ ≤ (K : ℝ) * dist x y₀ + ‖g y₀‖ := by linarith
      _ ≤ (K : ℝ) * rBall + ‖g y₀‖ := by gcongr
      _ ≤ (L : ℝ) := by
        change (K : ℝ) * rBall + ‖g y₀‖ ≤ (K : ℝ) * rBall + ‖g y₀‖ + 1
        linarith
  let T₀ : ℝ := (rBall : ℝ) / (L : ℝ)
  have hT₀_pos : 0 < T₀ := div_pos hrBall_pos hL_pos
  have hPL : IsPicardLindelof (fun _ ↦ g)
      (⟨0, le_rfl, hT₀_pos.le⟩ : Icc (0 : ℝ) T₀) y₀ rBall 0 L K := by
    refine IsPicardLindelof.of_time_independent hbound (hg.mono hclosed_sub) ?_
    simp only [sub_zero, sub_self, NNReal.coe_zero, max_eq_left hT₀_pos.le]
    change (L : ℝ) * ((rBall : ℝ) / (L : ℝ)) ≤ (rBall : ℝ)
    rw [mul_div_cancel₀ _ hL_pos.ne']
  obtain ⟨y, hy0, hy_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcont0 : ContinuousWithinAt y (Icc (0 : ℝ) T₀) 0 :=
    (hy_deriv 0 ⟨le_rfl, hT₀_pos.le⟩).continuousWithinAt
  have hmem_nhds : y ⁻¹' V ∈ 𝓝[Icc (0 : ℝ) T₀] (0 : ℝ) := by
    have hVnhds : V ∈ 𝓝 (y 0) := by
      rw [hy0]
      exact hV.mem_nhds hy₀
    exact hcont0 hVnhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds
  let T : ℝ := min T₀ (δ / 2)
  have hT_pos : 0 < T := lt_min hT₀_pos (half_pos hδ_pos)
  have hT_le : T ≤ T₀ := min_le_left _ _
  have hIcc_sub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) T₀ := Icc_subset_Icc_right hT_le
  have hy_memV : ∀ t ∈ Icc (0 : ℝ) T, y t ∈ V := by
    intro t ht
    apply hδ_sub
    refine ⟨?_, hIcc_sub ht⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have ht_le : t ≤ δ / 2 := ht.2.trans (min_le_right _ _)
    linarith
  have hy_derivT : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (g (y t)) (Icc (0 : ℝ) T) t :=
    fun t ht ↦ (hy_deriv t (hIcc_sub ht)).mono hIcc_sub
  refine ⟨T, hT_pos, y, hy0, hy_memV, hy_derivT, ?_⟩
  intro y' hy'0 hy'_memV hy'_derivT
  have hIcc_mem_nhdsWithin : ∀ t ∈ Ico (0 : ℝ) T, Icc (0 : ℝ) T ∈ 𝓝[Ici t] t := by
    intro t ht
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) ?_
    intro s hs
    exact ⟨ht.1.trans hs.1, hs.2.le⟩
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ g) (s := fun _ ↦ V) (K := K)
    (fun _ _ ↦ hg)
    (fun t ht ↦ (hy'_derivT t ht).continuousWithinAt)
    (fun t ht ↦ (hy'_derivT t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hIcc_mem_nhdsWithin t ht))
    (fun t ht ↦ hy'_memV t ⟨ht.1, ht.2.le⟩)
    (fun t ht ↦ (hy_derivT t ht).continuousWithinAt)
    (fun t ht ↦ (hy_derivT t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hIcc_mem_nhdsWithin t ht))
    (fun t ht ↦ hy_memV t ⟨ht.1, ht.2.le⟩)
    (hy'0.trans hy0.symm)

/-- Unified local equivalence theorem for $2 \times 2$ lower-triangular affine DCPs: under either
the positive-diagonal condition (`0 < a y₀ ∧ 0 < d y₀`) or the repaired degenerate condition
(`a y₀ = 0 ∧ 0 < d y₀ ∧ 0 < q y₀ 0 ∧ ∀ᶠ y in 𝓝 y₀, 0 ≤ a y`), there is an open neighborhood `V`
of `y₀` on which `lowerTriangularLcpSol a c d q` is the unique LCP solution and locally Lipschitz,
the reduced vector field `y ↦ F (y, lowerTriangularLcpSol a c d q y)` is locally Lipschitz on `V`,
trajectories staying in `V` solve the DCP iff they solve the reduced ODE with
`z t = lowerTriangularLcpSol a c d q (y t)`, and there exists `T > 0` admitting a unique local
DCP solution on `Icc 0 T` starting at `y₀` and staying in `V`. -/
theorem prop_dcp_uniqueness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a c d : E → ℝ} {q : E → Fin 2 → ℝ} {F : E × (Fin 2 → ℝ) → E} {y₀ : E}
    (ha : LocallyLipschitzAt a y₀) (hc : LocallyLipschitzAt c y₀)
    (hd : LocallyLipschitzAt d y₀) (hq : LocallyLipschitzAt q y₀)
    (hF : LocallyLipschitzAt F (y₀, lowerTriangularLcpSol a c d q y₀))
    (hcase : (0 < a y₀ ∧ 0 < d y₀) ∨
      (a y₀ = 0 ∧ 0 < d y₀ ∧ 0 < q y₀ 0 ∧ ∀ᶠ y in 𝓝 y₀, 0 ≤ a y)) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧
      (∀ y ∈ V, ∀ z,
        Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
          z = lowerTriangularLcpSol a c d q y) ∧
      LocallyLipschitzOn V (lowerTriangularLcpSol a c d q) ∧
      LocallyLipschitzOn V (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) ∧
      (∀ (I : Set ℝ) (y : ℝ → E) (z : ℝ → Fin 2 → ℝ), (∀ t ∈ I, y t ∈ V) →
        ((∀ t ∈ I, HasDerivWithinAt y (F (y t, z t)) I t ∧
          Complementarity.IsLCPSolution
            (lowerTriangularMatrix (a (y t)) (c (y t)) (d (y t))) (q (y t)) (z t)) ↔
        (∀ t ∈ I, z t = lowerTriangularLcpSol a c d q (y t)) ∧
        (∀ t ∈ I, HasDerivWithinAt y (F (y t, lowerTriangularLcpSol a c d q (y t))) I t))) ∧
      ∃ T > 0, ∃ y : ℝ → E,
        y 0 = y₀ ∧
        (∀ t ∈ Icc (0 : ℝ) T, y t ∈ V) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt y (F (y t, lowerTriangularLcpSol a c d q (y t))) (Icc (0 : ℝ) T) t) ∧
        ∀ y' : ℝ → E, ∀ z' : ℝ → Fin 2 → ℝ,
          y' 0 = y₀ → (∀ t ∈ Icc (0 : ℝ) T, y' t ∈ V) →
          (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y' (F (y' t, z' t)) (Icc (0 : ℝ) T) t ∧
            Complementarity.IsLCPSolution
              (lowerTriangularMatrix (a (y' t)) (c (y' t)) (d (y' t))) (q (y' t)) (z' t)) →
          EqOn y' y (Icc (0 : ℝ) T) ∧
            EqOn z' (fun t ↦ lowerTriangularLcpSol a c d q (y t)) (Icc (0 : ℝ) T) := by
  have hbase : ∃ U : Set E, IsOpen U ∧ y₀ ∈ U ∧
      (∀ y ∈ U, ∀ z,
        Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
          z = lowerTriangularLcpSol a c d q y) ∧
      LocallyLipschitzOn U (lowerTriangularLcpSol a c d q) ∧
      LocallyLipschitzOn U (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) := by
    rcases hcase with ⟨ha₀, hd₀⟩ | ⟨_, hd₀, hq₀, ha_nonneg⟩
    · obtain ⟨U, hU, hyU, _, huniq, hzLip, hFLip⟩ :=
        dcp_uniqueness_case_one ha hc hd hq hF ha₀ hd₀
      exact ⟨U, hU, hyU, huniq, hzLip, hFLip⟩
    · obtain ⟨U, hU, hyU, huniq, _, hzLip, hFLip⟩ :=
        dcp_uniqueness_case_two hd hq hF hd₀ hq₀ ha_nonneg
      exact ⟨U, hU, hyU, huniq, hzLip, hFLip⟩
  obtain ⟨U, hU_open, hyU, huniqU, hzLipU, hFLipU⟩ := hbase
  have hF_at : LocallyLipschitzAt (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) y₀ :=
    locallyLipschitzAt_of_locallyLipschitzOn_open hU_open hFLipU hyU
  obtain ⟨K, s, hs, hKs⟩ := locallyLipschitzAt_iff.mp hF_at
  obtain ⟨W, hWs, hW_open, hyW⟩ := _root_.mem_nhds_iff.mp hs
  let V : Set E := U ∩ W
  have hV_open : IsOpen V := hU_open.inter hW_open
  have hyV : y₀ ∈ V := ⟨hyU, hyW⟩
  have hVU : V ⊆ U := inter_subset_left
  have huniqV : ∀ y ∈ V, ∀ z,
      Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z ↔
        z = lowerTriangularLcpSol a c d q y :=
    fun y hy z ↦ huniqU y (hVU hy) z
  have hLipV : LipschitzOnWith K (fun y ↦ F (y, lowerTriangularLcpSol a c d q y)) V :=
    hKs.mono (inter_subset_right.trans hWs)
  have hequiv : ∀ (I : Set ℝ) (y : ℝ → E) (z : ℝ → Fin 2 → ℝ), (∀ t ∈ I, y t ∈ V) →
      ((∀ t ∈ I, HasDerivWithinAt y (F (y t, z t)) I t ∧
        Complementarity.IsLCPSolution
          (lowerTriangularMatrix (a (y t)) (c (y t)) (d (y t))) (q (y t)) (z t)) ↔
      (∀ t ∈ I, z t = lowerTriangularLcpSol a c d q (y t)) ∧
      (∀ t ∈ I, HasDerivWithinAt y (F (y t, lowerTriangularLcpSol a c d q (y t))) I t)) := by
    intro I y z hy_mem
    constructor
    · intro hDCP
      have hz_eq : ∀ t ∈ I, z t = lowerTriangularLcpSol a c d q (y t) :=
        fun t ht ↦ (huniqV (y t) (hy_mem t ht) (z t)).mp (hDCP t ht).2
      refine ⟨hz_eq, fun t ht ↦ ?_⟩
      simpa only [hz_eq t ht] using (hDCP t ht).1
    · rintro ⟨hz_eq, hODE⟩ t ht
      refine ⟨?_, (huniqV (y t) (hy_mem t ht) (z t)).mpr (hz_eq t ht)⟩
      simpa only [hz_eq t ht] using hODE t ht
  obtain ⟨T, hT_pos, y, hy0, hy_memV, hy_deriv, hy_uniq⟩ :=
    exists_unique_local_ode_solution hV_open hyV hLipV
  refine ⟨V, hV_open, hyV, huniqV,
    locallyLipschitzOn_mono_open hU_open hV_open hVU hzLipU,
    locallyLipschitzOn_mono_open hU_open hV_open hVU hFLipU,
    hequiv, T, hT_pos, y, hy0, hy_memV, hy_deriv, ?_⟩
  intro y' z' hy'0 hy'_memV hDCP'
  have ⟨hz'_eq, hy'_deriv⟩ := (hequiv (Icc (0 : ℝ) T) y' z' hy'_memV).mp hDCP'
  have hy'_eq : EqOn y' y (Icc (0 : ℝ) T) := hy_uniq y' hy'0 hy'_memV hy'_deriv
  refine ⟨hy'_eq, fun t ht ↦ ?_⟩
  rw [hz'_eq t ht, hy'_eq ht]

end TriangularDcpRegularity

/-! ### Counterexample to Degenerate-Case Uniqueness Without Local Nonnegativity -/

section Counterexample

/-- Explicit counterexample showing that the degenerate branch (`a y₀ = 0`, `0 < d y₀`,
`0 < q y₀ 0`) fails to guarantee local LCP uniqueness without the local nonnegativity hypothesis
`∀ᶠ y in 𝓝 y₀, 0 ≤ a y`: with `a = id`, `c = 0`, `d = 1`, `q = ![1, 0]`, and `y₀ = 0`, every point
`-ε` (`ε > 0`) admits two distinct LCP solutions `![0, 0]` and `![ε⁻¹, 0]`, so no neighborhood of
`0` has unique LCP solutions. -/
theorem counterexample_prop3_case_two_sign_change :
    let a : ℝ → ℝ := id
    let c : ℝ → ℝ := fun _ ↦ 0
    let d : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → Fin 2 → ℝ := fun _ ↦ ![(1 : ℝ), 0]
    let y₀ : ℝ := 0
    LocallyLipschitz a ∧ LocallyLipschitz c ∧ LocallyLipschitz d ∧ LocallyLipschitz q ∧
      a y₀ = 0 ∧ 0 < d y₀ ∧ 0 < q y₀ 0 ∧
      (∀ ε : ℝ, 0 < ε →
        let z₁ : Fin 2 → ℝ := ![0, 0]
        let z₂ : Fin 2 → ℝ := ![ε⁻¹, 0]
        z₁ ≠ z₂ ∧
          Complementarity.IsLCPSolution
            (lowerTriangularMatrix (a (-ε)) (c (-ε)) (d (-ε))) (q (-ε)) z₁ ∧
          Complementarity.IsLCPSolution
            (lowerTriangularMatrix (a (-ε)) (c (-ε)) (d (-ε))) (q (-ε)) z₂) ∧
      ¬ ∃ V ∈ 𝓝 y₀, ∀ y ∈ V, ∀ z₁ z₂ : Fin 2 → ℝ,
        Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z₁ →
        Complementarity.IsLCPSolution (lowerTriangularMatrix (a y) (c y) (d y)) (q y) z₂ →
        z₁ = z₂ := by
  dsimp only
  have hsol : ∀ ε : ℝ, 0 < ε →
      (![0, 0] : Fin 2 → ℝ) ≠ ![ε⁻¹, 0] ∧
        Complementarity.IsLCPSolution
          (lowerTriangularMatrix (id (-ε)) 0 1) ![(1 : ℝ), 0] ![0, 0] ∧
        Complementarity.IsLCPSolution
          (lowerTriangularMatrix (id (-ε)) 0 1) ![(1 : ℝ), 0] ![ε⁻¹, 0] := by
    intro ε hε
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have h0 : (0 : ℝ) = ε⁻¹ := congr_fun heq 0
      exact inv_ne_zero hε.ne' h0.symm
    · rw [isLCPSolution_lowerTriangular_iff_components]
      norm_num
    · rw [isLCPSolution_lowerTriangular_iff_components]
      simp only [id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_mul, mul_inv_cancel₀ hε.ne', neg_add_cancel, zero_mul, add_zero, mul_zero]
      exact ⟨⟨inv_nonneg.mpr hε.le, le_rfl, trivial⟩, ⟨le_rfl, le_rfl, trivial⟩⟩
  refine ⟨LipschitzWith.id.locallyLipschitz,
    (LipschitzWith.const (0 : ℝ)).locallyLipschitz,
    (LipschitzWith.const (1 : ℝ)).locallyLipschitz,
    (LipschitzWith.const (![(1 : ℝ), 0])).locallyLipschitz,
    rfl, zero_lt_one, zero_lt_one, hsol, ?_⟩
  rintro ⟨V, hV, huniq⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hmem : -(r / 2) ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr_pos)]
    linarith
  obtain ⟨hne, hz1, hz2⟩ := hsol (r / 2) (half_pos hr_pos)
  exact hne (huniq (-(r / 2)) hmem ![0, 0] ![(r / 2)⁻¹, 0] hz1 hz2)

end Counterexample

end Papers.arxiv_2210_01978
