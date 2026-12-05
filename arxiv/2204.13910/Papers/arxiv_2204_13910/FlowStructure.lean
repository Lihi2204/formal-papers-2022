module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
U. A. Rozikov, M. V. Velasco, and B. A. Narkuziev,
"Classification in a rotational flow of two-dimensional algebras", arXiv:2204.13910v3 (2024-01-18),
https://arxiv.org/abs/2204.13910. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_13910.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Flow Equations, Commutativity, and Isomorphism Reductions

Associativity of cubic matrix multiplications (`assocMul`, `typeCMul`), verification of the
Kolmogorov-Chapman equation and time homogeneity for the rotational flow `rotFlow`,
characterization and Lebesgue-nullity of its commutative locus, the change-of-basis isomorphism
system, its Case 1 and Case 2 reductions, and the distinguished algebra isomorphisms and
non-isomorphism `matA0Pos.Alg ≄ matA1.Alg`.

## Main declarations

- `CubicMatrix.assocMul_assoc`, `CubicMatrix.typeCMul_assoc`
- `RotationalFlow.rotMatrix2x2_mul`, `RotationalFlow.rotCubicMatrix_typeCMul`,
  `RotationalFlow.isFlowOfAlgebras_rotFlow`, `RotationalFlow.isTimeHomogeneous_rotFlow`
- `RotationalFlow.isCommutative_rotCubicMatrix_iff`, `RotationalFlow.cos_eq_neg_sin_iff`,
  `RotationalFlow.cos_eq_neg_sin_iff_of_nonneg`, `RotationalFlow.isCommutative_rotFlow_iff`,
  `RotationalFlow.volume_commLocus_rotFlow_eq_zero`
- `RotationalFlow.SolvesIsoSystem`, `RotationalFlow.solvesIsoSystem_def`,
  `RotationalFlow.solvesIsoSystem_iff`, `RotationalFlow.rotStructMatrix_changeBasis_gl2Mk_iff`,
  `RotationalFlow.nonempty_algEquiv_rotCubicMatrix_iff_exists_solvesIsoSystem`,
  `RotationalFlow.solvesIsoSystem_uv_eq`, `RotationalFlow.solvesIsoSystem_case1_sin_eq_zero`,
  `RotationalFlow.solvesIsoSystem_case1_sin_ne_zero`,
  `RotationalFlow.solvesIsoSystem_case1_cos_eq_zero`,
  `RotationalFlow.solvesIsoSystem_case1_generic`, `RotationalFlow.cos_eq_neg_sin_of_algEquiv`
- `RotationalFlow.matA1_algEquiv_matANeg1`, `RotationalFlow.matA0Pos_algEquiv_matA0Neg`,
  `RotationalFlow.matANeg2_algEquiv_matA2`, `RotationalFlow.not_nonempty_algEquiv_matA0Pos_matA1`

## Source correspondence

- `RVN_Class_flow.tex` (`arXiv:2204.13910v3`):
  `\eqref{1.1}` (`assocMul_assoc`), `\eqref{multC}` (`typeCMul_assoc`),
  `\eqref{2.3}`–`\eqref{2.5}` (`rotMatrix2x2_mul`, `rotCubicMatrix_typeCMul`,
  `isFlowOfAlgebras_rotFlow`, `isTimeHomogeneous_rotFlow`),
  commutativity & almost non-commutativity (`isCommutative_rotFlow_iff`,
  `volume_commLocus_rotFlow_eq_zero`),
  `\eqref{2.10}`–`\eqref{2.22}` (`SolvesIsoSystem`, `solvesIsoSystem_uv_eq`, Case 1/Case 2
  lemmas), and Proposition 1 (`matA1_algEquiv_matANeg1`, `matA0Pos_algEquiv_matA0Neg`,
  `matANeg2_algEquiv_matA2`, `not_nonempty_algEquiv_matA0Pos_matA1`).
-/

@[expose] public section

namespace Papers.arxiv_2204_13910

namespace CubicMatrix

/-! ### Associativity of cubic matrix multiplications -/

private lemma sum_ite_eq_ite {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (t : α) (f : R) :
    (∑ q : α, if P q then (if t = q then f else 0) else 0) = if P t then f else 0 := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro q _ hqt
    simp [hqt.symm]
  · simp

private lemma ite_sum3_ite {α β γ δ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid R] (P : Prop) [Decidable P] (Q : β → γ → Prop) [∀ y z, Decidable (Q y z)]
    (f : α → β → γ → δ → R) :
    (if P then ∑ x : α, ∑ y : β, ∑ z : γ, if Q y z then ∑ k : δ, f x y z k else 0 else 0) =
      ∑ y : β, ∑ z : γ,
        if P then (if Q y z then ∑ x : α, ∑ k : δ, f x y z k else 0) else 0 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hQ : Q y z <;> simp [hQ]
  · simp [hP]

private lemma sum4_rot {α R : Type*} [Fintype α] [AddCommMonoid R] (f : α → α → α → α → R) :
    (∑ q, ∑ z, ∑ x, ∑ y, f q z x y) = ∑ x, ∑ y, ∑ z, ∑ q, f q z x y := by
  rw [Finset.sum_comm]
  trans (∑ z, ∑ x, ∑ y, ∑ q, f q z x y)
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm

/-- Associativity of the `a`-indexed cubic matrix multiplication when `a` is associative. -/
theorem assocMul_assoc {R : Type*} {m : ℕ} [Semiring R] {a : Fin m → Fin m → Fin m}
    (ha : ∀ x y z : Fin m, a (a x y) z = a x (a y z)) (A B C : CubicMatrix R m) :
    (A.assocMul a B).assocMul a C = A.assocMul a (B.assocMul a C) := by
  ext i p r
  simp only [assocMul_entry, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
  have hlhs :
      (∑ q : Fin m, ∑ z : Fin m, if a q z = p then
        ∑ l : Fin m, ∑ x : Fin m, ∑ y : Fin m,
          if a x y = q then ∑ k : Fin m, A.entry i x k * B.entry k y l * C.entry l z r else 0
        else 0) =
      ∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, if a (a x y) z = p then
        ∑ l : Fin m, ∑ k : Fin m, A.entry i x k * B.entry k y l * C.entry l z r else 0 := by
    have h1 : _ = ∑ q : Fin m, ∑ z : Fin m, ∑ x : Fin m, ∑ y : Fin m,
        if a q z = p then (if a x y = q then
          ∑ l : Fin m, ∑ k : Fin m, A.entry i x k * B.entry k y l * C.entry l z r else 0)
        else 0 := Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦
      ite_sum3_ite (a q z = p) (fun x y ↦ a x y = q)
        (fun l x y k ↦ A.entry i x k * B.entry k y l * C.entry l z r)
    rw [h1, sum4_rot]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ sum_ite_eq_ite (fun q ↦ a q z = p) (a x y) _
  have hrhs :
      (∑ x : Fin m, ∑ q : Fin m, if a x q = p then
        ∑ k : Fin m, ∑ y : Fin m, ∑ z : Fin m,
          if a y z = q then ∑ l : Fin m, A.entry i x k * (B.entry k y l * C.entry l z r) else 0
        else 0) =
      ∑ x : Fin m, ∑ y : Fin m, ∑ z : Fin m, if a x (a y z) = p then
        ∑ k : Fin m, ∑ l : Fin m, A.entry i x k * (B.entry k y l * C.entry l z r) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : _ = ∑ q : Fin m, ∑ y : Fin m, ∑ z : Fin m,
        if a x q = p then (if a y z = q then
          ∑ k : Fin m, ∑ l : Fin m, A.entry i x k * (B.entry k y l * C.entry l z r) else 0)
        else 0 := Finset.sum_congr rfl fun q _ ↦
      ite_sum3_ite (a x q = p) (fun y z ↦ a y z = q)
        (fun k y z l ↦ A.entry i x k * (B.entry k y l * C.entry l z r))
    rw [h1, Finset.sum_comm]
    have h2 : (∑ y : Fin m, ∑ q : Fin m, ∑ z : Fin m,
          if a x q = p then (if a y z = q then
            ∑ k : Fin m, ∑ l : Fin m, A.entry i x k * (B.entry k y l * C.entry l z r) else 0)
          else 0) =
        ∑ y : Fin m, ∑ z : Fin m, ∑ q : Fin m,
          if a x q = p then (if a y z = q then
            ∑ k : Fin m, ∑ l : Fin m, A.entry i x k * (B.entry k y l * C.entry l z r) else 0)
          else 0 := Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    rw [h2]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦
      sum_ite_eq_ite (fun q ↦ a x q = p) (a y z) _
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  rw [ha x y z]
  split_ifs
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
  · rfl

/-- Associativity of type `C` cubic matrix multiplication. -/
theorem typeCMul_assoc {R : Type*} {m : ℕ} [Semiring R] (A B C : CubicMatrix R m) :
    (A.typeCMul B).typeCMul C = A.typeCMul (B.typeCMul C) := by
  ext i j r
  simp only [typeCMul_entry, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

end CubicMatrix

namespace RotationalFlow

/-! ### Flow equation and time homogeneity -/

/-- Multiplicative semigroup law for the `2 × 2` linear rotation matrices. -/
theorem rotMatrix2x2_mul (a b : ℝ) :
    rotMatrix2x2 a * rotMatrix2x2 b = rotMatrix2x2 (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      rotMatrix2x2_0_0, rotMatrix2x2_0_1, rotMatrix2x2_1_0, rotMatrix2x2_1_1,
      Real.cos_add, Real.sin_add] <;>
    ring

/-- Type `C` multiplication law for the rotational cubic matrices. -/
theorem rotCubicMatrix_typeCMul (a b : ℝ) :
    (rotCubicMatrix a).typeCMul (rotCubicMatrix b) = rotCubicMatrix (a + b) := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [CubicMatrix.typeCMul_entry, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, rotCubicMatrix_0_0_0, rotCubicMatrix_0_0_1, rotCubicMatrix_0_1_0,
      rotCubicMatrix_0_1_1, rotCubicMatrix_1_0_0, rotCubicMatrix_1_0_1, rotCubicMatrix_1_1_0,
      rotCubicMatrix_1_1_1, Real.cos_add, Real.sin_add] <;>
    ring

/-- The rotational family `rotFlow` is a flow of algebras of type `CubicMatrix.typeCMul`. -/
theorem isFlowOfAlgebras_rotFlow :
    CubicMatrix.IsFlowOfAlgebras CubicMatrix.typeCMul rotFlow := by
  rw [CubicMatrix.isFlowOfAlgebras_iff]
  intro s τ t _ _ _
  simp only [rotFlow_def, rotCubicMatrix_typeCMul]
  rw [show t - s = (τ - s) + (t - τ) by ring]

/-- The rotational flow `rotFlow` is time-homogeneous. -/
theorem isTimeHomogeneous_rotFlow : CubicMatrix.IsTimeHomogeneous rotFlow :=
  (CubicMatrix.isTimeHomogeneous_iff rotFlow).mpr ⟨rotCubicMatrix, fun s t _ _ ↦ rotFlow_def s t⟩

/-! ### Commutativity and almost non-commutativity -/

/-- The algebra `(rotCubicMatrix t).Alg` is commutative iff `cos t = -sin t`. -/
theorem isCommutative_rotCubicMatrix_iff (t : ℝ) :
    (∀ u v : (rotCubicMatrix t).Alg, u * v = v * u) ↔ Real.cos t = -Real.sin t := by
  rw [CubicMatrix.isCommutative_alg_iff]
  constructor
  · intro h
    simpa using h 0 1 0
  · intro h i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [h]

/-- Characterization of angles `t : ℝ` satisfying `cos t = -sin t`. -/
theorem cos_eq_neg_sin_iff (t : ℝ) :
    Real.cos t = -Real.sin t ↔ ∃ k : ℤ, t = 3 * Real.pi / 4 + Real.pi * k := by
  have hsin_eq : Real.sin (t + Real.pi / 4) =
      (Real.cos t + Real.sin t) * (Real.sqrt 2 / 2) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hr : (Real.sqrt 2 / 2 : ℝ) ≠ 0 := by positivity
  have h0 : Real.cos t = -Real.sin t ↔ Real.sin (t + Real.pi / 4) = 0 := by
    rw [hsin_eq, mul_eq_zero, or_iff_left hr]
    constructor <;> intro h <;> linarith
  rw [h0, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k + 1, ?_⟩
    push_cast
    ring

/-- Characterization of nonnegative angles `t : ℝ` satisfying `cos t = -sin t`. -/
theorem cos_eq_neg_sin_iff_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t = -Real.sin t ↔ ∃ n : ℕ, t = 3 * Real.pi / 4 + Real.pi * n := by
  rw [cos_eq_neg_sin_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hknonneg : (0 : ℤ) ≤ k := by
      by_contra hlt
      have hk1 : (k : ℝ) ≤ -1 := by
        exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    refine ⟨k.toNat, ?_⟩
    have hk_eq : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hknonneg
    rw [hk_eq]
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; rfl⟩

/-- For `s ≤ t`, `(rotFlow s t).Alg` is commutative iff `t = s + 3π/4 + πn` for some `n : ℕ`. -/
theorem isCommutative_rotFlow_iff {s t : ℝ} (hst : s ≤ t) :
    (∀ u v : (rotFlow s t).Alg, u * v = v * u) ↔
      ∃ n : ℕ, t = s + 3 * Real.pi / 4 + Real.pi * n := by
  rw [rotFlow_def, isCommutative_rotCubicMatrix_iff,
    cos_eq_neg_sin_iff_of_nonneg (sub_nonneg.mpr hst)]
  refine exists_congr fun n ↦ ?_
  constructor <;> intro h <;> linarith

/-- The commutative locus of `rotFlow` in `{(s, t) | 0 ≤ s ≤ t}` has Lebesgue measure zero. -/
theorem volume_commLocus_rotFlow_eq_zero :
    MeasureTheory.volume {p : ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (∀ u v : (rotFlow p.1 p.2).Alg, u * v = v * u)} = 0 := by
  refine MeasureTheory.measure_mono_null (t := ⋃ n : ℕ,
      {p : ℝ × ℝ | p.2 = p.1 + (3 * Real.pi / 4 + Real.pi * n)}) ?_ ?_
  · rintro ⟨s, t⟩ ⟨_, hst, hcomm⟩
    obtain ⟨n, hn⟩ := (isCommutative_rotFlow_iff hst).mp hcomm
    exact Set.mem_iUnion.mpr ⟨n, by simp only [Set.mem_ofPred_eq]; linarith⟩
  · refine MeasureTheory.measure_iUnion_null fun n ↦ ?_
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 = p.1 + (3 * Real.pi / 4 + Real.pi * n)} :=
      _root_.measurableSet_graph (measurable_id.add_const _)
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1 + (3 * Real.pi / 4 + Real.pi * n)} =
        {x + (3 * Real.pi / 4 + Real.pi * n)} := by
      ext y
      simp
    simp only [hpre, MeasureTheory.measure_singleton, Pi.zero_apply]

/-! ### Isomorphism polynomial system and Case 1 / Case 2 reductions -/

/-- Polynomial change-of-basis system characterizing isomorphisms between
`(rotCubicMatrix t₁).Alg` and `(rotCubicMatrix t₂).Alg`. -/
def SolvesIsoSystem (t₁ t₂ x₁ x₂ y₁ y₂ : ℝ) : Prop :=
  (x₁ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₂ ^ 2 - x₁ * x₂) * Real.sin t₁ =
      x₁ * Real.cos t₂ + y₁ * Real.sin t₂ ∧
  (x₂ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₁ ^ 2 - x₁ * x₂) * Real.sin t₁ =
      x₂ * Real.cos t₂ + y₂ * Real.sin t₂ ∧
  (x₁ * y₁ + x₁ * y₂) * Real.cos t₁ + (x₂ * y₂ - x₂ * y₁) * Real.sin t₁ =
      x₁ * Real.cos t₂ - y₁ * Real.sin t₂ ∧
  (x₂ * y₁ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₁ * y₂) * Real.sin t₁ =
      x₂ * Real.cos t₂ - y₂ * Real.sin t₂ ∧
  (x₁ * y₁ + x₂ * y₁) * Real.cos t₁ + (x₂ * y₂ - x₁ * y₂) * Real.sin t₁ =
      y₁ * Real.cos t₂ - x₁ * Real.sin t₂ ∧
  (x₁ * y₂ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₂ * y₁) * Real.sin t₁ =
      y₂ * Real.cos t₂ - x₂ * Real.sin t₂ ∧
  (y₁ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₂ ^ 2 - y₁ * y₂) * Real.sin t₁ =
      y₁ * Real.cos t₂ + x₁ * Real.sin t₂ ∧
  (y₂ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₁ ^ 2 - y₁ * y₂) * Real.sin t₁ =
      y₂ * Real.cos t₂ + x₂ * Real.sin t₂ ∧
  x₁ * y₂ ≠ x₂ * y₁

theorem solvesIsoSystem_def (t₁ t₂ x₁ x₂ y₁ y₂ : ℝ) :
    SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂ =
      ((x₁ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₂ ^ 2 - x₁ * x₂) * Real.sin t₁ =
          x₁ * Real.cos t₂ + y₁ * Real.sin t₂ ∧
      (x₂ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₁ ^ 2 - x₁ * x₂) * Real.sin t₁ =
          x₂ * Real.cos t₂ + y₂ * Real.sin t₂ ∧
      (x₁ * y₁ + x₁ * y₂) * Real.cos t₁ + (x₂ * y₂ - x₂ * y₁) * Real.sin t₁ =
          x₁ * Real.cos t₂ - y₁ * Real.sin t₂ ∧
      (x₂ * y₁ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₁ * y₂) * Real.sin t₁ =
          x₂ * Real.cos t₂ - y₂ * Real.sin t₂ ∧
      (x₁ * y₁ + x₂ * y₁) * Real.cos t₁ + (x₂ * y₂ - x₁ * y₂) * Real.sin t₁ =
          y₁ * Real.cos t₂ - x₁ * Real.sin t₂ ∧
      (x₁ * y₂ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₂ * y₁) * Real.sin t₁ =
          y₂ * Real.cos t₂ - x₂ * Real.sin t₂ ∧
      (y₁ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₂ ^ 2 - y₁ * y₂) * Real.sin t₁ =
          y₁ * Real.cos t₂ + x₁ * Real.sin t₂ ∧
      (y₂ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₁ ^ 2 - y₁ * y₂) * Real.sin t₁ =
          y₂ * Real.cos t₂ + x₂ * Real.sin t₂ ∧
      x₁ * y₂ ≠ x₂ * y₁) := rfl

@[simp, grind =] theorem solvesIsoSystem_iff (t₁ t₂ x₁ x₂ y₁ y₂ : ℝ) :
    SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂ ↔
      ((x₁ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₂ ^ 2 - x₁ * x₂) * Real.sin t₁ =
          x₁ * Real.cos t₂ + y₁ * Real.sin t₂ ∧
      (x₂ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₁ ^ 2 - x₁ * x₂) * Real.sin t₁ =
          x₂ * Real.cos t₂ + y₂ * Real.sin t₂ ∧
      (x₁ * y₁ + x₁ * y₂) * Real.cos t₁ + (x₂ * y₂ - x₂ * y₁) * Real.sin t₁ =
          x₁ * Real.cos t₂ - y₁ * Real.sin t₂ ∧
      (x₂ * y₁ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₁ * y₂) * Real.sin t₁ =
          x₂ * Real.cos t₂ - y₂ * Real.sin t₂ ∧
      (x₁ * y₁ + x₂ * y₁) * Real.cos t₁ + (x₂ * y₂ - x₁ * y₂) * Real.sin t₁ =
          y₁ * Real.cos t₂ - x₁ * Real.sin t₂ ∧
      (x₁ * y₂ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₂ * y₁) * Real.sin t₁ =
          y₂ * Real.cos t₂ - x₂ * Real.sin t₂ ∧
      (y₁ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₂ ^ 2 - y₁ * y₂) * Real.sin t₁ =
          y₁ * Real.cos t₂ + x₁ * Real.sin t₂ ∧
      (y₂ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₁ ^ 2 - y₁ * y₂) * Real.sin t₁ =
          y₂ * Real.cos t₂ + x₂ * Real.sin t₂ ∧
      x₁ * y₂ ≠ x₂ * y₁) := Iff.rfl

private lemma gl2_pair_eq_iff {x₁ x₂ y₁ y₂ P Q R S : ℝ} (hd : x₁ * y₂ - y₁ * x₂ ≠ 0) :
    ((y₂ * P - y₁ * Q) * (x₁ * y₂ - y₁ * x₂)⁻¹ = R ∧
      (-x₂ * P + x₁ * Q) * (x₁ * y₂ - y₁ * x₂)⁻¹ = S) ↔
      (P = x₁ * R + y₁ * S ∧ Q = x₂ * R + y₂ * S) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : y₂ * P - y₁ * Q = R * (x₁ * y₂ - y₁ * x₂) := by
      rw [← h1, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    have h2' : -x₂ * P + x₁ * Q = S * (x₁ * y₂ - y₁ * x₂) := by
      rw [← h2, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    exact ⟨mul_left_cancel₀ hd (by linear_combination x₁ * h1' + y₁ * h2'),
      mul_left_cancel₀ hd (by linear_combination x₂ * h1' + y₂ * h2')⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · trans R * ((x₁ * y₂ - y₁ * x₂) * (x₁ * y₂ - y₁ * x₂)⁻¹); · ring
      rw [mul_inv_cancel₀ hd, mul_one]
    · trans S * ((x₁ * y₂ - y₁ * x₂) * (x₁ * y₂ - y₁ * x₂)⁻¹); · ring
      rw [mul_inv_cancel₀ hd, mul_one]

/-- Change of basis of `rotStructMatrix t₁` by `gl2Mk x₁ y₁ x₂ y₂ hdet` yields
`rotStructMatrix t₂` iff `(x₁, x₂, y₁, y₂)` solves `SolvesIsoSystem t₁ t₂`. -/
theorem rotStructMatrix_changeBasis_gl2Mk_iff {t₁ t₂ x₁ x₂ y₁ y₂ : ℝ}
    (hdet : x₁ * y₂ - y₁ * x₂ ≠ 0) :
    (rotStructMatrix t₁).changeBasis (TwoDimAlgebra.gl2Mk x₁ y₁ x₂ y₂ hdet) =
      rotStructMatrix t₂ ↔ SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂ := by
  have hdet' : x₁ * y₂ ≠ x₂ * y₁ := fun h ↦ hdet (by linarith)
  rw [TwoDimAlgebra.StructMatrix.ext_iff, solvesIsoSystem_iff]
  simp only [TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₁,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₂,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₃,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₄,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₁,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₂,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₃,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₄,
    rotStructMatrix_α₁, rotStructMatrix_α₂, rotStructMatrix_α₃, rotStructMatrix_α₄,
    rotStructMatrix_β₁, rotStructMatrix_β₂, rotStructMatrix_β₃, rotStructMatrix_β₄]
  have hp1 := gl2_pair_eq_iff (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (P := (x₁ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₂ ^ 2 - x₁ * x₂) * Real.sin t₁)
    (Q := (x₂ ^ 2 + x₁ * x₂) * Real.cos t₁ + (x₁ ^ 2 - x₁ * x₂) * Real.sin t₁)
    (R := Real.cos t₂) (S := Real.sin t₂) hdet
  have hp2 := gl2_pair_eq_iff (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (P := (x₁ * y₁ + x₁ * y₂) * Real.cos t₁ + (x₂ * y₂ - x₂ * y₁) * Real.sin t₁)
    (Q := (x₂ * y₁ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₁ * y₂) * Real.sin t₁)
    (R := Real.cos t₂) (S := -Real.sin t₂) hdet
  have hp3 := gl2_pair_eq_iff (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (P := (x₁ * y₁ + x₂ * y₁) * Real.cos t₁ + (x₂ * y₂ - x₁ * y₂) * Real.sin t₁)
    (Q := (x₁ * y₂ + x₂ * y₂) * Real.cos t₁ + (x₁ * y₁ - x₂ * y₁) * Real.sin t₁)
    (R := -Real.sin t₂) (S := Real.cos t₂) hdet
  have hp4 := gl2_pair_eq_iff (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    (P := (y₁ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₂ ^ 2 - y₁ * y₂) * Real.sin t₁)
    (Q := (y₂ ^ 2 + y₁ * y₂) * Real.cos t₁ + (y₁ ^ 2 - y₁ * y₂) * Real.sin t₁)
    (R := Real.sin t₂) (S := Real.cos t₂) hdet
  constructor
  · rintro ⟨ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4⟩
    obtain ⟨e1, e2⟩ := hp1.mp ⟨by linear_combination ha1, by linear_combination hb1⟩
    obtain ⟨e3, e4⟩ := hp2.mp ⟨by linear_combination ha2, by linear_combination hb2⟩
    obtain ⟨e5, e6⟩ := hp3.mp ⟨by linear_combination ha3, by linear_combination hb3⟩
    obtain ⟨e7, e8⟩ := hp4.mp ⟨by linear_combination ha4, by linear_combination hb4⟩
    refine ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3,
      by linear_combination e4, by linear_combination e5, by linear_combination e6,
      by linear_combination e7, by linear_combination e8, hdet'⟩
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, _⟩
    obtain ⟨ha1, hb1⟩ := hp1.mpr ⟨by linear_combination e1, by linear_combination e2⟩
    obtain ⟨ha2, hb2⟩ := hp2.mpr ⟨by linear_combination e3, by linear_combination e4⟩
    obtain ⟨ha3, hb3⟩ := hp3.mpr ⟨by linear_combination e5, by linear_combination e6⟩
    obtain ⟨ha4, hb4⟩ := hp4.mpr ⟨by linear_combination e7, by linear_combination e8⟩
    refine ⟨by linear_combination ha1, by linear_combination ha2, by linear_combination ha3,
      by linear_combination ha4, by linear_combination hb1, by linear_combination hb2,
      by linear_combination hb3, by linear_combination hb4⟩

/-- Two rotational algebras `(rotCubicMatrix t₁).Alg` and `(rotCubicMatrix t₂).Alg` are
isomorphic iff `SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂` has a solution. -/
theorem nonempty_algEquiv_rotCubicMatrix_iff_exists_solvesIsoSystem (t₁ t₂ : ℝ) :
    Nonempty ((rotCubicMatrix t₁).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t₂).Alg) ↔
      ∃ x₁ x₂ y₁ y₂ : ℝ, SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂ := by
  have heq : Nonempty ((rotCubicMatrix t₁).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t₂).Alg) ↔
      Nonempty ((rotStructMatrix t₁).Alg ≃ₙₐ[ℝ] (rotStructMatrix t₂).Alg) := by
    rw [rotStructMatrix_def, rotStructMatrix_def]
    exact ⟨fun ⟨e⟩ ↦ ⟨((rotCubicMatrix t₁).toStructMatrixAlgEquiv.symm.trans e).trans
        (rotCubicMatrix t₂).toStructMatrixAlgEquiv⟩,
      fun ⟨e⟩ ↦ ⟨((rotCubicMatrix t₁).toStructMatrixAlgEquiv.trans e).trans
        (rotCubicMatrix t₂).toStructMatrixAlgEquiv.symm⟩⟩
  rw [heq, TwoDimAlgebra.StructMatrix.nonempty_algEquiv_iff_exists_changeBasis]
  constructor
  · rintro ⟨g, hg⟩
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g
    have hg_eq : g = TwoDimAlgebra.gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) hdet := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hg_eq] at hg
    exact ⟨g 0 0, g 1 0, g 0 1, g 1 1, (rotStructMatrix_changeBasis_gl2Mk_iff hdet).mp hg⟩
  · rintro ⟨x₁, x₂, y₁, y₂, h⟩
    have hdet : x₁ * y₂ - y₁ * x₂ ≠ 0 := fun h0 ↦
      (solvesIsoSystem_iff _ _ _ _ _ _).mp h |>.2.2.2.2.2.2.2.2 (by linarith)
    exact ⟨TwoDimAlgebra.gl2Mk x₁ y₁ x₂ y₂ hdet,
      (rotStructMatrix_changeBasis_gl2Mk_iff hdet).mpr h⟩

/-- Sum-and-difference reduction of `SolvesIsoSystem` in `u = x₁ + x₂`, `v = y₁ + y₂`,
`α = x₁ - x₂`, and `β = y₁ - y₂`. -/
theorem solvesIsoSystem_uv_eq {t₁ t₂ x₁ x₂ y₁ y₂ : ℝ}
    (h : SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂) :
    let u := x₁ + x₂
    let v := y₁ + y₂
    let α := x₁ - x₂
    let β := y₁ - y₂
    u ^ 2 + v ^ 2 ≠ 0 ∧ α ^ 2 + β ^ 2 ≠ 0 ∧ α * v ≠ u * β ∧
    u ^ 2 * Real.cos t₁ + α ^ 2 * Real.sin t₁ = u * Real.cos t₂ + v * Real.sin t₂ ∧
    u * v * Real.cos t₁ + α * β * Real.sin t₁ = u * Real.cos t₂ - v * Real.sin t₂ ∧
    u * v * Real.cos t₁ + α * β * Real.sin t₁ = v * Real.cos t₂ - u * Real.sin t₂ ∧
    v ^ 2 * Real.cos t₁ + β ^ 2 * Real.sin t₁ = v * Real.cos t₂ + u * Real.sin t₂ ∧
    (u - v) * (Real.cos t₂ + Real.sin t₂) = 0 := by
  rcases (solvesIsoSystem_iff _ _ _ _ _ _).mp h with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdet⟩
  dsimp only
  have hdet' : (x₁ - x₂) * (y₁ + y₂) ≠ (x₁ + x₂) * (y₁ - y₂) := fun heq ↦
    hdet (by linarith)
  have huv : (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2 ≠ 0 := fun h0 ↦ by
    have hu : x₁ + x₂ = 0 := by nlinarith
    have hv : y₁ + y₂ = 0 := by nlinarith
    exact hdet' (by simp [hu, hv])
  have hαβ : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≠ 0 := fun h0 ↦ by
    have hα : x₁ - x₂ = 0 := by nlinarith
    have hβ : y₁ - y₂ = 0 := by nlinarith
    exact hdet' (by simp [hα, hβ])
  refine ⟨huv, hαβ, hdet', by linear_combination h1 + h2, by linear_combination h3 + h4,
    by linear_combination h5 + h6, by linear_combination h7 + h8,
    by linear_combination -(h3 + h4) + (h5 + h6)⟩

/-- In the `x₁ + x₂ = y₁ + y₂` branch, `sin t₁ = 0` forces `sin t₂ = 0`. -/
theorem solvesIsoSystem_case1_sin_eq_zero {t₁ t₂ x₁ x₂ y₁ y₂ : ℝ}
    (h : SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂) (huv : x₁ + x₂ = y₁ + y₂)
    (hsin : Real.sin t₁ = 0) : Real.sin t₂ = 0 := by
  obtain ⟨huv2, _, _, he1, he2, _, _, _⟩ := solvesIsoSystem_uv_eq h
  have hu0 : x₁ + x₂ ≠ 0 := fun h0 ↦ huv2 (by simp [← huv, h0])
  rw [← huv, hsin] at he1 he2
  have hsin2 : (x₁ + x₂) * Real.sin t₂ = 0 := by linear_combination (he2 - he1) / 2
  exact (mul_eq_zero.mp hsin2).resolve_left hu0

/-- In the `x₁ + x₂ = y₁ + y₂` branch with `sin t₁ ≠ 0`, `x₁ = y₂`, `x₂ = y₁`, and the
sum-difference equations simplify to two trigonometric identities. -/
theorem solvesIsoSystem_case1_sin_ne_zero {t₁ t₂ x₁ x₂ y₁ y₂ : ℝ}
    (h : SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂) (huv : x₁ + x₂ = y₁ + y₂)
    (hsin : Real.sin t₁ ≠ 0) :
    x₁ = y₂ ∧ x₂ = y₁ ∧ (x₁ + x₂) * Real.cos t₁ = Real.cos t₂ ∧
      (x₁ - x₂) ^ 2 * Real.sin t₁ = (x₁ + x₂) * Real.sin t₂ := by
  obtain ⟨huv2, _, hdet', he1, he2, _, he4, _⟩ := solvesIsoSystem_uv_eq h
  have hu0 : x₁ + x₂ ≠ 0 := fun h0 ↦ huv2 (by simp [← huv, h0])
  rw [← huv] at hdet' he1 he2 he4
  have hsq : ((x₁ - x₂) ^ 2 - (y₁ - y₂) ^ 2) * Real.sin t₁ = 0 := by
    linear_combination he1 - he4
  have hdiff : (x₁ - x₂ - (y₁ - y₂)) * (x₁ - x₂ + (y₁ - y₂)) = 0 := by
    linear_combination (mul_eq_zero.mp hsq).resolve_right hsin
  have hne : x₁ - x₂ - (y₁ - y₂) ≠ 0 := fun h0 ↦
    hdet' (by linear_combination (x₁ + x₂) * h0)
  have hsum : (x₁ - x₂) + (y₁ - y₂) = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
  have hx1y2 : x₁ = y₂ := by linarith
  have hx2y1 : x₂ = y₁ := by linarith
  have hβ : y₁ - y₂ = -(x₁ - x₂) := by linarith
  rw [hβ] at he2
  have hcos_mul : (x₁ + x₂) * ((x₁ + x₂) * Real.cos t₁) = (x₁ + x₂) * Real.cos t₂ := by
    linear_combination (he1 + he2) / 2
  have hcos_eq : (x₁ + x₂) * Real.cos t₁ = Real.cos t₂ := mul_left_cancel₀ hu0 hcos_mul
  have hsin_eq : (x₁ - x₂) ^ 2 * Real.sin t₁ = (x₁ + x₂) * Real.sin t₂ := by
    linear_combination (he1 - he2) / 2
  exact ⟨hx1y2, hx2y1, hcos_eq, hsin_eq⟩

/-- In the `x₁ + x₂ = y₁ + y₂` branch with `sin t₁ ≠ 0` and `cos t₁ = 0`, `cos t₂ = 0`. -/
theorem solvesIsoSystem_case1_cos_eq_zero {t₁ t₂ x₁ x₂ y₁ y₂ : ℝ}
    (h : SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂) (huv : x₁ + x₂ = y₁ + y₂)
    (hsin : Real.sin t₁ ≠ 0) (hcos : Real.cos t₁ = 0) : Real.cos t₂ = 0 := by
  have hcos_eq := (solvesIsoSystem_case1_sin_ne_zero h huv hsin).2.2.1
  rw [hcos, mul_zero] at hcos_eq
  exact hcos_eq.symm

/-- In the generic `x₁ + x₂ = y₁ + y₂` branch with `sin t₁ ≠ 0` and `cos t₁ ≠ 0`, both
`cos t₂` and `sin t₂` are nonzero, `sin (t₂ - t₁) = 0`, and the transformation matrix is
diagonal or anti-diagonal with nonzero entries `cos t₂ / cos t₁`. -/
theorem solvesIsoSystem_case1_generic {t₁ t₂ x₁ x₂ y₁ y₂ : ℝ}
    (h : SolvesIsoSystem t₁ t₂ x₁ x₂ y₁ y₂) (huv : x₁ + x₂ = y₁ + y₂)
    (hsin : Real.sin t₁ ≠ 0) (hcos : Real.cos t₁ ≠ 0) :
    Real.cos t₂ ≠ 0 ∧ Real.sin t₂ ≠ 0 ∧ Real.sin (t₂ - t₁) = 0 ∧
      ((x₂ = 0 ∧ y₁ = 0 ∧ x₁ = y₂ ∧ x₁ = Real.cos t₂ / Real.cos t₁) ∨
        (x₁ = 0 ∧ y₂ = 0 ∧ x₂ = y₁ ∧ x₂ = Real.cos t₂ / Real.cos t₁)) := by
  obtain ⟨hx1y2, hx2y1, hcos_eq, hsin_eq⟩ := solvesIsoSystem_case1_sin_ne_zero h huv hsin
  rcases (solvesIsoSystem_iff _ _ _ _ _ _).mp h with ⟨h1, h2, _, _, _, _, _, _, hdet⟩
  have hu0 : x₁ + x₂ ≠ 0 := fun h0 ↦
    hdet (by subst hx1y2; subst hx2y1; linear_combination (x₁ - x₂) * h0)
  have hα0 : x₁ - x₂ ≠ 0 := fun h0 ↦
    hdet (by subst hx1y2; subst hx2y1; linear_combination (x₁ + x₂) * h0)
  have hcos2 : Real.cos t₂ ≠ 0 := by
    rw [← hcos_eq]
    exact mul_ne_zero hu0 hcos
  have hsin2 : Real.sin t₂ ≠ 0 := by
    intro h0
    have hmul0 : (x₁ - x₂) ^ 2 * Real.sin t₁ = 0 := by rw [hsin_eq, h0, mul_zero]
    exact hα0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right hsin))
  have hx1x2 : 2 * (x₁ * x₂) * Real.sin t₂ = 0 := by
    rw [← hx2y1, ← hcos_eq] at h1
    rw [← hx1y2, ← hcos_eq] at h2
    linear_combination -(x₁ * h1 + x₂ * h2)
  have hprod0 : x₁ * x₂ = 0 := by
    have hmul : (x₁ * x₂) * Real.sin t₂ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hsin2
  have hsin2_eq : (x₁ + x₂) * Real.sin t₁ = Real.sin t₂ := by
    apply mul_left_cancel₀ hu0
    linear_combination hsin_eq + 4 * hprod0 * Real.sin t₁
  have hsin_sub : Real.sin (t₂ - t₁) = 0 := by
    rw [Real.sin_sub, ← hsin2_eq, ← hcos_eq]
    ring
  refine ⟨hcos2, hsin2, hsin_sub, ?_⟩
  rcases mul_eq_zero.mp hprod0 with hx1 | hx2
  · right
    refine ⟨hx1, ?_, hx2y1, ?_⟩
    · rw [hx1] at hx1y2; exact hx1y2.symm
    · rw [hx1, zero_add] at hcos_eq
      exact (eq_div_iff hcos).mpr hcos_eq
  · left
    refine ⟨hx2, ?_, hx1y2, ?_⟩
    · rw [hx2] at hx2y1; exact hx2y1.symm
    · rw [hx2, add_zero] at hcos_eq
      exact (eq_div_iff hcos).mpr hcos_eq

/-- If `(rotCubicMatrix t₁).Alg` is isomorphic to `(rotCubicMatrix t₂).Alg` and
`cos t₂ = -sin t₂`, then `cos t₁ = -sin t₁`. -/
theorem cos_eq_neg_sin_of_algEquiv {t₁ t₂ : ℝ}
    (h : Nonempty ((rotCubicMatrix t₁).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t₂).Alg))
    (h2 : Real.cos t₂ = -Real.sin t₂) : Real.cos t₁ = -Real.sin t₁ := by
  obtain ⟨e⟩ := h
  have hc2 : ∀ u v : (rotCubicMatrix t₂).Alg, u * v = v * u :=
    (isCommutative_rotCubicMatrix_iff t₂).mpr h2
  refine (isCommutative_rotCubicMatrix_iff t₁).mp fun u v ↦ e.injective ?_
  rw [map_mul, map_mul, hc2]

/-! ### Distinguished isomorphisms and non-isomorphism -/

private lemma neg_algEquiv_of_toStructMatrix {Q₁ Q₂ : CubicMatrix ℝ 2}
    (h : Q₁.toStructMatrix.changeBasis
      (TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num)) = Q₂.toStructMatrix) :
    Nonempty (Q₁.Alg ≃ₙₐ[ℝ] Q₂.Alg) := by
  have he : Nonempty (Q₁.toStructMatrix.Alg ≃ₙₐ[ℝ] Q₂.toStructMatrix.Alg) :=
    (TwoDimAlgebra.StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr
      ⟨TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num), h⟩
  obtain ⟨e⟩ := he
  exact ⟨(Q₁.toStructMatrixAlgEquiv.trans e).trans Q₂.toStructMatrixAlgEquiv.symm⟩

private lemma changeBasis_negOne (M : TwoDimAlgebra.StructMatrix ℝ) :
    M.changeBasis (TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num)) =
      ⟨-M.α₁, -M.α₂, -M.α₃, -M.α₄, -M.β₁, -M.β₂, -M.β₃, -M.β₄⟩ := by
  ext <;> simp [TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₁,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₂,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₃,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₄,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₁,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₂,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₃,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₄]

/-- `matA1.Alg` and `matANeg1.Alg` are isomorphic via negation on both basis vectors. -/
theorem matA1_algEquiv_matANeg1 : Nonempty (matA1.Alg ≃ₙₐ[ℝ] matANeg1.Alg) := by
  refine neg_algEquiv_of_toStructMatrix ?_
  rw [changeBasis_negOne, toStructMatrix_matA1, toStructMatrix_matANeg1]
  ext <;> simp

/-- `matA0Pos.Alg` and `matA0Neg.Alg` are isomorphic via negation on both basis vectors. -/
theorem matA0Pos_algEquiv_matA0Neg : Nonempty (matA0Pos.Alg ≃ₙₐ[ℝ] matA0Neg.Alg) := by
  refine neg_algEquiv_of_toStructMatrix ?_
  rw [changeBasis_negOne, toStructMatrix_matA0Pos, toStructMatrix_matA0Neg]
  ext <;> simp

/-- `matANeg2.Alg` and `matA2.Alg` are isomorphic via negation on both basis vectors. -/
theorem matANeg2_algEquiv_matA2 : Nonempty (matANeg2.Alg ≃ₙₐ[ℝ] matA2.Alg) := by
  refine neg_algEquiv_of_toStructMatrix ?_
  rw [changeBasis_negOne, toStructMatrix_matANeg2, toStructMatrix_matA2]
  ext <;> simp

/-- `matA0Pos.Alg` and `matA1.Alg` are not isomorphic. -/
theorem not_nonempty_algEquiv_matA0Pos_matA1 :
    ¬ Nonempty (matA0Pos.Alg ≃ₙₐ[ℝ] matA1.Alg) := by
  rintro ⟨e⟩
  have hEquiv : Nonempty (matA0Pos.toStructMatrix.Alg ≃ₙₐ[ℝ] matA1.toStructMatrix.Alg) :=
    ⟨(matA0Pos.toStructMatrixAlgEquiv.symm.trans e).trans matA1.toStructMatrixAlgEquiv⟩
  obtain ⟨g, hg⟩ :=
    (TwoDimAlgebra.StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mp hEquiv
  have hrt := congrArg TwoDimAlgebra.StructMatrix.rightTrace₁ hg
  rw [TwoDimAlgebra.StructMatrix.rightTrace₁_changeBasis] at hrt
  simp only [TwoDimAlgebra.StructMatrix.rightTrace₁_def,
    TwoDimAlgebra.StructMatrix.rightTrace₂_def, toStructMatrix_matA0Pos,
    toStructMatrix_matA1] at hrt
  norm_num at hrt

end RotationalFlow

end Papers.arxiv_2204_13910
