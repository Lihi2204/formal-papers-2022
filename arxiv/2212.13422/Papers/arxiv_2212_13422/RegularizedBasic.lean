module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.EuclideanTools
public import Papers.arxiv_2212_13422.CCOP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Regularized Continuous Reformulation: Feasibility, Index Sets, and MPOC-LICQ

Foundations of the regularized continuous reformulation $\mathcal{R}(c, \varepsilon)$ from
Section 3 of Lämmel and Shikhman ("Global aspects of the continuous reformulation for
cardinality-constrained optimization problems", arXiv:2212.13422), covering the regularized
objective, feasibility, orthogonality index sets, Assumption 1, the equality-constrained local
branch NLP, and Theorem 1 (equivalence of CC-LICQ and MPOC-LICQ), all proved in Lean with
standard axioms.

## Main declarations

- **Regularized problem, index sets, and Assumption 1**: `a00`, `a01`, `a10`, `upperSet`,
  `CCOP.regObj`, `CCOP.IsRegFeasible`, `CCOP.regFeasibleSet`, `CCOP.IsAssump1`,
  `CCOP.IsRegFeasible.l0Norm_le_s`, `CCOP.IsRegFeasible.isFeasible_ccop`,
  `CCOP.exists_regFeasible_of_isFeasible`.
- **MPOC-LICQ and CC-LICQ equivalence**: `CCOP.sumActSet`, `CCOP.HasMPOCLICQ`,
  `CCOP.regBranchNLP`, `CCOP.hasMPOCLICQ_iff_nonlinearProgram_hasLICQ`,
  `CCOP.hasMPOCLICQ_iff_forall_sum_eq_zero`, `CCOP.HasCCLICQ.hasMPOCLICQ_of_isRegFeasible`,
  `CCOP.HasMPOCLICQ.hasCCLICQ_of_isRegFeasible`, `CCOP.hasCCLICQ_iff_hasMPOCLICQ`,
  `CCOP.hasCCLICQ_iff_forall_isRegFeasible`.

## Source correspondence

- Section 3 ($\mathcal{R}(c, \varepsilon)$, orthogonality index sets, Assumption 1):
  `CCOP.regObj`, `CCOP.IsRegFeasible`, `a00`, `a01`, `a10`, `upperSet`, `CCOP.IsAssump1`,
  `CCOP.exists_regFeasible_of_isFeasible`.
- Section 3 (MPOC-LICQ and CC-LICQ equivalence, Theorem 1): `CCOP.HasMPOCLICQ`,
  `CCOP.hasCCLICQ_iff_hasMPOCLICQ`, `CCOP.hasCCLICQ_iff_forall_isRegFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Regularized Objective, Feasibility, and Orthogonality Index Sets -/

section IndexSets

private lemma eVec_eq_coordVec {n : ℕ} (i : Fin n) : eVec i = coordVec i := by
  rw [eVec_def, coordVec_def]

/-- The biactive orthogonality index set
$a_{00}(x, y) = \{i \in \{0, \dots, n-1\} \mid x_i = 0 \land y_i = 0\}$. -/
noncomputable def a00 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i = 0 ∧ y i = 0

theorem a00_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i = 0 ∧ y i = 0] :
    a00 x y = Finset.univ.filter fun i ↦ x i = 0 ∧ y i = 0 := by
  ext i; simp [a00]

@[simp, grind =] theorem mem_a00_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ a00 x y ↔ x i = 0 ∧ y i = 0 := by
  classical simp [a00]

/-- The orthogonality index set
$a_{01}(x, y) = \{i \in \{0, \dots, n-1\} \mid x_i = 0 \land y_i > 0\}$. -/
noncomputable def a01 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i = 0 ∧ 0 < y i

theorem a01_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i = 0 ∧ 0 < y i] :
    a01 x y = Finset.univ.filter fun i ↦ x i = 0 ∧ 0 < y i := by
  ext i; simp [a01]

@[simp, grind =] theorem mem_a01_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ a01 x y ↔ x i = 0 ∧ 0 < y i := by
  classical simp [a01]

/-- The orthogonality index set
$a_{10}(x, y) = \{i \in \{0, \dots, n-1\} \mid x_i \ne 0 \land y_i = 0\}$. -/
noncomputable def a10 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i = 0

theorem a10_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i ≠ 0 ∧ y i = 0] :
    a10 x y = Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i = 0 := by
  ext i; simp [a10]

@[simp, grind =] theorem mem_a10_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ a10 x y ↔ x i ≠ 0 ∧ y i = 0 := by
  classical simp [a10]

/-- The active upper-bound index set
$\mathcal{E}(y) = \{i \in \{0, \dots, n-1\} \mid y_i = 1 + \varepsilon\}$. -/
noncomputable def upperSet {n : ℕ} (eps : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ y i = 1 + eps

theorem upperSet_def {n : ℕ} (eps : ℝ) (y : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ y i = 1 + eps] :
    upperSet eps y = Finset.univ.filter fun i ↦ y i = 1 + eps := by
  ext i; simp [upperSet]

@[simp, grind =] theorem mem_upperSet_iff {n : ℕ} {eps : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} : i ∈ upperSet eps y ↔ y i = 1 + eps := by
  classical simp [upperSet]

theorem disjoint_a00_a01 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Disjoint (a00 x y) (a01 x y) :=
  Finset.disjoint_left.2 fun _ h0 h1 ↦ by
    rw [mem_a00_iff] at h0; rw [mem_a01_iff] at h1; linarith

theorem disjoint_a01_a00 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Disjoint (a01 x y) (a00 x y) :=
  (disjoint_a00_a01 x y).symm

theorem disjoint_a00_a10 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Disjoint (a00 x y) (a10 x y) :=
  Finset.disjoint_left.2 fun _ h0 h1 ↦ by
    rw [mem_a00_iff] at h0; rw [mem_a10_iff] at h1; exact h1.1 h0.1

theorem disjoint_a01_a10 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Disjoint (a01 x y) (a10 x y) :=
  Finset.disjoint_left.2 fun _ h0 h1 ↦ by
    rw [mem_a01_iff] at h0; rw [mem_a10_iff] at h1; exact h1.1 h0.1

theorem disjoint_a10_a00 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Disjoint (a10 x y) (a00 x y) :=
  (disjoint_a00_a10 x y).symm

theorem a01_union_a00_eq_vanishingSet {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, 0 ≤ y i) : a01 x y ∪ a00 x y = vanishingSet x := by
  ext i
  simp only [Finset.mem_union, mem_a01_iff, mem_a00_iff, mem_vanishingSet_iff]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases (hy i).lt_or_eq with hpos | heq
    · exact Or.inl ⟨hx, hpos⟩
    · exact Or.inr ⟨hx, heq.symm⟩

end IndexSets

namespace CCOP

section RegularizedBasic
variable {n : ℕ} {P Q : Type*}

/-- The regularized objective $f(x) + \langle c, y \rangle$ for $\mathcal{R}(c, \varepsilon)$
on `PairSpace n`. -/
noncomputable def regObj (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (z : PairSpace n) : ℝ :=
  C.f (fstVec z) + ⟪c, sndVec z⟫_ℝ

theorem regObj_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) :
    C.regObj c = fun z ↦ C.f (fstVec z) + ⟪c, sndVec z⟫_ℝ := rfl

@[simp, grind =] theorem regObj_apply (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (z : PairSpace n) : C.regObj c z = C.f (fstVec z) + ⟪c, sndVec z⟫_ℝ := rfl

@[grind =] theorem regObj_pairVec (C : CCOP n P Q) (c x y : EuclideanSpace ℝ (Fin n)) :
    C.regObj c (pairVec x y) = C.f x + ⟪c, y⟫_ℝ := by
  simp [regObj_apply]

theorem contDiffAt_regObj {C : CCOP n P Q} (c : EuclideanSpace ℝ (Fin n)) {z : PairSpace n}
    (hf : ContDiffAt ℝ 2 C.f (fstVec z)) : ContDiffAt ℝ 2 (C.regObj c) z :=
  (contDiffAt_comp_fstVec hf).add (contDiff_inner_const_sndVec 2 c).contDiffAt

theorem fderiv_regObj (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) {z : PairSpace n}
    (hf : DifferentiableAt ℝ C.f (fstVec z)) :
    fderiv ℝ (C.regObj c) z =
      (fderiv ℝ C.f (fstVec z)).comp (fstVecL n) +
        InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ C.f (fstVec w))
      ((fderiv ℝ C.f (fstVec z)).comp (fstVecL n)) z := by
    rw [← fderiv_comp_fstVec C.f z]
    exact ((differentiableAt_comp_fstVec_iff).2 hf).hasFDerivAt
  exact (h1.fun_add (hasFDerivAt_const_inner_sndVec c z)).fderiv

theorem gradient_regObj (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) {z : PairSpace n}
    (hf : DifferentiableAt ℝ C.f (fstVec z)) :
    ∇ (C.regObj c) z = pairVec (∇ C.f (fstVec z)) c := by
  apply (InnerProductSpace.toDual ℝ (PairSpace n)).injective
  rw [toDual_gradient, C.fderiv_regObj c hf]
  ext w
  calc
    (fderiv ℝ C.f (fstVec z) ∘L fstVecL n +
        InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 c)) w
      = ⟪∇ C.f (fstVec z), fstVec w⟫_ℝ + ⟪pairVec 0 c, pairVec (fstVec w) (sndVec w)⟫_ℝ := by
          rw [add_apply, ContinuousLinearMap.comp_apply, fstVecL_apply,
            InnerProductSpace.toDual_apply_apply, ← toDual_gradient,
            InnerProductSpace.toDual_apply_apply, pairVec_fstVec_sndVec]
    _ = ⟪pairVec (∇ C.f (fstVec z)) c, pairVec (fstVec w) (sndVec w)⟫_ℝ := by
          rw [inner_pairVec, inner_pairVec, inner_zero_left, zero_add]
    _ = InnerProductSpace.toDual ℝ (PairSpace n) (pairVec (∇ C.f (fstVec z)) c) w := by
          rw [InnerProductSpace.toDual_apply_apply, pairVec_fstVec_sndVec]

/-- Feasibility predicate for the regularized continuous reformulation
$\mathcal{R}(c, \varepsilon)$ at `(x, y)`. -/
def IsRegFeasible (C : CCOP n P Q) (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) ∧ ((n : ℝ) - (C.s : ℝ)) ≤ (∑ i : Fin n, y i) ∧
    (∀ i : Fin n, x i * y i = 0) ∧ (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ 1 + eps)

theorem isRegFeasible_def (C : CCOP n P Q) (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsRegFeasible eps x y = ((∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) ∧
      ((n : ℝ) - (C.s : ℝ)) ≤ (∑ i : Fin n, y i) ∧ (∀ i : Fin n, x i * y i = 0) ∧
      (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ 1 + eps)) := rfl

@[simp, grind =] theorem isRegFeasible_iff (C : CCOP n P Q) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.IsRegFeasible eps x y ↔ (∀ p, C.h p x = 0) ∧ (∀ q, 0 ≤ C.g q x) ∧
      ((n : ℝ) - (C.s : ℝ)) ≤ (∑ i : Fin n, y i) ∧ (∀ i : Fin n, x i * y i = 0) ∧
      (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ 1 + eps) := Iff.rfl

theorem IsRegFeasible.h_eq {C : CCOP n P Q} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : C.IsRegFeasible eps x y) (p : P) : C.h p x = 0 := hf.1 p

theorem IsRegFeasible.g_nonneg {C : CCOP n P Q} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : C.IsRegFeasible eps x y) (q : Q) : 0 ≤ C.g q x := hf.2.1 q

theorem IsRegFeasible.sum_ge {C : CCOP n P Q} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : C.IsRegFeasible eps x y) : ((n : ℝ) - (C.s : ℝ)) ≤ ∑ i : Fin n, y i := hf.2.2.1

theorem IsRegFeasible.mul_eq_zero {C : CCOP n P Q} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : C.IsRegFeasible eps x y) (i : Fin n) : x i * y i = 0 := hf.2.2.2.1 i

theorem IsRegFeasible.y_nonneg {C : CCOP n P Q} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : C.IsRegFeasible eps x y) (i : Fin n) : 0 ≤ y i := (hf.2.2.2.2 i).1

theorem IsRegFeasible.y_le {C : CCOP n P Q} {eps : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : C.IsRegFeasible eps x y) (i : Fin n) : y i ≤ 1 + eps := (hf.2.2.2.2 i).2

theorem IsRegFeasible.y_eq_zero_of_x_ne_zero {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) {i : Fin n}
    (hx : x i ≠ 0) : y i = 0 :=
  (_root_.mul_eq_zero.1 (hf.mul_eq_zero i)).resolve_left hx

theorem IsRegFeasible.x_eq_zero_of_y_pos {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) {i : Fin n}
    (hy : 0 < y i) : x i = 0 :=
  (_root_.mul_eq_zero.1 (hf.mul_eq_zero i)).resolve_right hy.ne'

/-- The feasible set $\{z \in \mathbb{R}^{2n} \mid C.\mathrm{IsRegFeasible}\,\varepsilon\,
(\mathrm{fstVec}\,z)\,(\mathrm{sndVec}\,z)\}$ of $\mathcal{R}(c, \varepsilon)$. -/
def regFeasibleSet (C : CCOP n P Q) (eps : ℝ) : Set (PairSpace n) :=
  {z | C.IsRegFeasible eps (fstVec z) (sndVec z)}

theorem regFeasibleSet_def (C : CCOP n P Q) (eps : ℝ) :
    C.regFeasibleSet eps = {z | C.IsRegFeasible eps (fstVec z) (sndVec z)} := rfl

@[simp, grind =] theorem mem_regFeasibleSet_iff (C : CCOP n P Q) {eps : ℝ} {z : PairSpace n} :
    z ∈ C.regFeasibleSet eps ↔ C.IsRegFeasible eps (fstVec z) (sndVec z) := Iff.rfl

@[grind =] theorem mem_regFeasibleSet_pairVec_iff (C : CCOP n P Q) {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    pairVec x y ∈ C.regFeasibleSet eps ↔ C.IsRegFeasible eps x y := by
  simp [mem_regFeasibleSet_iff]

theorem IsRegFeasible.mem_a00_or_a01_or_a10 {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) (i : Fin n) :
    i ∈ a00 x y ∨ i ∈ a01 x y ∨ i ∈ a10 x y := by
  by_cases hx : x i = 0
  · rcases (hf.y_nonneg i).lt_or_eq with hpos | heq
    · exact Or.inr (Or.inl (mem_a01_iff.2 ⟨hx, hpos⟩))
    · exact Or.inl (mem_a00_iff.2 ⟨hx, heq.symm⟩)
  · exact Or.inr (Or.inr (mem_a10_iff.2 ⟨hx, hf.y_eq_zero_of_x_ne_zero hx⟩))

theorem IsRegFeasible.eq_iff_mem_a00_or_a01_or_a10 {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) (i : Fin n) :
    (x i * y i = 0 ∧ 0 ≤ y i) ↔ i ∈ a00 x y ∨ i ∈ a01 x y ∨ i ∈ a10 x y := by
  refine ⟨fun _ ↦ hf.mem_a00_or_a01_or_a10 i, ?_⟩
  rintro (h | h | h)
  · rw [mem_a00_iff] at h; simp [h.1, h.2]
  · rw [mem_a01_iff] at h; simp [h.1, h.2.le]
  · rw [mem_a10_iff] at h; simp [h.2]

theorem IsRegFeasible.a10_eq_compl_vanishingSet {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) :
    a10 x y = (vanishingSet x)ᶜ := by
  ext i
  simp only [mem_a10_iff, Finset.mem_compl, mem_vanishingSet_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hf.y_eq_zero_of_x_ne_zero hx⟩⟩

theorem IsRegFeasible.upperSet_subset_a01 {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) (heps : -1 < eps) :
    upperSet eps y ⊆ a01 x y := by
  intro i hi
  rw [mem_upperSet_iff] at hi
  have hpos : 0 < y i := by linarith
  exact mem_a01_iff.2 ⟨hf.x_eq_zero_of_y_pos hpos, hpos⟩

theorem IsRegFeasible.card_a10_eq_l0Norm {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) :
    (a10 x y).card = x.l0Norm := by
  rw [hf.a10_eq_compl_vanishingSet, Finset.card_compl, Fintype.card_fin]
  have h := card_vanishingSet_add_l0Norm x
  omega

theorem IsRegFeasible.card_a00_add_a01_add_a10_eq {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) :
    (a00 x y).card + (a01 x y).card + (a10 x y).card = n := by
  have huniv : a00 x y ∪ a01 x y ∪ a10 x y = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hf.mem_a00_or_a01_or_a10 i with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd01 : Disjoint (a00 x y) (a01 x y) := disjoint_a00_a01 x y
  have hd012 : Disjoint (a00 x y ∪ a01 x y) (a10 x y) :=
    Finset.disjoint_union_left.2 ⟨disjoint_a00_a10 x y, disjoint_a01_a10 x y⟩
  have hcard : (a00 x y ∪ a01 x y ∪ a10 x y).card = n := by
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  rwa [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01] at hcard

theorem IsRegFeasible.sum_snd_eq_sum_a01 {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps x y) :
    ∑ i : Fin n, y i = ∑ i ∈ a01 x y, y i := by
  rw [← Finset.sum_subset (Finset.subset_univ (a01 x y))]
  intro i _ hi
  rcases hf.mem_a00_or_a01_or_a10 i with h | h | h
  · exact (mem_a00_iff.1 h).2
  · exact absurd h hi
  · exact (mem_a10_iff.1 h).2

theorem IsRegFeasible.l0Norm_le_s {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 ≤ eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hf : C.IsRegFeasible eps x y) :
    x.l0Norm ≤ C.s := by
  have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
    have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs
    linarith
  have hcard : n - C.s ≤ (a01 x y).card := by
    by_contra hlt
    push Not at hlt
    have hle_nat : (a01 x y).card ≤ n - C.s - 1 := by omega
    have hle_real : ((a01 x y).card : ℝ) ≤ (n : ℝ) - (C.s : ℝ) - 1 := by
      have hcast : ((a01 x y).card : ℝ) ≤ ((n - C.s - 1 : ℕ) : ℝ) := Nat.cast_le.2 hle_nat
      have hsub : ((n - C.s - 1 : ℕ) : ℝ) = (n : ℝ) - (C.s : ℝ) - 1 := by
        have h1 : 1 ≤ n - C.s := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub hs.le, Nat.cast_one]
      linarith
    have hsum_le : ∑ i : Fin n, y i ≤ ((a01 x y).card : ℝ) * (1 + eps) := by
      rw [hf.sum_snd_eq_sum_a01]
      calc
        ∑ i ∈ a01 x y, y i ≤ ∑ _i ∈ a01 x y, (1 + eps) :=
          Finset.sum_le_sum fun i _ ↦ hf.y_le i
        _ = ((a01 x y).card : ℝ) * (1 + eps) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hprod : ((a01 x y).card : ℝ) * (1 + eps) ≤
        ((n : ℝ) - (C.s : ℝ) - 1) * (1 + 1 / ((n : ℝ) - (C.s : ℝ))) := by
      refine mul_le_mul hle_real (by linarith) (by linarith) ?_
      have : (0 : ℝ) ≤ ((a01 x y).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hid : ((n : ℝ) - (C.s : ℝ) - 1) * (1 + 1 / ((n : ℝ) - (C.s : ℝ))) =
        (n : ℝ) - (C.s : ℝ) - 1 / ((n : ℝ) - (C.s : ℝ)) := by
      field_simp [hns.ne']
      ring
    have hinv : 0 < 1 / ((n : ℝ) - (C.s : ℝ)) := one_div_pos.2 hns
    linarith [hf.sum_ge]
  have hsub : a01 x y ⊆ vanishingSet x := by
    intro i hi
    rw [mem_vanishingSet_iff]
    exact (mem_a01_iff.1 hi).1
  have hvan : n - C.s ≤ (vanishingSet x).card := hcard.trans (Finset.card_le_card hsub)
  exact (l0Norm_le_s_iff_le_card_vanishingSet hs.le x).2 hvan

theorem IsRegFeasible.isFeasible_ccop {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 ≤ eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hf : C.IsRegFeasible eps x y) :
    C.IsFeasible x :=
  ⟨hf.h_eq, hf.g_nonneg, hf.l0Norm_le_s hs heps0 heps⟩

/-- Given any CCOP-feasible point `x` with `C.s ≤ n` and `0 ≤ eps`, choosing `y_i = 1` on
`vanishingSet x` and `0` elsewhere produces a point `(x, y)` feasible for
$\mathcal{R}(c, \varepsilon)$. -/
theorem exists_regFeasible_of_isFeasible {C : CCOP n P Q} {eps : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hs : C.s ≤ n) (heps0 : 0 ≤ eps) (hx : C.IsFeasible x) :
    ∃ y : EuclideanSpace ℝ (Fin n), C.IsRegFeasible eps x y := by
  classical
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ if x i = 0 then (1 : ℝ) else 0)
  refine ⟨y, hx.h_eq, hx.g_nonneg, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hvan : n - C.s ≤ (vanishingSet x).card :=
      (l0Norm_le_s_iff_le_card_vanishingSet hs x).1 hx.l0Norm_le
    have hsum : ∑ i : Fin n, y i = ((vanishingSet x).card : ℝ) := by
      have hy : ∀ i : Fin n, y i = if i ∈ vanishingSet x then (1 : ℝ) else 0 := fun i ↦ by
        simp [y, mem_vanishingSet_iff]
      simp_rw [hy, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcast : (n : ℝ) - (C.s : ℝ) ≤ ((vanishingSet x).card : ℝ) := by
      rw [← Nat.cast_sub hs]
      exact Nat.cast_le.2 hvan
    linarith
  · by_cases hxi : x i = 0
    · simp [hxi]
    · simp [y, hxi]
  · by_cases hxi : x i = 0
    · simp [y, hxi, heps0]
    · simp [y, hxi]; linarith

/-- Assumption 1 on the regularization parameters `(c, eps)`: all components of `c` are strictly
positive and pairwise distinct, and `eps ≤ 1 / (n - s)`. -/
def IsAssump1 (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) : Prop :=
  (∀ i : Fin n, 0 < c i) ∧ Function.Injective (fun i ↦ c i) ∧ eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))

theorem isAssump1_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) :
    C.IsAssump1 c eps =
      ((∀ i : Fin n, 0 < c i) ∧ Function.Injective (fun i ↦ c i) ∧
        eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) := rfl

@[simp, grind =] theorem isAssump1_iff (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) : C.IsAssump1 c eps ↔
      (∀ i : Fin n, 0 < c i) ∧ Function.Injective (fun i ↦ c i) ∧
        eps ≤ 1 / ((n : ℝ) - (C.s : ℝ)) := Iff.rfl

theorem IsAssump1.c_pos {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (ha : C.IsAssump1 c eps) (i : Fin n) : 0 < c i := ha.1 i

theorem IsAssump1.c_injective {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (ha : C.IsAssump1 c eps) : Function.Injective (fun i ↦ c i) := ha.2.1

theorem IsAssump1.c_ne {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (ha : C.IsAssump1 c eps) {i j : Fin n} (hij : i ≠ j) : c i ≠ c j :=
  fun h ↦ hij (ha.2.1 h)

theorem IsAssump1.eps_le {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (ha : C.IsAssump1 c eps) : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ)) := ha.2.2

end RegularizedBasic

/-! ### 2. MPOC-LICQ and Equivalence with CC-LICQ -/

section MPOCLICQ
variable {n : ℕ} {P Q : Type*} [Fintype Q]

/-- Singleton-or-empty index set recording whether $\sum_{i=1}^n y_i = n - s$ is active. -/
noncomputable def sumActSet (C : CCOP n P Q) (y : EuclideanSpace ℝ (Fin n)) : Finset Unit := by
  classical exact Finset.univ.filter fun _ ↦ ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)

omit [Fintype Q] in
theorem sumActSet_def (C : CCOP n P Q) (y : EuclideanSpace ℝ (Fin n)) :
    C.sumActSet y =
      by classical exact Finset.univ.filter fun _ ↦ ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) :=
  rfl

omit [Fintype Q] in
@[simp, grind =] theorem mem_sumActSet_iff (C : CCOP n P Q) {y : EuclideanSpace ℝ (Fin n)}
    {u : Unit} : u ∈ C.sumActSet y ↔ ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) := by
  classical simp only [sumActSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- MPOC-tailored linear independence constraint qualification (MPOC-LICQ) for
$\mathcal{R}(c, \varepsilon)$ at `(x, y)`. -/
def HasMPOCLICQ (C : CCOP n P Q) (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun p : P ↦ pairVec (∇ (C.h p) x) 0)
      (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ pairVec (∇ (C.g q.1) x) 0)
        (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ pairInrVec i.1)
          (Sum.elim
            (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
              pairVec 0 (onesVec n))
            (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ pairInlVec i.1)
              (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ pairInrVec i.1))))))

theorem hasMPOCLICQ_def (C : CCOP n P Q) (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    C.HasMPOCLICQ eps x y = LinearIndependent ℝ
      (Sum.elim (fun p : P ↦ pairVec (∇ (C.h p) x) 0)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ pairVec (∇ (C.g q.1) x) 0)
          (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ pairInrVec i.1)
            (Sum.elim
              (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
                pairVec 0 (onesVec n))
              (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ pairInlVec i.1)
                (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ pairInrVec i.1)))))) := rfl

@[simp, grind =] theorem hasMPOCLICQ_iff (C : CCOP n P Q) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.HasMPOCLICQ eps x y ↔ LinearIndependent ℝ
      (Sum.elim (fun p : P ↦ pairVec (∇ (C.h p) x) 0)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ pairVec (∇ (C.g q.1) x) 0)
          (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ pairInrVec i.1)
            (Sum.elim
              (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
                pairVec 0 (onesVec n))
              (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ pairInlVec i.1)
                (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ pairInrVec i.1)))))) := Iff.rfl

private lemma toDual_pairVec_gradient {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (PairSpace n) (pairVec (∇ φ x) 0) =
      fderiv ℝ (fun z ↦ φ (fstVec z)) (pairVec x y) := by
  ext w
  rw [InnerProductSpace.toDual_apply_apply, ← pairVec_fstVec_sndVec w, inner_pairVec,
    inner_zero_left, add_zero]
  have heq : (fun z : PairSpace n ↦ φ (fstVec z)) = φ ∘ fstVec := rfl
  rw [heq, fderiv_comp_fstVec, ContinuousLinearMap.comp_apply, fstVecL_apply, fstVec_pairVec,
    fstVec_pairVec, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]

theorem hasMPOCLICQ_iff_fderiv (C : CCOP n P Q) (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    C.HasMPOCLICQ eps x y ↔ LinearIndependent ℝ
      (Sum.elim (fun p : P ↦ fderiv ℝ (fun z ↦ C.h p (fstVec z)) (pairVec x y))
        (Sum.elim
          (fun q : {q : Q // q ∈ C.activeIneq x} ↦
            fderiv ℝ (fun z ↦ C.g q.1 (fstVec z)) (pairVec x y))
          (Sum.elim
            (fun i : {i : Fin n // i ∈ upperSet eps y} ↦
              fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y))
            (Sum.elim
              (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
                fderiv ℝ (fun z ↦ ∑ i : Fin n, sndVec z i) (pairVec x y))
              (Sum.elim
                (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦
                  fderiv ℝ (fun z ↦ fstVec z i.1) (pairVec x y))
                (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦
                  fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y))))))) := by
  let e := (InnerProductSpace.toDual ℝ (PairSpace n)).toLinearEquiv
  have hcomp :
      Sum.elim (fun p : P ↦ fderiv ℝ (fun z ↦ C.h p (fstVec z)) (pairVec x y))
        (Sum.elim
          (fun q : {q : Q // q ∈ C.activeIneq x} ↦
            fderiv ℝ (fun z ↦ C.g q.1 (fstVec z)) (pairVec x y))
          (Sum.elim
            (fun i : {i : Fin n // i ∈ upperSet eps y} ↦
              fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y))
            (Sum.elim
              (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
                fderiv ℝ (fun z ↦ ∑ i : Fin n, sndVec z i) (pairVec x y))
              (Sum.elim
                (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦
                  fderiv ℝ (fun z ↦ fstVec z i.1) (pairVec x y))
                (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦
                  fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y)))))) =
      e.toLinearMap ∘
        Sum.elim (fun p : P ↦ pairVec (∇ (C.h p) x) 0)
          (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ pairVec (∇ (C.g q.1) x) 0)
            (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ pairInrVec i.1)
              (Sum.elim
                (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
                  pairVec 0 (onesVec n))
                (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ pairInlVec i.1)
                  (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ pairInrVec i.1))))) := by
    funext k
    rcases k with p | q | i | u | i | i
    · exact (toDual_pairVec_gradient (C.h p) x y).symm
    · exact (toDual_pairVec_gradient (C.g q.1) x y).symm
    · exact fderiv_snd_apply i.1 (pairVec x y)
    · exact fderiv_sum_sndVec (pairVec x y)
    · exact fderiv_fst_apply i.1 (pairVec x y)
    · exact fderiv_snd_apply i.1 (pairVec x y)
  rw [hasMPOCLICQ_iff, hcomp]
  exact ⟨fun h ↦ h.map' e.toLinearMap e.ker, fun h ↦ h.of_comp e.toLinearMap⟩

/-- Equality-constrained branch nonlinear program for $\mathcal{R}(c, \varepsilon)$ at
`(xBar, yBar)`, locking all equality, active inequality, upper-bound, active sum, and active
orthogonality coordinate constraints. -/
noncomputable def regBranchNLP (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) :
    Optimization.NonlinearProgram (PairSpace n)
      (P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ upperSet eps yBar} ⊕
        {u : Unit // u ∈ C.sumActSet yBar} ⊕
        {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar} ⊕
        {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar}) Empty where
  obj := C.regObj c
  eqCon := Sum.elim (fun p z ↦ C.h p (fstVec z))
    (Sum.elim (fun q z ↦ C.g q.1 (fstVec z))
      (Sum.elim (fun i z ↦ (1 + eps) - sndVec z i.1)
        (Sum.elim (fun _ z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)))
          (Sum.elim (fun i z ↦ fstVec z i.1) (fun i z ↦ sndVec z i.1)))))
  ineqCon := isEmptyElim

theorem regBranchNLP_def (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) :
    C.regBranchNLP c eps xBar yBar =
      ⟨C.regObj c,
        Sum.elim (fun p z ↦ C.h p (fstVec z))
          (Sum.elim (fun q z ↦ C.g q.1 (fstVec z))
            (Sum.elim (fun i z ↦ (1 + eps) - sndVec z i.1)
              (Sum.elim (fun _ z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)))
                (Sum.elim (fun i z ↦ fstVec z i.1) (fun i z ↦ sndVec z i.1))))),
        isEmptyElim⟩ := rfl

@[simp, grind =] theorem regBranchNLP_obj (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) :
    (C.regBranchNLP c eps xBar yBar).obj = C.regObj c := rfl

@[simp, grind =] theorem regBranchNLP_ineqCon (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) :
    (C.regBranchNLP c eps xBar yBar).ineqCon = isEmptyElim := rfl

@[simp] theorem regBranchNLP_eqCon_p (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (p : P) (z : PairSpace n) :
    (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p) z = C.h p (fstVec z) := rfl

@[simp] theorem regBranchNLP_eqCon_q (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (q : {q : Q // q ∈ C.activeIneq xBar}) (z : PairSpace n) :
    (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl q)) z = C.g q.1 (fstVec z) := rfl

@[simp] theorem regBranchNLP_eqCon_upper (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (i : {i : Fin n // i ∈ upperSet eps yBar}) (z : PairSpace n) :
    (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inr (Sum.inl i))) z =
      (1 + eps) - sndVec z i.1 := rfl

@[simp] theorem regBranchNLP_eqCon_sum (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (u : {u : Unit // u ∈ C.sumActSet yBar}) (z : PairSpace n) :
    (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) z =
      (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)) := rfl

@[simp] theorem regBranchNLP_eqCon_fst (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar}) (z : PairSpace n) :
    (C.regBranchNLP c eps xBar yBar).eqCon
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) z = fstVec z i.1 := rfl

@[simp] theorem regBranchNLP_eqCon_snd (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n))
    (i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar}) (z : PairSpace n) :
    (C.regBranchNLP c eps xBar yBar).eqCon
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) z = sndVec z i.1 := rfl

theorem regBranchNLP_isFeasible_self {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps xBar yBar) :
    (C.regBranchNLP c eps xBar yBar).IsFeasible (pairVec xBar yBar) := by
  refine ⟨fun k ↦ ?_, isEmptyElim⟩
  rcases k with p | q | i | u | i | i
  · exact hf.h_eq p
  · exact (C.mem_activeIneq_iff).1 q.2
  · simp [regBranchNLP, (mem_upperSet_iff).1 i.2]
  · simp [regBranchNLP, (C.mem_sumActSet_iff).1 u.2]
  · simp only [regBranchNLP, Sum.elim_inr, Sum.elim_inl, fstVec_pairVec]
    rcases Finset.mem_union.1 i.2 with hi | hi
    · exact (mem_a01_iff.1 hi).1
    · exact (mem_a00_iff.1 hi).1
  · simp only [regBranchNLP, Sum.elim_inr, sndVec_pairVec]
    rcases Finset.mem_union.1 i.2 with hi | hi
    · exact (mem_a10_iff.1 hi).2
    · exact (mem_a00_iff.1 hi).2

theorem regBranchNLP_contDiffAt {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} {z : PairSpace n} (hs : C.IsSmoothAt (fstVec z)) :
    ContDiffAt ℝ 2 (C.regBranchNLP c eps xBar yBar).obj z ∧
      ∀ k, ContDiffAt ℝ 2 ((C.regBranchNLP c eps xBar yBar).eqCon k) z := by
  refine ⟨C.contDiffAt_regObj c hs.1, fun k ↦ ?_⟩
  rcases k with p | q | i | u | i | i
  · exact contDiffAt_comp_fstVec (hs.2.1 p)
  · exact contDiffAt_comp_fstVec (hs.2.2 q.1)
  · exact contDiffAt_const.sub (contDiff_sndVec_apply n 2 i.1).contDiffAt
  · exact (contDiff_sum_sndVec n 2).contDiffAt.sub contDiffAt_const
  · exact (contDiff_fstVec_apply n 2 i.1).contDiffAt
  · exact (contDiff_sndVec_apply n 2 i.1).contDiffAt

private lemma fderiv_upper_sub (n : ℕ) (eps : ℝ) (i : Fin n) (z : PairSpace n) :
    fderiv ℝ (fun w : PairSpace n ↦ (1 + eps) - sndVec w i) z =
      -InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
    rw [← fderiv_snd_apply i z]
    exact ((contDiff_sndVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  exact (HasFDerivAt.const_sub h1 (1 + eps)).fderiv

private lemma fderiv_sum_sub_const (n : ℕ) (a : ℝ) (z : PairSpace n) :
    fderiv ℝ (fun w : PairSpace n ↦ (∑ i : Fin n, sndVec w i) - a) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ ∑ i : Fin n, sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
    rw [← fderiv_sum_sndVec z]
    exact ((contDiff_sum_sndVec n 1).differentiable one_ne_zero z).hasFDerivAt
  exact (h1.sub_const a).fderiv

theorem hasMPOCLICQ_iff_nonlinearProgram_hasLICQ (C : CCOP n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    (C.regBranchNLP c eps x y).HasLICQ (pairVec x y) ↔ C.HasMPOCLICQ eps x y := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff, hasMPOCLICQ_iff_fderiv]
  let eAll :
      (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
        {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) ≃
      ((P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // _u ∈ C.sumActSet y} ⊕
        {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) ⊕
        {j : Empty // (C.regBranchNLP c eps x y).ineqCon j (pairVec x y) = 0}) :=
    { toFun := fun k ↦ Sum.inl <| match k with
        | Sum.inl p => Sum.inl p
        | Sum.inr (Sum.inl q) => Sum.inr (Sum.inl q)
        | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl u))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨u.1, (C.mem_sumActSet_iff).2 u.2⟩)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
      invFun := fun k ↦ match k with
        | Sum.inr j => isEmptyElim j.1
        | Sum.inl (Sum.inl p) => Sum.inl p
        | Sum.inl (Sum.inr (Sum.inl q)) => Sum.inr (Sum.inl q)
        | Sum.inl (Sum.inr (Sum.inr (Sum.inl i))) => Sum.inr (Sum.inr (Sum.inl i))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨u.1, (C.mem_sumActSet_iff).1 u.2⟩)))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
      left_inv := by rintro (p | q | i | u | i | i) <;> rfl
      right_inv := by
        rintro ((p | q | i | u | i | i) | j)
        exacts [rfl, rfl, rfl, rfl, rfl, rfl, isEmptyElim j.1] }
  let w : (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
        {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) → ℝˣ :=
    fun k ↦ match k with
      | Sum.inr (Sum.inr (Sum.inl _)) => -1
      | _ => 1
  let f := Sum.elim (fun k ↦ fderiv ℝ ((C.regBranchNLP c eps x y).eqCon k) (pairVec x y))
    (fun j : {j : Empty // (C.regBranchNLP c eps x y).ineqCon j (pairVec x y) = 0} ↦
      fderiv ℝ ((C.regBranchNLP c eps x y).ineqCon j.1) (pairVec x y))
  let g := Sum.elim (fun p : P ↦ fderiv ℝ (fun z ↦ C.h p (fstVec z)) (pairVec x y))
    (Sum.elim
      (fun q : {q : Q // q ∈ C.activeIneq x} ↦
        fderiv ℝ (fun z ↦ C.g q.1 (fstVec z)) (pairVec x y))
      (Sum.elim
        (fun i : {i : Fin n // i ∈ upperSet eps y} ↦
          fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y))
        (Sum.elim
          (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
            fderiv ℝ (fun z ↦ ∑ i : Fin n, sndVec z i) (pairVec x y))
          (Sum.elim
            (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦
              fderiv ℝ (fun z ↦ fstVec z i.1) (pairVec x y))
            (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦
              fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y))))))
  have hcomp : f ∘ eAll = fun k ↦ w k • g k := by
    funext k
    rcases k with p | q | i | _u | i | i
    · change fderiv ℝ (fun z ↦ C.h p (fstVec z)) (pairVec x y) =
        (1 : ℝˣ) • fderiv ℝ (fun z ↦ C.h p (fstVec z)) (pairVec x y)
      rw [one_smul]
    · change fderiv ℝ (fun z ↦ C.g q.1 (fstVec z)) (pairVec x y) =
        (1 : ℝˣ) • fderiv ℝ (fun z ↦ C.g q.1 (fstVec z)) (pairVec x y)
      rw [one_smul]
    · change fderiv ℝ (fun z ↦ (1 + eps) - sndVec z i.1) (pairVec x y) =
        (-1 : ℝˣ) • fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y)
      rw [fderiv_upper_sub, fderiv_snd_apply, Units.smul_def, Units.val_neg, Units.val_one,
        neg_one_smul]
    · change fderiv ℝ (fun z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)))
          (pairVec x y) =
        (1 : ℝˣ) • fderiv ℝ (fun z ↦ ∑ i : Fin n, sndVec z i) (pairVec x y)
      rw [fderiv_sum_sub_const, fderiv_sum_sndVec, one_smul]
    · change fderiv ℝ (fun z ↦ fstVec z i.1) (pairVec x y) =
        (1 : ℝˣ) • fderiv ℝ (fun z ↦ fstVec z i.1) (pairVec x y)
      rw [one_smul]
    · change fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y) =
        (1 : ℝˣ) • fderiv ℝ (fun z ↦ sndVec z i.1) (pairVec x y)
      rw [one_smul]
  constructor
  · intro hf
    have hf' : LinearIndependent ℝ (f ∘ eAll) := hf.comp eAll eAll.injective
    rw [hcomp] at hf'
    have hf'' : LinearIndependent ℝ (fun k ↦ w⁻¹ k • (w k • g k)) := hf'.units_smul w⁻¹
    have hinv : (fun k ↦ w⁻¹ k • (w k • g k)) = g := by
      funext k
      simp [Units.smul_def, smul_smul]
    rwa [hinv] at hf''
  · intro hg
    have hg' : LinearIndependent ℝ (fun k ↦ w k • g k) := hg.units_smul w
    rw [← hcomp] at hg'
    have hg'' := hg'.comp eAll.symm eAll.symm.injective
    have heq : (f ∘ eAll) ∘ eAll.symm = f :=
      funext fun k ↦ congrArg f (eAll.apply_symm_apply k)
    rwa [heq] at hg''

private lemma mpoc_block_sum_eq [Fintype P] (C : CCOP n P Q) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (lam : P → ℝ) (mu1 : Q → ℝ) (mu2 : Fin n → ℝ) (mu3 : ℝ)
    (sigma1 sigma2 rho1 rho2 : Fin n → ℝ)
    (hmu3 : ∑ i : Fin n, y i ≠ (n : ℝ) - (C.s : ℝ) → mu3 = 0) :
    (∑ k : P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
        {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y},
      Sum.elim lam (Sum.elim (fun q ↦ mu1 q.1) (Sum.elim (fun i ↦ -mu2 i.1)
        (Sum.elim (fun _ ↦ mu3)
          (Sum.elim (fun i ↦ if i.1 ∈ a01 x y then sigma1 i.1 else rho1 i.1)
            (fun i ↦ if i.1 ∈ a10 x y then sigma2 i.1 else rho2 i.1))))) k •
      Sum.elim (fun p : P ↦ pairVec (∇ (C.h p) x) 0)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ pairVec (∇ (C.g q.1) x) 0)
          (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ pairInrVec i.1)
            (Sum.elim
              (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
                pairVec 0 (onesVec n))
              (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ pairInlVec i.1)
                (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ pairInrVec i.1))))) k) =
      (∑ p : P, lam p • pairVec (∇ (C.h p) x) 0) +
        (∑ q ∈ C.activeIneq x, mu1 q • pairVec (∇ (C.g q) x) 0) -
        (∑ i ∈ upperSet eps y, mu2 i • pairInrVec i) +
        mu3 • pairVec 0 (onesVec n) +
        (∑ i ∈ a01 x y, sigma1 i • pairInlVec i) +
        (∑ i ∈ a10 x y, sigma2 i • pairInrVec i) +
        (∑ i ∈ a00 x y, (rho1 i • pairInlVec i + rho2 i • pairInrVec i)) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hq : ∑ q : {q : Q // q ∈ C.activeIneq x}, mu1 q.1 • pairVec (∇ (C.g q.1) x) 0 =
      ∑ q ∈ C.activeIneq x, mu1 q • pairVec (∇ (C.g q) x) 0 :=
    Finset.sum_coe_sort (C.activeIneq x) (fun q ↦ mu1 q • pairVec (∇ (C.g q) x) 0)
  have he : ∑ i : {i : Fin n // i ∈ upperSet eps y}, (-mu2 i.1) • pairInrVec i.1 =
      -(∑ i ∈ upperSet eps y, mu2 i • pairInrVec i) := by
    simp_rw [neg_smul, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_coe_sort (upperSet eps y) (fun i ↦ mu2 i • pairInrVec i)
  have hu : ∑ _u : {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)},
        mu3 • pairVec 0 (onesVec n) = mu3 • pairVec 0 (onesVec n) := by
    by_cases hact : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)
    · have hun : Unique {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} :=
        { default := ⟨(), hact⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
      rw [Fintype.sum_unique]
    · have hemp : IsEmpty {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} :=
        ⟨fun u ↦ hact u.2⟩
      rw [Fintype.sum_empty, hmu3 hact, zero_smul]
  have hl : ∑ i : {i : Fin n // i ∈ a01 x y ∪ a00 x y},
        (if i.1 ∈ a01 x y then sigma1 i.1 else rho1 i.1) • pairInlVec i.1 =
      (∑ i ∈ a01 x y, sigma1 i • pairInlVec i) + (∑ i ∈ a00 x y, rho1 i • pairInlVec i) := by
    rw [Finset.sum_coe_sort (a01 x y ∪ a00 x y)
        (fun i ↦ (if i ∈ a01 x y then sigma1 i else rho1 i) • pairInlVec i),
      Finset.sum_union (disjoint_a01_a00 x y)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a01 x y := Finset.disjoint_right.1 (disjoint_a01_a00 x y) hi
        simp only [hnot, ↓reduceIte]
  have hr : ∑ i : {i : Fin n // i ∈ a10 x y ∪ a00 x y},
        (if i.1 ∈ a10 x y then sigma2 i.1 else rho2 i.1) • pairInrVec i.1 =
      (∑ i ∈ a10 x y, sigma2 i • pairInrVec i) + (∑ i ∈ a00 x y, rho2 i • pairInrVec i) := by
    rw [Finset.sum_coe_sort (a10 x y ∪ a00 x y)
        (fun i ↦ (if i ∈ a10 x y then sigma2 i else rho2 i) • pairInrVec i),
      Finset.sum_union (disjoint_a10_a00 x y)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a10 x y := Finset.disjoint_right.1 (disjoint_a10_a00 x y) hi
        simp only [hnot, ↓reduceIte]
  rw [hq, he, hu, hl, hr, Finset.sum_add_distrib, sub_eq_add_neg]
  abel

theorem hasMPOCLICQ_iff_forall_sum_eq_zero [Fintype P] (C : CCOP n P Q) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.HasMPOCLICQ eps x y ↔
      ∀ (lam : P → ℝ) (mu1 : Q → ℝ) (mu2 : Fin n → ℝ) (mu3 : ℝ)
        (sigma1 sigma2 rho1 rho2 : Fin n → ℝ),
        (∀ q, q ∉ C.activeIneq x → mu1 q = 0) →
        (∀ i, i ∉ upperSet eps y → mu2 i = 0) →
        (∑ i : Fin n, y i ≠ (n : ℝ) - (C.s : ℝ) → mu3 = 0) →
        (∀ i, i ∉ a01 x y → sigma1 i = 0) →
        (∀ i, i ∉ a10 x y → sigma2 i = 0) →
        (∀ i, i ∉ a00 x y → rho1 i = 0) →
        (∀ i, i ∉ a00 x y → rho2 i = 0) →
        (∑ p : P, lam p • pairVec (∇ (C.h p) x) 0) +
          (∑ q ∈ C.activeIneq x, mu1 q • pairVec (∇ (C.g q) x) 0) -
          (∑ i ∈ upperSet eps y, mu2 i • pairInrVec i) +
          mu3 • pairVec 0 (onesVec n) +
          (∑ i ∈ a01 x y, sigma1 i • pairInlVec i) +
          (∑ i ∈ a10 x y, sigma2 i • pairInrVec i) +
          (∑ i ∈ a00 x y, (rho1 i • pairInlVec i + rho2 i • pairInrVec i)) = 0 →
        lam = 0 ∧ mu1 = 0 ∧ mu2 = 0 ∧ mu3 = 0 ∧
          sigma1 = 0 ∧ sigma2 = 0 ∧ rho1 = 0 ∧ rho2 = 0 := by
  classical
  rw [hasMPOCLICQ_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hlicq lam mu1 mu2 mu3 sigma1 sigma2 rho1 rho2 hmu1 hmu2 hmu3 hs1 hs2 hr1 hr2 hsum ↦
      ?_,
    fun hall c hcsum k ↦ ?_⟩
  · let coeff :=
      Sum.elim lam (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ mu1 q.1)
        (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ -mu2 i.1)
          (Sum.elim (fun _ : {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦ mu3)
            (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦
                if i.1 ∈ a01 x y then sigma1 i.1 else rho1 i.1)
              (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦
                if i.1 ∈ a10 x y then sigma2 i.1 else rho2 i.1)))))
    have hc : ∀ k, coeff k = 0 := hlicq coeff (by
      rw [mpoc_block_sum_eq C eps x y lam mu1 mu2 mu3 sigma1 sigma2 rho1 rho2 hmu3]; exact hsum)
    refine ⟨funext fun p ↦ hc (Sum.inl p),
      funext fun q ↦ if hq : q ∈ C.activeIneq x then hc (Sum.inr (Sum.inl ⟨q, hq⟩)) else hmu1 q hq,
      funext fun i ↦ if hi : i ∈ upperSet eps y then
          neg_eq_zero.1 (hc (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩)))) else hmu2 i hi,
      if hact : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) then
          hc (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), hact⟩)))) else hmu3 hact,
      funext fun i ↦ if hi : i ∈ a01 x y then by
          have h := hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl ⟨i, Finset.mem_union_left _ hi⟩)))))
          simpa only [coeff, Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte, Pi.zero_apply] using h
        else hs1 i hi,
      funext fun i ↦ if hi : i ∈ a10 x y then by
          have h := hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr ⟨i, Finset.mem_union_left _ hi⟩)))))
          simpa only [coeff, Sum.elim_inl, Sum.elim_inr, hi, ↓reduceIte, Pi.zero_apply] using h
        else hs2 i hi,
      funext fun i ↦ if hi : i ∈ a00 x y then by
          have hnot : i ∉ a01 x y := Finset.disjoint_right.1 (disjoint_a01_a00 x y) hi
          have h := hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl ⟨i, Finset.mem_union_right _ hi⟩)))))
          simpa only [coeff, Sum.elim_inl, Sum.elim_inr, hnot, ↓reduceIte, Pi.zero_apply] using h
        else hr1 i hi,
      funext fun i ↦ if hi : i ∈ a00 x y then by
          have hnot : i ∉ a10 x y := Finset.disjoint_right.1 (disjoint_a10_a00 x y) hi
          have h := hc (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr ⟨i, Finset.mem_union_right _ hi⟩)))))
          simpa only [coeff, Sum.elim_inl, Sum.elim_inr, hnot, ↓reduceIte, Pi.zero_apply] using h
        else hr2 i hi⟩
  · let lam : P → ℝ := fun p ↦ c (Sum.inl p)
    let mu1 : Q → ℝ := fun q ↦
      if hq : q ∈ C.activeIneq x then c (Sum.inr (Sum.inl ⟨q, hq⟩)) else 0
    let mu2 : Fin n → ℝ := fun i ↦
      if hi : i ∈ upperSet eps y then -c (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))) else 0
    let mu3 : ℝ :=
      if hact : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) then
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), hact⟩)))) else 0
    let sigma1 : Fin n → ℝ := fun i ↦
      if hi : i ∈ a01 x y then
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Finset.mem_union_left _ hi⟩)))))
      else 0
    let sigma2 : Fin n → ℝ := fun i ↦
      if hi : i ∈ a10 x y then
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, Finset.mem_union_left _ hi⟩)))))
      else 0
    let rho1 : Fin n → ℝ := fun i ↦
      if hi : i ∈ a00 x y then
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, Finset.mem_union_right _ hi⟩)))))
      else 0
    let rho2 : Fin n → ℝ := fun i ↦
      if hi : i ∈ a00 x y then
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, Finset.mem_union_right _ hi⟩)))))
      else 0
    have hcoeff :
        Sum.elim lam (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ mu1 q.1)
          (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ -mu2 i.1)
            (Sum.elim (fun _ : {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦ mu3)
              (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦
                  if i.1 ∈ a01 x y then sigma1 i.1 else rho1 i.1)
                (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦
                  if i.1 ∈ a10 x y then sigma2 i.1 else rho2 i.1))))) = c := by
      funext t
      rcases t with p | q | i | u | i | i
      · rfl
      · simp only [Sum.elim_inr, Sum.elim_inl, mu1, q.2, ↓reduceDIte]
      · simp only [Sum.elim_inr, Sum.elim_inl, mu2, i.2, ↓reduceDIte, neg_neg]
      · simp only [Sum.elim_inr, Sum.elim_inl, mu3, u.2, ↓reduceDIte]
      · rcases Finset.mem_union.1 i.2 with hi | hi
        · simp only [Sum.elim_inr, Sum.elim_inl, hi, ↓reduceIte, sigma1, ↓reduceDIte]
        · have hnot : i.1 ∉ a01 x y := Finset.disjoint_right.1 (disjoint_a01_a00 x y) hi
          simp only [Sum.elim_inr, Sum.elim_inl, hnot, ↓reduceIte, rho1, hi, ↓reduceDIte]
      · rcases Finset.mem_union.1 i.2 with hi | hi
        · simp only [Sum.elim_inr, hi, ↓reduceIte, sigma2, ↓reduceDIte]
        · have hnot : i.1 ∉ a10 x y := Finset.disjoint_right.1 (disjoint_a10_a00 x y) hi
          simp only [Sum.elim_inr, hnot, ↓reduceIte, rho2, hi, ↓reduceDIte]
    have hsum' :
        (∑ p : P, lam p • pairVec (∇ (C.h p) x) 0) +
          (∑ q ∈ C.activeIneq x, mu1 q • pairVec (∇ (C.g q) x) 0) -
          (∑ i ∈ upperSet eps y, mu2 i • pairInrVec i) +
          mu3 • pairVec 0 (onesVec n) +
          (∑ i ∈ a01 x y, sigma1 i • pairInlVec i) +
          (∑ i ∈ a10 x y, sigma2 i • pairInrVec i) +
          (∑ i ∈ a00 x y, (rho1 i • pairInlVec i + rho2 i • pairInrVec i)) = 0 := by
      rw [← mpoc_block_sum_eq C eps x y lam mu1 mu2 mu3 sigma1 sigma2 rho1 rho2
        (fun hact ↦ dite_eq_right_iff.2 fun h ↦ absurd h hact), hcoeff]
      exact hcsum
    obtain ⟨hl, hm1, hm2, hm3, hs1, hs2, hr1, hr2⟩ := hall lam mu1 mu2 mu3 sigma1 sigma2 rho1 rho2
      (fun q hq ↦ dite_eq_right_iff.2 fun h ↦ absurd h hq)
      (fun i hi ↦ dite_eq_right_iff.2 fun h ↦ absurd h hi)
      (fun hact ↦ dite_eq_right_iff.2 fun h ↦ absurd h hact)
      (fun i hi ↦ dite_eq_right_iff.2 fun h ↦ absurd h hi)
      (fun i hi ↦ dite_eq_right_iff.2 fun h ↦ absurd h hi)
      (fun i hi ↦ dite_eq_right_iff.2 fun h ↦ absurd h hi)
      (fun i hi ↦ dite_eq_right_iff.2 fun h ↦ absurd h hi) hsum'
    rcases k with p | q | i | u | i | i
    · exact congr_fun hl p
    · simpa only [mu1, q.2, ↓reduceDIte, Pi.zero_apply] using congr_fun hm1 q.1
    · simpa only [mu2, i.2, ↓reduceDIte, Pi.zero_apply, neg_eq_zero] using congr_fun hm2 i.1
    · simpa only [mu3, u.2, ↓reduceDIte] using hm3
    · rcases Finset.mem_union.1 i.2 with hi | hi
      · simpa only [sigma1, hi, ↓reduceDIte, Pi.zero_apply] using congr_fun hs1 i.1
      · simpa only [rho1, hi, ↓reduceDIte, Pi.zero_apply] using congr_fun hr1 i.1
    · rcases Finset.mem_union.1 i.2 with hi | hi
      · simpa only [sigma2, hi, ↓reduceDIte, Pi.zero_apply] using congr_fun hs2 i.1
      · simpa only [rho2, hi, ↓reduceDIte, Pi.zero_apply] using congr_fun hr2 i.1

private lemma hasMPOCLICQ_iff_block_linearIndependent (C : CCOP n P Q) (eps : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    C.HasMPOCLICQ eps x y ↔
      LinearIndependent ℝ
        (Sum.elim (fun p : P ↦ ∇ (C.h p) x)
          (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
            (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ coordVec i.1))) ∧
      LinearIndependent ℝ
        (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ coordVec i.1)
          (Sum.elim
            (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦ onesVec n)
            (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ coordVec i.1))) := by
  classical
  let F :=
    Sum.elim (fun p : P ↦ pairVec (∇ (C.h p) x) 0)
      (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ pairVec (∇ (C.g q.1) x) 0)
        (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ pairInrVec i.1)
          (Sum.elim
            (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦
              pairVec 0 (onesVec n))
            (Sum.elim (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ pairInlVec i.1)
              (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ pairInrVec i.1)))))
  let u := Sum.elim (fun p : P ↦ ∇ (C.h p) x)
    (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
      (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ coordVec i.1))
  let w := Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ coordVec i.1)
    (Sum.elim
      (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦ onesVec n)
      (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ coordVec i.1))
  let inclL :
      (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ a01 x y ∪ a00 x y}) →
      (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
        {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) :=
    fun a ↦ match a with
      | Sum.inl p => Sum.inl p
      | Sum.inr (Sum.inl q) => Sum.inr (Sum.inl q)
      | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  let inclR :
      ({i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
        {i : Fin n // i ∈ a10 x y ∪ a00 x y}) →
      (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
        {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
        {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) :=
    fun b ↦ match b with
      | Sum.inl i => Sum.inr (Sum.inr (Sum.inl i))
      | Sum.inr (Sum.inl u) => Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))
      | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have hinjL : Function.Injective inclL := by
    rintro (p₁ | q₁ | i₁) (p₂ | q₂ | i₂) h <;> cases h <;> rfl
  have hinjR : Function.Injective inclR := by
    rintro (i₁ | u₁ | i₁) (i₂ | u₂ | i₂) h <;> cases h <;> rfl
  constructor
  · intro h
    rw [hasMPOCLICQ_iff] at h
    refine ⟨?_, ?_⟩
    · have hL : LinearIndependent ℝ (F ∘ inclL) := h.comp inclL hinjL
      have hcompL : (fun a ↦ pairVec (u a) 0) = F ∘ inclL := by
        funext a; rcases a with p | q | i <;> [rfl; rfl; exact pairVec_coordVec_zero i.1]
      rw [← hcompL] at hL
      exact (linearIndependent_pairVec_zero u).1 hL
    · have hR : LinearIndependent ℝ (F ∘ inclR) := h.comp inclR hinjR
      have hcompR : (fun b ↦ pairVec 0 (w b)) = F ∘ inclR := by
        funext b; rcases b with i | u | i <;> [exact pairVec_zero_coordVec i.1; rfl;
          exact pairVec_zero_coordVec i.1]
      rw [← hcompR] at hR
      exact (linearIndependent_zero_pairVec w).1 hR
  · rintro ⟨hu, hw⟩
    rw [hasMPOCLICQ_iff, linearIndependent_iff']
    rw [linearIndependent_iff'] at hu hw
    intro s c hsum k hk
    change ∑ t ∈ s, c t • F t = 0 at hsum
    let toL :
        (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
          {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
          {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) →
        Option (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ a01 x y ∪ a00 x y}) :=
      fun t ↦ match t with
        | Sum.inl p => some (Sum.inl p)
        | Sum.inr (Sum.inl q) => some (Sum.inr (Sum.inl q))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => some (Sum.inr (Sum.inr i))
        | _ => none
    let toR :
        (P ⊕ {q : Q // q ∈ C.activeIneq x} ⊕ {i : Fin n // i ∈ upperSet eps y} ⊕
          {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
          {i : Fin n // i ∈ a01 x y ∪ a00 x y} ⊕ {i : Fin n // i ∈ a10 x y ∪ a00 x y}) →
        Option ({i : Fin n // i ∈ upperSet eps y} ⊕
          {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ⊕
          {i : Fin n // i ∈ a10 x y ∪ a00 x y}) :=
      fun t ↦ match t with
        | Sum.inr (Sum.inr (Sum.inl i)) => some (Sum.inl i)
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl u))) => some (Sum.inr (Sum.inl u))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => some (Sum.inr (Sum.inr i))
        | _ => none
    have hfst : ∑ a ∈ s.preimage inclL hinjL.injOn, c (inclL a) • u a = 0 := by
      have h0 := congr_arg (fstVecL n) hsum
      rw [map_sum, map_zero] at h0
      rw [← Finset.sum_filter_add_sum_filter_not s (fun t ↦ (toL t).isSome)] at h0
      have hother : ∑ t ∈ s.filter (fun t ↦ ¬ (toL t).isSome),
          (fstVecL n) (c t • F t) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rcases t with p | q | i | u | i | i
        · simp [toL] at ht
        · simp [toL] at ht
        · simp [F]
        · simp [F]
        · simp [toL] at ht
        · simp [F]
      rw [hother, add_zero] at h0
      have hbij : ∑ a ∈ s.preimage inclL hinjL.injOn, c (inclL a) • u a =
          ∑ t ∈ s.filter (fun t ↦ (toL t).isSome), (fstVecL n) (c t • F t) := by
        refine Finset.sum_bij (fun a _ ↦ inclL a) ?_ ?_ ?_ ?_
        · intro a ha
          refine Finset.mem_filter.2 ⟨Finset.mem_preimage.1 ha, ?_⟩
          rcases a with p | q | i <;> simp [inclL, toL]
        · intro _ _ _ _ h; exact hinjL h
        · intro t ht
          rcases Finset.mem_filter.1 ht with ⟨hts, hsome⟩
          rcases t with p | q | i | u | i | i
          · exact ⟨Sum.inl p, Finset.mem_preimage.2 hts, rfl⟩
          · exact ⟨Sum.inr (Sum.inl q), Finset.mem_preimage.2 hts, rfl⟩
          · simp [toL] at hsome
          · simp [toL] at hsome
          · exact ⟨Sum.inr (Sum.inr i), Finset.mem_preimage.2 hts, rfl⟩
          · simp [toL] at hsome
        · intro a _; rcases a with p | q | i <;> simp [inclL, F, u]
      rw [hbij]; exact h0
    have hsnd : ∑ b ∈ s.preimage inclR hinjR.injOn, c (inclR b) • w b = 0 := by
      have h0 := congr_arg (sndVecL n) hsum
      rw [map_sum, map_zero] at h0
      rw [← Finset.sum_filter_add_sum_filter_not s (fun t ↦ (toR t).isSome)] at h0
      have hother : ∑ t ∈ s.filter (fun t ↦ ¬ (toR t).isSome),
          (sndVecL n) (c t • F t) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rcases t with p | q | i | u | i | i
        · simp [F]
        · simp [F]
        · simp [toR] at ht
        · simp [toR] at ht
        · simp [F]
        · simp [toR] at ht
      rw [hother, add_zero] at h0
      have hbij : ∑ b ∈ s.preimage inclR hinjR.injOn, c (inclR b) • w b =
          ∑ t ∈ s.filter (fun t ↦ (toR t).isSome), (sndVecL n) (c t • F t) := by
        refine Finset.sum_bij (fun b _ ↦ inclR b) ?_ ?_ ?_ ?_
        · intro b hb
          refine Finset.mem_filter.2 ⟨Finset.mem_preimage.1 hb, ?_⟩
          rcases b with i | u | i <;> simp [inclR, toR]
        · intro _ _ _ _ h; exact hinjR h
        · intro t ht
          rcases Finset.mem_filter.1 ht with ⟨hts, hsome⟩
          rcases t with p | q | i | u | i | i
          · simp [toR] at hsome
          · simp [toR] at hsome
          · exact ⟨Sum.inl i, Finset.mem_preimage.2 hts, rfl⟩
          · exact ⟨Sum.inr (Sum.inl u), Finset.mem_preimage.2 hts, rfl⟩
          · simp [toR] at hsome
          · exact ⟨Sum.inr (Sum.inr i), Finset.mem_preimage.2 hts, rfl⟩
        · intro b _; rcases b with i | u | i <;> simp [inclR, F, w]
      rw [hbij]; exact h0
    rcases k with p | q | i | u | i | i
    · exact hu _ _ hfst (Sum.inl p) (Finset.mem_preimage.2 hk)
    · exact hu _ _ hfst (Sum.inr (Sum.inl q)) (Finset.mem_preimage.2 hk)
    · exact hw _ _ hsnd (Sum.inl i) (Finset.mem_preimage.2 hk)
    · exact hw _ _ hsnd (Sum.inr (Sum.inl u)) (Finset.mem_preimage.2 hk)
    · exact hu _ _ hfst (Sum.inr (Sum.inr i)) (Finset.mem_preimage.2 hk)
    · exact hw _ _ hsnd (Sum.inr (Sum.inr i)) (Finset.mem_preimage.2 hk)

private lemma hasCCLICQ_iff_left_block {C : CCOP n P Q} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, 0 ≤ y i) :
    C.HasCCLICQ x ↔
      LinearIndependent ℝ
        (Sum.elim (fun p : P ↦ ∇ (C.h p) x)
          (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
            (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ coordVec i.1))) := by
  rw [hasCCLICQ_iff]
  have hset := @a01_union_a00_eq_vanishingSet n x y hy
  let eqV : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ≃ {i : Fin n // i ∈ vanishingSet x} :=
    Equiv.subtypeEquivRight fun i ↦ by rw [hset]
  let eqAll := Equiv.sumCongr (Equiv.refl P)
    (Equiv.sumCongr (Equiv.refl {q : Q // q ∈ C.activeIneq x}) eqV)
  have hcomp :
      Sum.elim (fun p : P ↦ ∇ (C.h p) x)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
          (fun i : {i : Fin n // i ∈ a01 x y ∪ a00 x y} ↦ coordVec i.1)) =
      (Sum.elim (fun p : P ↦ ∇ (C.h p) x)
        (Sum.elim (fun q : {q : Q // q ∈ C.activeIneq x} ↦ ∇ (C.g q.1) x)
          (fun i : {i : Fin n // i ∈ vanishingSet x} ↦ eVec i.1))) ∘ eqAll := by
    funext k
    rcases k with p | q | i
    · rfl
    · rfl
    · exact (eVec_eq_coordVec i.1).symm
  constructor
  · intro h
    rw [hcomp]
    exact h.comp eqAll eqAll.injective
  · intro h
    rw [hcomp] at h
    have h' := h.comp eqAll.symm eqAll.symm.injective
    simpa [Function.comp_def] using h'

omit [Fintype Q] in
private lemma nonempty_a01_sdiff_upperSet_of_sum_eq {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hf : C.IsRegFeasible eps x y)
    (hsum : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)) :
    (a01 x y \ upperSet eps y).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hsub : upperSet eps y ⊆ a01 x y := hf.upperSet_subset_a01 (by linarith)
  have heq : a01 x y = upperSet eps y := Finset.Subset.antisymm hemp hsub
  have hsum_eq : ∑ i : Fin n, y i = ((a01 x y).card : ℝ) * (1 + eps) := by
    rw [hf.sum_snd_eq_sum_a01]
    calc
      ∑ i ∈ a01 x y, y i = ∑ _i ∈ a01 x y, (1 + eps) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [heq, mem_upperSet_iff] at hi
        exact hi
      _ = ((a01 x y).card : ℝ) * (1 + eps) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hns : (0 : ℝ) < (n : ℝ) - (C.s : ℝ) := by
    have : (C.s : ℝ) < (n : ℝ) := Nat.cast_lt.2 hs
    linarith
  rcases Nat.lt_trichotomy (a01 x y).card (n - C.s) with hlt | heqc | hgt
  · by_cases h0 : (a01 x y).card = 0
    · rw [h0, Nat.cast_zero, zero_mul] at hsum_eq
      linarith
    · have hle_nat : (a01 x y).card ≤ n - C.s - 1 := by omega
      have hle_real : ((a01 x y).card : ℝ) ≤ (n : ℝ) - (C.s : ℝ) - 1 := by
        have hcast : ((a01 x y).card : ℝ) ≤ ((n - C.s - 1 : ℕ) : ℝ) := Nat.cast_le.2 hle_nat
        have h1 : 1 ≤ n - C.s := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub hs.le, Nat.cast_one] at hcast
        exact hcast
      have hprod : ((a01 x y).card : ℝ) * (1 + eps) ≤
          ((n : ℝ) - (C.s : ℝ) - 1) * (1 + 1 / ((n : ℝ) - (C.s : ℝ))) := by
        refine mul_le_mul hle_real (by linarith) (by linarith) ?_
        have : (0 : ℝ) ≤ ((a01 x y).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hid : ((n : ℝ) - (C.s : ℝ) - 1) * (1 + 1 / ((n : ℝ) - (C.s : ℝ))) =
          (n : ℝ) - (C.s : ℝ) - 1 / ((n : ℝ) - (C.s : ℝ)) := by
        field_simp [hns.ne']; ring
      have hinv : 0 < 1 / ((n : ℝ) - (C.s : ℝ)) := one_div_pos.2 hns
      linarith
  · have hcast : ((a01 x y).card : ℝ) = (n : ℝ) - (C.s : ℝ) := by
      rw [heqc, Nat.cast_sub hs.le]
    rw [hcast] at hsum_eq
    have hmul : 0 < ((n : ℝ) - (C.s : ℝ)) * eps := mul_pos hns heps0
    linarith
  · have hle_real : (n : ℝ) - (C.s : ℝ) ≤ ((a01 x y).card : ℝ) := by
      rw [← Nat.cast_sub hs.le]
      exact Nat.cast_le.2 hgt.le
    have hmul : ((n : ℝ) - (C.s : ℝ)) * (1 + eps) ≤ ((a01 x y).card : ℝ) * (1 + eps) :=
      mul_le_mul_of_nonneg_right hle_real (by linarith)
    have hpos : 0 < ((n : ℝ) - (C.s : ℝ)) * eps := mul_pos hns heps0
    linarith

private lemma inner_coordVec_sum_subtype {n : ℕ} (S : Finset (Fin n)) (f : S → ℝ) (k : Fin n) :
    ⟪coordVec k, ∑ i : S, f i • coordVec i.1⟫_ℝ = if hk : k ∈ S then f ⟨k, hk⟩ else 0 := by
  classical
  rw [inner_sum]
  simp only [inner_smul_right, inner_coordVec_left, coordVec_apply, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single ⟨k, hk⟩
        (fun b _ hne ↦ ite_eq_right_iff.2 fun h ↦ absurd (Subtype.ext h.symm) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.2 fun (h : k = b.1) ↦ absurd (h.symm ▸ b.2) hk]
    simp [hk]

omit [Fintype Q] in
private lemma right_block_linearIndependent {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hf : C.IsRegFeasible eps x y) :
    LinearIndependent ℝ
      (Sum.elim (fun i : {i : Fin n // i ∈ upperSet eps y} ↦ coordVec i.1)
        (Sum.elim
          (fun _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} ↦ onesVec n)
          (fun i : {i : Fin n // i ∈ a10 x y ∪ a00 x y} ↦ coordVec i.1))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsub : upperSet eps y ⊆ a01 x y := hf.upperSet_subset_a01 (by linarith)
  have hdisj : Disjoint (upperSet eps y) (a10 x y ∪ a00 x y) :=
    (Finset.disjoint_union_right.2 ⟨disjoint_a01_a10 x y, disjoint_a01_a00 x y⟩).mono_left hsub
  let β : ℝ := if hact : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ) then
    c (Sum.inr (Sum.inl ⟨(), hact⟩)) else 0
  let α : Fin n → ℝ := fun i ↦
    if hi : i ∈ upperSet eps y then c (Sum.inl ⟨i, hi⟩) else 0
  let γ : Fin n → ℝ := fun i ↦
    if hi : i ∈ a10 x y ∪ a00 x y then c (Sum.inr (Sum.inr ⟨i, hi⟩)) else 0
  have hcoord : ∀ k : Fin n, α k + β + γ k = 0 := fun k ↦ by
    have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪coordVec k, v⟫_ℝ) hc
    rw [inner_zero_right, Fintype.sum_sum_type, Fintype.sum_sum_type,
      inner_add_right, inner_add_right] at hk
    have h1 : ⟪coordVec k, ∑ i : {i : Fin n // i ∈ upperSet eps y},
        c (Sum.inl i) • coordVec i.1⟫_ℝ = α k :=
      inner_coordVec_sum_subtype (upperSet eps y) (fun i ↦ c (Sum.inl i)) k
    have h2 : ⟪coordVec k, ∑ _u : {_u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)},
        c (Sum.inr (Sum.inl _u)) • onesVec n⟫_ℝ = β := by
      by_cases hact : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)
      · have hun : Unique {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} :=
          { default := ⟨(), hact⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
        rw [Fintype.sum_unique, inner_smul_right, inner_coordVec_left, onesVec_apply, mul_one]
        simp only [β, hact, ↓reduceDIte]
      · have hemp : IsEmpty {u : Unit // ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)} :=
          ⟨fun u ↦ hact u.2⟩
        rw [Fintype.sum_empty, inner_zero_right]
        simp only [β, hact, ↓reduceDIte]
    have h3 : ⟪coordVec k, ∑ i : {i : Fin n // i ∈ a10 x y ∪ a00 x y},
        c (Sum.inr (Sum.inr i)) • coordVec i.1⟫_ℝ = γ k :=
      inner_coordVec_sum_subtype (a10 x y ∪ a00 x y) (fun i ↦ c (Sum.inr (Sum.inr i))) k
    simpa only [Sum.elim_inl, Sum.elim_inr, h1, h2, h3, ← add_assoc] using hk
  have hβ : β = 0 := by
    by_cases hact : ∑ i : Fin n, y i = (n : ℝ) - (C.s : ℝ)
    · obtain ⟨k₀, hk₀⟩ := nonempty_a01_sdiff_upperSet_of_sum_eq hs heps0 heps hf hact
      rw [Finset.mem_sdiff] at hk₀
      have hnot1 : k₀ ∉ upperSet eps y := hk₀.2
      have hnot3 : k₀ ∉ a10 x y ∪ a00 x y := by
        intro hmem
        rcases Finset.mem_union.1 hmem with h | h
        · exact Finset.disjoint_left.1 (disjoint_a01_a10 x y) hk₀.1 h
        · exact Finset.disjoint_left.1 (disjoint_a01_a00 x y) hk₀.1 h
      have hk := hcoord k₀
      simp only [α, γ, hnot1, hnot3, ↓reduceDIte, zero_add, add_zero] at hk
      exact hk
    · simp only [β, hact, ↓reduceDIte]
  rintro (i | u | i)
  · have hnot3 : i.1 ∉ a10 x y ∪ a00 x y := Finset.disjoint_left.1 hdisj i.2
    have hk := hcoord i.1
    simp only [α, γ, i.2, hnot3, ↓reduceDIte, hβ, add_zero] at hk
    exact hk
  · simpa only [β, u.2, ↓reduceDIte] using hβ
  · have hnot1 : i.1 ∉ upperSet eps y := Finset.disjoint_right.1 hdisj i.2
    have hk := hcoord i.1
    simp only [α, γ, i.2, hnot1, ↓reduceDIte, hβ, zero_add] at hk
    exact hk

/-- **Theorem 1 (`CC-LICQ` implies `MPOC-LICQ`)**: if `C.HasCCLICQ x` and `(x, y)` is
regularized-feasible with `s < n`, `0 < eps`, and `eps ≤ 1 / (n - s)`, then
`C.HasMPOCLICQ eps x y` holds. -/
theorem HasCCLICQ.hasMPOCLICQ_of_isRegFeasible {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hfeas : C.IsRegFeasible eps x y)
    (hlicq : C.HasCCLICQ x) : C.HasMPOCLICQ eps x y :=
  (C.hasMPOCLICQ_iff_block_linearIndependent eps x y).2
    ⟨(hasCCLICQ_iff_left_block hfeas.y_nonneg).1 hlicq,
      right_block_linearIndependent hs heps0 heps hfeas⟩

/-- **Theorem 1 reverse (`MPOC-LICQ` implies `CC-LICQ`)**: `C.HasMPOCLICQ eps x y` at any
point with `0 ≤ y` (in particular any regularized-feasible point) implies `C.HasCCLICQ x`. -/
theorem HasMPOCLICQ.hasCCLICQ_of_nonneg {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hy : ∀ i, 0 ≤ y i) (hlicq : C.HasMPOCLICQ eps x y) :
    C.HasCCLICQ x :=
  (hasCCLICQ_iff_left_block hy).2 ((C.hasMPOCLICQ_iff_block_linearIndependent eps x y).1 hlicq).1

theorem HasMPOCLICQ.hasCCLICQ_of_isRegFeasible {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hfeas : C.IsRegFeasible eps x y)
    (hlicq : C.HasMPOCLICQ eps x y) : C.HasCCLICQ x :=
  hlicq.hasCCLICQ_of_nonneg hfeas.y_nonneg

/-- **Theorem 1 (`CC-LICQ ↔ MPOC-LICQ` at a given regularized-feasible point)**: at `(x, y)`
satisfying `C.IsRegFeasible eps x y` with `s < n`, `0 < eps`, and `eps ≤ 1 / (n - s)`,
`C.HasCCLICQ x ↔ C.HasMPOCLICQ eps x y`. -/
theorem hasCCLICQ_iff_hasMPOCLICQ {C : CCOP n P Q} {eps : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) (hfeas : C.IsRegFeasible eps x y) :
    C.HasCCLICQ x ↔ C.HasMPOCLICQ eps x y :=
  ⟨fun h ↦ h.hasMPOCLICQ_of_isRegFeasible hs heps0 heps hfeas,
    fun h ↦ h.hasCCLICQ_of_isRegFeasible hfeas⟩

/-- **Theorem 1 (quantified over all `y`)**: at a CCOP-feasible point `x` with `s < n`,
`0 < eps`, and `eps ≤ 1 / (n - s)`, `C.HasCCLICQ x` holds if and only if `C.HasMPOCLICQ eps x y`
holds at every regularized-feasible `(x, y)`. -/
theorem hasCCLICQ_iff_forall_isRegFeasible {C : CCOP n P Q} {eps : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : C.IsFeasible x) (hs : C.s < n) (heps0 : 0 < eps)
    (heps : eps ≤ 1 / ((n : ℝ) - (C.s : ℝ))) :
    C.HasCCLICQ x ↔ ∀ y : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible eps x y → C.HasMPOCLICQ eps x y := by
  refine ⟨fun h y hy ↦ h.hasMPOCLICQ_of_isRegFeasible hs heps0 heps hy, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := C.exists_regFeasible_of_isFeasible hs.le heps0.le hx
  exact (h y hy).hasCCLICQ_of_isRegFeasible hy

end MPOCLICQ

end CCOP
end Papers.arxiv_2212_13422

